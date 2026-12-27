import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27215 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 918833290969448500) (lf 1589410) (lf 1589410)) (node (lf 65424767508519) (lf 7453367386077380771848) (lf 65424767508519) (lf 65424767508519)) (node (lf 16510542034) (lf 127550328487972) (lf 16510542034) (lf 16510542034)) (lf 3326251)) (node (node (lf 114908697043081) (lf 981897979403911246) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107757) (lf 1107963581577740302) (lf 8389107757) (lf 8389107757)) (node (lf 66527500509225) (lf 1108000964973576230) (lf 66527500509225) (lf 66527500509225)) (lf 3342691)) (node (node (lf 103914386186389) (lf 9372080983420424912926) (lf 103914386186389) (lf 103914386186389)) (node (lf 5839069255) (lf 81368558370836) (lf 5839069255) (lf 5839069255)) (node (lf 138555110105300) (lf 1126015363751493702) (lf 138555110105300) (lf 138555110105300)) (lf 1116982327450206224)) (node (node (lf 12684992653) (lf 639585918575034376) (lf 12684992653) (lf 12684992653)) (node (lf 130855776895118) (lf 130849266090006) (lf 130855776895118) (lf 130855776895118)) (lf 140204578889967) (lf 981891931754414110))) (node (node (node (lf 40134926082057) (lf 963870386754863158) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655861) (lf 639588115450806284) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694859) (lf 1107993268392067108) (lf 67626072694859) (lf 67626072694859)) (lf 3375425)) (node (node (lf 117110136316053) (lf 981902379597906006) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341883) (lf 1044913185855143950) (lf 8523341883) (lf 8523341883)) (node (lf 16980517037) (lf 945863679390810154) (lf 16980517037) (lf 16980517037)) (lf 3408249)) (node (node (lf 87971601793166) (lf 74769206878216) (lf 87971601793166) (lf 87971601793166)) (node (lf 114912455598217) (lf 945837291111530516) (lf 114912455598217) (lf 114912455598217)) (lf 139654621749462) (lf 918823944382414872)) (node (node (lf 130853696299150) (lf 74769341005832) (lf 130853696299150) (lf 130853696299150)) (node (lf 14027432137) (lf 1126010965704917014) (lf 14027432137) (lf 14027432137)) (lf 3187075) (lf 954870334661230632))) (node (node (node (lf 112710479126669) (lf 1080971125435793466) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622837) (lf 882782497342144524) (lf 16711622837) (lf 16711622837)) (node (lf 6241869901) (lf 115454224187430) (lf 6241869901) (lf 6241869901)) (lf 3342667)) (node (node (lf 84626873552489231146975240) (lf 1135043456478969976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 17114325151) (lf 945833992576647182) (lf 17114325151) (lf 17114325151)) (node (lf 132507191861423) (lf 1126034055449444394) (lf 132507191861423) (lf 132507191861423)) (lf 3539325)) (node (node (lf 30239724216359) (lf 8657354774) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 2550431766) (lf 1679437) (lf 1679437)) (lf 2056315) (lf 878297595318222876)) (node (node (lf 16174686383) (lf 882780298319003656) (lf 16174686383) (lf 16174686383)) (node (lf 119861130453186) (lf 1107970178647638042) (lf 119861130453186) (lf 119861130453186)) (lf 3293461) (lf 918828892922937388))) (node (node (node (lf 95668115996815) (lf 1135017068199903304) (lf 95668115996815) (lf 95668115996815)) (node (lf 94905178124558541550600218) (lf 1098955282677547020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523604047) (lf 1098986069003108390) (lf 8523604047) (lf 8523604047)) (lf 3424599)) (node (node (lf 102815008792731) (lf 7822131141761518780444) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445588753034933305504) (lf 9224281842053018107918) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16175145169) (lf 1099005860212703282) (lf 16175145169) (lf 16175145169)) (lf 810737552788455440)) (node (node (lf 128104984289417) (lf 135247849472033) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 134148203528214) (lf 1695823) (lf 1695823)) (lf 14020102025499227619420) (lf 1144003926019784732)) (node (node (lf 64325524299827) (lf 1107960283042988040) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 945840589646643226) (lf 1761367) (lf 1761367)) (lf 3359007) (lf 927848737299611694)))) (node (node (node (node (lf 581641) (lf 963869287243235380) (lf 581641) (lf 581641)) (node (lf 30239992635415) (lf 1071931485487415304) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 137447141097508) (lf 5973401673) (lf 5973401673)) (lf 3195187)) (node (node (lf 7674638256168252850312) (lf 1135020366734786638) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107357) (lf 693632410759413774) (lf 12685107357) (lf 12685107357)) (node (lf 136904835670185) (lf 1099009158747635750) (lf 136904835670185) (lf 136904835670185)) (lf 3408241)) (node (node (lf 846764701413228692) (lf 9297978763947629002798) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 48933166964805) (lf 81367216209940) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023543) (lf 1108016358136594502) (lf 2023543) (lf 2023543)) (lf 878287699444989976)) (node (node (lf 26941189349391) (lf 9076437670186895654920) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965263) (lf 107756837699606) (lf 7583965263) (lf 7583965263)) (lf 1153061709118619886) (lf 1144003926154002462))) (node (node (node (lf 110512261243017) (lf 1080971125167358006) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639465) (lf 8559928838321111941132) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608357357961242) (lf 134148203790372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3506497)) (node (node (lf 116560313385109) (lf 1135024764781297750) (lf 116560313385109) (lf 116560313385109)) (node (lf 4228243487) (lf 882783596853903374) (lf 4228243487) (lf 4228243487)) (node (lf 16913399980) (lf 115454224416810) (lf 16913399980) (lf 16913399980)) (lf 3506553)) (node (node (lf 270365) (lf 666609719321985036) (lf 270365) (lf 270365)) (node (lf 127556839309448) (lf 1044916484390141972) (lf 127556839309448) (lf 127556839309448)) (lf 2039929) (lf 963859940656201752)) (node (node (lf 3288719401) (lf 74771488489480) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 1108013059601661974) (lf 14027399313) (lf 14027399313)) (lf 3482023) (lf 981891932425502760))) (node (node (node (lf 112160656195725) (lf 918844286085726280) (lf 112160656195725) (lf 112160656195725)) (node (lf 9150418326558640242840) (lf 76969169682444) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369941) (lf 111055640870950) (lf 8389369941) (lf 8389369941)) (lf 3359055)) (node (node (lf 101715094446217) (lf 5829855753602429288464) (lf 101715094446217) (lf 101715094446217)) (node (lf 499761) (lf 1125977980355821582) (lf 499761) (lf 499761)) (node (lf 131957436039342) (lf 1107993268392067122) (lf 131957436039342) (lf 131957436039342)) (lf 3441023)) (node (node (lf 1324087980348211239) (lf 17247551510) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12249052440094493458444) (lf 115454224138262) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 13946306041455445753914) (lf 900809546141335580)) (node (node (lf 11879653521) (lf 1071931485487136776) (lf 11879653521) (lf 11879653521)) (node (lf 46734814781461) (lf 909811792090578970) (lf 46734814781461) (lf 46734814781461)) (lf 3424537) (lf 963864889196724268))) (node (node (node (lf 1187857) (lf 927853686511222860) (lf 1187857) (lf 1187857)) (node (lf 137451705696443) (lf 666610814874189838) (lf 137451705696443) (lf 137451705696443)) (node (lf 778329) (lf 127550328717350) (lf 778329) (lf 778329)) (lf 3318163)) (node (node (lf 102265185861787) (lf 7822239228152575868956) (lf 102265185861787) (lf 102265185861787)) (node (lf 1613893) (lf 9003083042754686468110) (lf 1613893) (lf 1613893)) (node (lf 2007157) (lf 1071964470836248644) (lf 2007157) (lf 2007157)) (lf 900809545336029200)) (node (node (lf 127555161366664) (lf 1108013059601661985) (lf 127555161366664) (lf 127555161366664)) (node (lf 61028197556239) (lf 107756703268886) (lf 61028197556239) (lf 61028197556239)) (lf 14020102025498824769596) (lf 810737553727979550)) (node (node (lf 64324987297813) (lf 74771488653320) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 9224317877447106904090) (lf 65426781003847) (lf 65426781003847)) (lf 3490079) (lf 963877534318641198)))) (node (node (node (node (lf 319511) (lf 1135006073083625524) (lf 319511) (lf 319511)) (node (lf 65424633159703) (lf 9002920909869565952008) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 130849266090020) (lf 8120901717) (lf 8120901717)) (lf 3326259)) (node (node (lf 46731190542357) (lf 963886881576763476) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091061) (lf 7748326143371455447054) (lf 16980091061) (lf 16980091061)) (node (lf 136355079848104) (lf 4698030122) (lf 136355079848104) (lf 136355079848104)) (lf 3506545)) (node (node (lf 17044242358287) (lf 9298086854736732602422) (lf 17044242358287) (lf 17044242358287)) (node (lf 48933166964745) (lf 1044916484390043668) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826975031351) (lf 9003083075740035301450) (lf 69826975031351) (lf 69826975031351)) (lf 878296495538143256)) (node (node (lf 61026049810447) (lf 666607514191822856) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448785) (lf 115454224416790) (lf 5436448785) (lf 5436448785)) (lf 1056895) (lf 810740302842593320))) (node (node (node (lf 109962438312073) (lf 900822190994817082) (lf 109962438312073) (lf 109962438312073)) (node (lf 8120639529) (lf 666609713215078412) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855771) (lf 1098993765584617508) (lf 138003407855771) (lf 138003407855771)) (lf 3293509)) (node (node (lf 3691192343) (lf 1117012565295038554) (lf 3691192343) (lf 3691192343)) (node (lf 12819325103) (lf 1044913185855160334) (lf 12819325103) (lf 12819325103)) (node (lf 69826572574799) (lf 945866977925742634) (lf 69826572574799) (lf 69826572574799)) (lf 3244411)) (node (node (lf 1319069) (lf 78073982910478) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 84664945688598) (lf 50033081294923) (lf 50033081294923)) (lf 136905775554793) (lf 1116982327987077144)) (node (node (lf 3288702993) (lf 1098953083653898248) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 1107970178647621658) (lf 50033618231379) (lf 50033618231379)) (lf 3326221) (lf 1134999476013858856))) (node (node (node (lf 25840603766799) (lf 954873083104755784) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638576115755) (lf 76970511876108) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369885) (lf 134148203626534) (lf 8389369885) (lf 8389369885)) (lf 3195219)) (node (node (lf 101165808427144) (lf 9297870661063897497616) (lf 101165808427144) (lf 101165808427144)) (node (lf 401441) (lf 1107963581577969678) (lf 401441) (lf 401441)) (node (lf 13577380161132323209264) (lf 130849266253874) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 734170311808974864)) (node (node (lf 22542605918217) (lf 3355754529) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 2818883606) (lf 114912724082829) (lf 114912724082829)) (lf 140204713140411) (lf 954852741669879836)) (node (node (lf 1378133375436881971) (lf 74770146443272) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 102762974726248130400518164) (lf 84667093368858) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3244315) (lf 1144008874291871788))) (node (node (node (lf 82209907429036952849072140) (lf 981896882039767116) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 78067875889166) (lf 4094124085) (lf 4094124085)) (node (lf 106390194915959185433296928) (lf 137447141326886) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473761)) (node (node (lf 1286173) (lf 9297942726354516951070) (lf 1286173) (lf 1286173)) (node (lf 178126521466949) (lf 81366679207956) (lf 178126521466949) (lf 178126521466949)) (node (lf 68727329169461) (lf 9224317900536851087428) (lf 68727329169461) (lf 68727329169461)) (lf 927848735286345744)) (node (node (lf 1342130966160048171) (lf 630578717978099720) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 131405666967755) (lf 130849266024470) (lf 131405666967755) (lf 131405666967755)) (lf 1153060609606975676) (lf 900809546275553310)) (node (node (lf 134702591025301) (lf 74771488718856) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 4697931812) (lf 52232641372183) (lf 52232641372183)) (lf 3309861) (lf 1080971124630487086)))) (node (node (node (node (lf 2751668233) (lf 918834390481076278) (lf 2751668233) (lf 2751668233)) (node (lf 135252682408119) (lf 9076842994153359736840) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901657) (lf 945863679390810148) (lf 8120901657) (lf 8120901657)) (lf 3424567)) (node (node (lf 1243039680132481045) (lf 1080980471888609364) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1564735) (lf 78068144439310) (lf 1564735) (lf 1564735)) (node (lf 8255266891) (lf 134148203626538) (lf 8255266891) (lf 8255266891)) (lf 3309941)) (node (node (lf 86441664369572614550798350) (lf 7600959380553625829434) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 99135164195684672269221896) (lf 1125981278890672148) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140204444672215) (lf 9076870068527682142312) (lf 140204444672215) (lf 140204444672215)) (lf 819744752580083736)) (node (node (lf 131403519221903) (lf 9002677715489687502856) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448525) (lf 137447141326870) (lf 14027448525) (lf 14027448525)) (lf 2105599) (lf 918826693899681832))) (node (node (node (lf 42334217707533) (lf 963872585778118714) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639129) (lf 8781316788803793485836) (lf 12416639129) (lf 12416639129)) (node (lf 137453652033690) (lf 3355787302) (lf 137453652033690) (lf 137453652033690)) (lf 3539273)) (node (node (lf 47832447049751) (lf 1117024659922944112) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 78068681359374) (lf 12819292319) (lf 12819292319)) (node (lf 69826438094895) (lf 1071984262045827114) (lf 69826438094895) (lf 69826438094895)) (lf 3416479)) (node (node (lf 1315079681447624741) (lf 1071934784021995534) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 120410416455883) (lf 909811792090447894) (lf 120410416455883) (lf 120410416455883)) (lf 1153058410315284712) (lf 734173611149213724)) (node (node (lf 7583703057) (lf 8559982879317617229832) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 84667093270554) (lf 185823505596499) (lf 185823505596499)) (lf 3457297) (lf 810742501865848876))) (node (node (node (lf 96217938927759) (lf 981894680869027912) (lf 96217938927759) (lf 96217938927759)) (node (lf 67623924949019) (lf 1098955282677383180) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376087583) (lf 909834881834975270) (lf 6376087583) (lf 6376087583)) (lf 3342675)) (node (node (lf 50031738724379) (lf 7822176175558769311768) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 1107963581578133518) (lf 1564849) (lf 1564849)) (node (lf 16175194345) (lf 1071967769371164722) (lf 16175194345) (lf 16175194345)) (lf 878294295977984016)) (node (node (lf 26940786647049) (lf 17247551526) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 111055640772630) (lf 114912724033677) (lf 114912724033677)) (lf 139654890217658) (lf 1116982328255512604)) (node (node (lf 1482805) (lf 945830694041731080) (lf 1482805) (lf 1482805)) (node (lf 134154714497220) (lf 7453367395972985421850) (lf 134154714497220) (lf 134154714497220)) (lf 3375389) (lf 900815593925050414))) (node (node (node (lf 114908697059469) (lf 1144026466477916236) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094074925) (lf 909805195020648462) (lf 4094074925) (lf 4094074925)) (node (lf 1908841) (lf 1107996566926999590) (lf 1908841) (lf 1908841)) (lf 3162467)) (node (node (lf 85837127663781805736280084) (lf 7896107270340352737310) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 116561655931074) (lf 1107966880112623636) (lf 116561655931074) (lf 116561655931074)) (node (lf 139104933028053) (lf 1098989367538040902) (lf 139104933028053) (lf 139104933028053)) (lf 981874338628845584)) (node (node (lf 26941055131685) (lf 639585916293333000) (lf 26941055131685) (lf 26941055131685)) (node (lf 130855844045002) (lf 107756703334422) (lf 130855844045002) (lf 130855844045002)) (lf 115457138711704186634747966) (lf 954852741804097566)) (node (node (lf 134152768102548) (lf 1071931485487251464) (lf 134152768102548) (lf 134152768102548)) (node (lf 103367511432038939215151126) (lf 135247849373732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522857) (lf 1144009973803499566))))) (node (node (node (node (node (lf 122889) (lf 927840490224205876) (lf 122889) (lf 122889)) (node (lf 34638307680295) (lf 8560172030501967134728) (lf 34638307680295) (lf 34638307680295)) (node (lf 2015447) (lf 130849266024484) (lf 2015447) (lf 2015447)) (lf 3359023)) (node (node (lf 114910844559497) (lf 1080977171206242382) (lf 114910844559497) (lf 114910844559497)) (node (lf 8389107741) (lf 1125977980355657742) (lf 8389107741) (lf 8389107741)) (node (lf 136905372803273) (lf 1126015363751493670) (lf 136905372803273) (lf 136905372803273)) (lf 3285391)) (node (node (lf 103914386186381) (lf 9297978760649094119464) (lf 103914386186381) (lf 103914386186381)) (node (lf 5839118407) (lf 945837291111481364) (lf 5839118407) (lf 5839118407)) (node (lf 138555110105268) (lf 1071984262045827142) (lf 138555110105268) (lf 138555110105268)) (lf 1134996725959720976)) (node (node (lf 103365905588364) (lf 8559928836122088685576) (lf 103365905588364) (lf 103365905588364)) (node (lf 1712209) (lf 134148203626518) (lf 1712209) (lf 1712209)) (lf 140204578889919) (lf 1080953531370700830))) (node (node (node (lf 92919001391241) (lf 963877534855512118) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825655849) (lf 639588115719241740) (lf 3825655849) (lf 3825655849)) (node (lf 50033349713947) (lf 111055641034788) (lf 50033349713947) (lf 50033349713947)) (lf 3408193)) (node (node (lf 117110136348821) (lf 1080981569252753494) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309039) (lf 1071934784022020110) (lf 4228309039) (lf 4228309039)) (node (lf 16174915757) (lf 1071964470836232234) (lf 16174915757) (lf 16174915757)) (lf 3424633)) (node (node (lf 104464343359642) (lf 74769341095944) (lf 104464343359642) (lf 104464343359642)) (node (lf 128106595131529) (lf 1071938082556952596) (lf 128106595131529) (lf 128106595131529)) (lf 139654621749430) (lf 927831143637172248)) (node (node (lf 130854635823246) (lf 74769609441288) (lf 130854635823246) (lf 130854635823246)) (node (lf 16174948557) (lf 1108000964973576214) (lf 16174948557) (lf 16174948557)) (lf 3252619) (lf 963862690173468712))) (node (node (node (lf 112711552868493) (lf 1116994973108994106) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416524441) (lf 76970511745036) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 137447141097510) (lf 8389369947) (lf 8389369947)) (lf 3391821)) (node (node (lf 84628054252200188107210772) (lf 1135043458626453624) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9371806279240076607646) (lf 1044913185855193102) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140203773255855) (lf 107756837699634) (lf 140203773255855) (lf 140203773255855)) (lf 3359103)) (node (node (lf 3154452519) (lf 17247289366) (lf 3154452519) (lf 3154452519)) (node (lf 42336231399437) (lf 2818867222) (lf 42336231399437) (lf 42336231399437)) (lf 69827377979483) (lf 810737553593761820)) (node (node (lf 11879686313) (lf 74771488604168) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 1125984577425555482) (lf 1744981) (lf 1744981)) (lf 3326229) (lf 927836092177694764))) (node (node (node (lf 113260302041231) (lf 1135017070347386952) (lf 113260302041231) (lf 113260302041231)) (node (lf 138001394393243) (lf 9076743917160580661260) (lf 138001394393243) (lf 138001394393243)) (node (lf 6375989279) (lf 1107993268392067110) (lf 6375989279) (lf 6375989279)) (lf 3359067)) (node (node (lf 120407194837147) (lf 9297870667660967264284) (lf 120407194837147) (lf 120407194837147)) (node (lf 1614019) (lf 9224317870850037137422) (lf 1614019) (lf 1614019)) (node (lf 16174948529) (lf 1108013059601662002) (lf 16174948529) (lf 16174948529)) (lf 819744752043212816)) (node (node (lf 128105521160329) (lf 127550328717345) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556295) (lf 135247849373718) (lf 61028197556295) (lf 61028197556295)) (lf 14020102025499227619388) (lf 756694358199435294)) (node (node (lf 29140480991253) (lf 1125974681820905480) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 1044919782925189146) (lf 65426915254343) (lf 65426915254343)) (lf 3408159) (lf 954858789453594670)))) (node (node (node (node (lf 188431) (lf 981883685752750132) (lf 188431) (lf 188431)) (node (lf 65424633258023) (lf 1098953083654291464) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 4698030116) (lf 8120901719) (lf 8120901719)) (lf 3227955)) (node (node (lf 7674638256168252833928) (lf 1135020368882270286) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091067) (lf 693632411296284686) (lf 16980091067) (lf 16980091067)) (node (lf 136355549880520) (lf 1108016358136594470) (lf 136355549880520) (lf 136355549880520)) (lf 3441009)) (node (node (lf 846764701413228684) (lf 9371900848231422787630) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 57729259987013) (lf 882786895388786708) (lf 57729259987013) (lf 57729259987013)) (node (lf 69827109511255) (lf 1126030756914511942) (lf 69827109511255) (lf 69827109511255)) (lf 734173610880778264)) (node (node (lf 25841409253391) (lf 666607513118081032) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 1044942872669356054) (lf 5436465169) (lf 5436465169)) (lf 1153061709118619838) (lf 774711505823563816))) (node (node (node (lf 92369178460297) (lf 1116992774085738550) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825639449) (lf 8781289767206029213708) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357895706) (lf 135247849635876) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522881)) (node (node (lf 116560313417877) (lf 1144031964036055126) (lf 116560313417877) (lf 116560313417877)) (node (lf 8523341871) (lf 78070023503886) (lf 8523341871) (lf 8523341871)) (node (lf 16107798700) (lf 130849266253866) (lf 16107798700) (lf 16107798700)) (lf 3539321)) (node (node (lf 270361) (lf 76974471168012) (lf 270361) (lf 270361)) (node (lf 127557309112456) (lf 882786895523250196) (lf 127557309112456) (lf 127557309112456)) (lf 113643749955258445950812216) (lf 981874339165716504)) (node (node (lf 3288719377) (lf 909801896485765128) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 1099009158747635734) (lf 16174948497) (lf 16174948497)) (lf 3514795) (lf 1080956280485314600))) (node (node (node (lf 112161729937549) (lf 918844288233209928) (lf 112161729937549) (lf 112161729937549)) (node (lf 1531963) (lf 1071933684510392332) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 115454224252966) (lf 6241820701) (lf 6241820701)) (lf 3440975)) (node (node (lf 828750302635262088) (lf 6420151563962208682000) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 499745) (lf 78070023602190) (lf 499745) (lf 499745)) (node (lf 139654017433774) (lf 111055641034802) (lf 139654017433774) (lf 139654017433774)) (lf 3473791)) (node (node (lf 1384489) (lf 127550328414230) (lf 1384489) (lf 1384489)) (node (lf 12249052440094493409292) (lf 127550328438806) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 13946297033705294348346) (lf 918823944650850332)) (node (node (lf 16174686377) (lf 1098953083654012936) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158293) (lf 945840589646413850) (lf 64327135158293) (lf 64327135158293)) (lf 3473689) (lf 981891932693938220))) (node (node (node (lf 9346855575561) (lf 954875282128011340) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451571470490) (lf 8781316789903305113614) (lf 137451571470490) (lf 137451571470490)) (node (lf 778321) (lf 130849266253862) (lf 778321) (lf 778321)) (lf 3375457)) (node (node (lf 119857371906203) (lf 9297978754052024352796) (lf 119857371906203) (lf 119857371906203)) (node (lf 46734412161093) (lf 9076870019049658892302) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727597867093) (lf 1098986069003124804) (lf 68727597867093) (lf 68727597867093)) (lf 900827137522073616)) (node (node (lf 127555698237576) (lf 5460866824533992112136) (lf 127555698237576) (lf 127555698237576)) (node (lf 61028197523471) (lf 4697964566) (lf 61028197523471) (lf 61028197523471)) (lf 16980599029) (lf 819744752982736926)) (node (node (lf 93089501971846011145191444) (lf 1044909887320309768) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 9224416956638909235226) (lf 47834326425623) (lf 47834326425623)) (lf 3522847) (lf 981880387217866798)))) (node (node (node (node (lf 581655) (lf 1144013272338382900) (lf 581655) (lf 581655)) (node (lf 93696104730989123407855638) (lf 8560235080896750436360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 135247849472036) (lf 5973385241) (lf 5973385241)) (lf 3391797)) (node (node (lf 46732801155093) (lf 981901277938794580) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 8781343811501069385742) (lf 12684992669) (lf 12684992669)) (node (lf 8255299691) (lf 111055640870954) (lf 8255299691) (lf 8255299691)) (lf 3539313)) (node (node (lf 86440483642843358226989070) (lf 9298113876334496874550) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 57729259986953) (lf 1071938082556919828) (lf 57729259986953) (lf 57729259986953)) (node (lf 1684415537923154006) (lf 9076870052035007725642) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 783715955561054232)) (node (node (lf 61026049777679) (lf 666607514460258312) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 127550328717334) (lf 7583965257) (lf 7583965257)) (lf 1056893) (lf 819747502097350696))) (node (node (node (lf 1155085) (lf 918836589504331834) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 666609713483513868) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 1108000964973576228) (lf 138003407790235) (lf 138003407790235)) (lf 3342661)) (node (node (lf 47832447000599) (lf 1117012567442522202) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 1071934784022036494) (lf 12819325087) (lf 12819325087)) (node (lf 69826572574767) (lf 1126010965704917034) (lf 69826572574767) (lf 69826572574767)) (lf 3342715)) (node (node (lf 1319065) (lf 78073982926862) (lf 1319065) (lf 1319065)) (node (lf 1486246156383649867) (lf 84665214124054) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 136905775554745) (lf 1134996726496591896)) (node (node (lf 7583703085) (lf 1107960283042856968) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157846528083) (lf 1125984577425539098) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3375377) (lf 1135014319756378152))) (node (node (node (lf 43432789811215) (lf 954873085252239432) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638576115739) (lf 1107962482066243596) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376087639) (lf 135247849472038) (lf 6376087639) (lf 6376087639)) (lf 3227987)) (node (node (lf 1269787) (lf 9297978747454954586128) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 8781532962685419290638) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 13577380161132323012656) (lf 135247849635890) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 734172510832263184)) (node (node (lf 57727112241189) (lf 4697931809) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 3355754518) (lf 13758980293) (lf 13758980293)) (lf 139105067032763) (lf 963859940924637212)) (node (node (lf 168228903354419) (lf 882780298319020040) (lf 168228903354419) (lf 168228903354419)) (node (lf 134704470319301) (lf 945840589646479386) (lf 134704470319301) (lf 134704470319301)) (lf 3277083) (lf 810743601377476654))) (node (node (node (lf 82209907429036952849072136) (lf 1080976071694614604) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 78068144324622) (lf 4094124077) (lf 4094124077)) (node (lf 17181573280) (lf 945866977925742630) (lf 17181573280) (lf 17181573280)) (lf 3490145)) (node (node (lf 15944730714125) (lf 7379517371482252951582) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 81368558256148) (lf 117111747322053) (lf 117111747322053)) (node (lf 1675407239156768820) (lf 8781695121958818873412) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 954852740864573456)) (node (node (lf 1342130966965354539) (lf 8559919828922833928200) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912858300559) (lf 134148203560982) (lf 114912858300559) (lf 114912858300559)) (lf 2089087) (lf 900827138461597726)) (node (node (lf 134702859460757) (lf 909801896485994504) (lf 134702859460757) (lf 134702859460757)) (node (lf 65427317907479) (lf 111055640772644) (lf 65427317907479) (lf 65427317907479)) (lf 3326245) (lf 1116988376039227438)))) (node (node (node (node (lf 22541666230281) (lf 927841589735833654) (lf 22541666230281) (lf 22541666230281)) (node (lf 16510288055) (lf 9003083039456151584776) (lf 16510288055) (lf 16510288055)) (node (lf 1794139) (lf 1044942872669356068) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 1243039680132513813) (lf 1135023665269669972) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341815) (lf 78068681310222) (lf 4228341815) (lf 4228341815)) (node (lf 8255266859) (lf 135247849472042) (lf 8255266859) (lf 8255266859)) (lf 3211639)) (node (node (lf 86441664369572614550765582) (lf 8855337977568157040698) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99135754527527676485877768) (lf 81367216242708) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140204444672183) (lf 837759151089598488)) (node (node (lf 131404458745999) (lf 9076464691784659927048) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448521) (lf 945866977925742614) (lf 14027448521) (lf 14027448521)) (lf 2105597) (lf 927833893154439208))) (node (node (node (lf 42334217805837) (lf 981886984287633466) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 9002677717688710758412) (lf 16711622839) (lf 16711622839)) (node (lf 137453651968154) (lf 107756703268902) (lf 137453651968154) (lf 137453651968154)) (lf 3244363)) (node (node (lf 5838921751) (lf 1135039058432458864) (lf 5838921751) (lf 5838921751)) (node (lf 17114325175) (lf 882783596853936142) (lf 17114325175) (lf 17114325175)) (node (lf 13503521126143666798638) (lf 1108013059601661994) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3441021)) (node (node (lf 160531650773029) (lf 1071934785297694734) (lf 160531650773029) (lf 160531650773029)) (node (lf 113263389532354) (lf 1071941381091704854) (lf 113263389532354) (lf 113263389532354)) (lf 1153058410315284664) (lf 756694358065217564)) (node (node (lf 11879702701) (lf 74769341120520) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 909811792090546202) (lf 120410953392339) (lf 120410953392339)) (lf 3490065) (lf 819749701120606252))) (node (node (node (lf 113810124972175) (lf 1080973872671359048) (lf 113810124972175) (lf 113810124972175)) (node (lf 67623924883483) (lf 1107962482066341900) (lf 67623924883483) (lf 67623924883483)) (node (lf 6376054863) (lf 945863679390810150) (lf 6376054863) (lf 6376054863)) (lf 3391829)) (node (node (lf 50031738740763) (lf 7600842268271616311320) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 7748542316153569624078) (lf 1548473) (lf 1548473)) (node (lf 16175194321) (lf 1107996566926999602) (lf 16175194321) (lf 16175194321)) (lf 774708755769425936)) (node (node (lf 57727112224777) (lf 127550328455201) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432077) (lf 115454224154646) (lf 14027432077) (lf 14027432077)) (lf 138555311210682) (lf 1116999920441557020)) (node (node (lf 31339638579237) (lf 1044909887320277000) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112082825364) (lf 7748515301152875118618) (lf 117112082825364) (lf 117112082825364)) (lf 3391773) (lf 900827139535339566))) (node (node (node (lf 114908697059465) (lf 954876381639639118) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094074909) (lf 945833992576483342) (lf 4094074909) (lf 4094074909)) (node (lf 66528037642313) (lf 1126010965704917030) (lf 66528037642313) (lf 66528037642313)) (lf 3228003)) (node (node (lf 85837127663781805736280076) (lf 9298059819944828796958) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561924366530) (lf 81366410887188) (lf 116561924366530) (lf 116561924366530)) (node (lf 139104933028021) (lf 1126010965704917062) (lf 139104933028021) (lf 139104933028021)) (lf 981891930814890000)) (node (node (lf 33538124898341) (lf 639585916427550728) (lf 33538124898341) (lf 33538124898341)) (node (lf 114363102478478) (lf 4698030102) (lf 114363102478478) (lf 114363102478478)) (lf 115457138711704186634616894) (lf 963859941058854942)) (node (node (lf 134153036538004) (lf 1098953083654127624) (lf 134153036538004) (lf 134153036538004)) (node (lf 103367511432038939215052822) (lf 3355787300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244331) (lf 819754099167117364))))) (node (node (node (node (node (lf 188425) (lf 927848737702264884) (lf 188425) (lf 188425)) (node (lf 34638307680279) (lf 8781532959386884407304) (lf 34638307680279) (lf 34638307680279)) (node (lf 16510542034) (lf 134148203560996) (lf 16510542034) (lf 16510542034)) (lf 3457327)) (node (node (lf 6493974569610265067656) (lf 1080977173353726030) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107381) (lf 693632410356760590) (lf 12685107381) (lf 12685107381)) (node (lf 136905372803241) (lf 1071984262045827110) (lf 136905372803241) (lf 136905372803241)) (lf 3309935)) (node (node (lf 103914386137229) (lf 9371900844932887904296) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646665) (lf 1044916484390027284) (lf 1646665) (lf 1646665)) (node (lf 136355885252788) (lf 1108013059601662022) (lf 136355885252788) (lf 136355885252788)) (lf 1144003925214478352)) (node (node (lf 1433647) (lf 8781289765007005958152) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 135247849472022) (lf 5436465229) (lf 5436465229)) (lf 140204578824383) (lf 1116982328389730334))) (node (node (node (lf 110511187435657) (lf 981884785264377910) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825655833) (lf 639588116256112652) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694811) (lf 115454224416804) (lf 67626072694811) (lf 67626072694811)) (lf 3440961)) (node (node (lf 98966516727957) (lf 1080981571400237142) (lf 98966516727957) (lf 98966516727957)) (node (lf 4228309023) (lf 1107963581577854990) (lf 4228309023) (lf 4228309023)) (node (lf 16980222125) (lf 1098986069003108394) (lf 16980222125) (lf 16980222125)) (lf 3449251)) (node (node (lf 104464343359630) (lf 74775448043528) (lf 104464343359630) (lf 104464343359630)) (node (lf 128107132035209) (lf 1098959680723828756) (lf 128107132035209) (lf 128107132035209)) (lf 136356019486902) (lf 927848735823216664)) (node (node (lf 1450033) (lf 74770146312200) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1126015363751493654) (lf 14027432081) (lf 14027432081)) (lf 3350935) (lf 963877533915988008))) (node (node (node (lf 112711552966797) (lf 1135009371618508858) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622825) (lf 945832893064855564) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 107756703334438) (lf 6241869853) (lf 6241869853)) (lf 3457357)) (node (node (lf 84628054252200188107210760) (lf 1144050655733727352) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516157) (lf 1071934784022069262) (lf 516157) (lf 516157)) (node (lf 139654084813006) (lf 909834881834975282) (lf 139654084813006) (lf 139654084813006)) (lf 3383707)) (node (node (lf 3691323431) (lf 2818842646) (lf 3691323431) (lf 3691323431)) (node (lf 51132458688525) (lf 3355738134) (lf 51132458688525) (lf 51132458688525)) (lf 68727731871803) (lf 819744752848519196)) (node (node (lf 11879686289) (lf 909801896485879816) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369477) (lf 84665751126042) (lf 48933972369477) (lf 48933972369477)) (lf 3375385) (lf 927848737165393964))) (node (node (node (lf 113261375783055) (lf 1144024267454660680) (lf 113261375783055) (lf 113261375783055)) (node (lf 138001528610971) (lf 8781695091172493295628) (lf 138001528610971) (lf 138001528610971)) (node (lf 8523603999) (lf 111055641034790) (lf 8523603999) (lf 8523603999)) (lf 3391835)) (node (node (lf 120409073885339) (lf 9371657643955939688476) (lf 120409073885339) (lf 120409073885339)) (node (lf 1663171) (lf 8781695092272004923406) (lf 1663171) (lf 1663171)) (node (lf 132506789224625) (lf 1108019656671526962) (lf 132506789224625) (lf 132506789224625)) (lf 837759150552727568)) (node (node (lf 101166882300040) (lf 130849266253857) (lf 101166882300040) (lf 101166882300040)) (node (lf 43435743043599) (lf 137447141064726) (lf 43435743043599) (lf 43435743043599)) (lf 114852675792889672658288700) (lf 774708756708950046)) (node (node (lf 64324987412517) (lf 74770146476040) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 1125984577425817626) (lf 48934106488855) (lf 48934106488855)) (lf 3440927) (lf 954870335063883822)))) (node (node (node (node (lf 319503) (lf 1080962877555081268) (lf 319503) (lf 319503)) (node (lf 65424633258007) (lf 8560199052099731406856) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401625) (lf 111055640870948) (lf 5973401625) (lf 5973401625)) (lf 3277107)) (node (node (lf 1220629) (lf 1144027565989544014) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 693632412638461966) (lf 12685058221) (lf 12685058221)) (node (lf 136355549880488) (lf 1126030756914511910) (lf 136355549880488) (lf 136355549880488)) (lf 3457393)) (node (node (lf 846764701413179532) (lf 7896107283534492270646) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 40136939708425) (lf 81368558387220) (lf 40136939708425) (lf 40136939708425)) (node (lf 69827109511223) (lf 1108019656671526982) (lf 69827109511223) (lf 69827109511223)) (lf 756694357796782104)) (node (node (lf 61026049810471) (lf 5682263782215928414216) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448841) (lf 1107993268392067094) (lf 5436448841) (lf 5436448841)) (lf 1153061709118554302) (lf 783718705078321192))) (node (node (node (lf 109961364504713) (lf 1135007172595253302) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639541) (lf 9002650696090946486284) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 1071967769371164708) (lf 138003407855819) (lf 138003407855819)) (lf 3547567)) (node (node (lf 30238650343447) (lf 1080983768276009050) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341855) (lf 909805195020779534) (lf 8523341855) (lf 8523341855)) (node (lf 16913105068) (lf 134148203790378) (lf 16913105068) (lf 16913105068)) (lf 3187075)) (node (node (lf 270353) (lf 76974471397388) (lf 270353) (lf 270353)) (node (lf 1044949476249731208) (lf 1098959680724058132) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 113643749955258445145505848) (lf 981891931351760920)) (node (node (lf 7583703087) (lf 1044909887320145928) (lf 7583703087) (lf 7583703087)) (node (lf 8855378520966094717072) (lf 1126030756914511894) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3547567) (lf 1080971124227833896))) (node (node (node (lf 112161730035853) (lf 927851485340483656) (lf 112161730035853) (lf 112161730035853)) (node (lf 33539064487979) (lf 1098955282677268492) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369933) (lf 127550328553510) (lf 8389369933) (lf 8389369933)) (lf 3457359)) (node (node (lf 87971199090824) (lf 7600743184681767469072) (lf 87971199090824) (lf 87971199090824)) (node (lf 1056829) (lf 909805195020877838) (lf 1056829) (lf 1056829)) (node (lf 1974385) (lf 115454224416818) (lf 1974385) (lf 1974385)) (lf 3506559)) (node (node (lf 26940786663461) (lf 135247849332758) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 130849265975318) (lf 114912724082885) (lf 114912724082885)) (lf 13946306040904549089338) (lf 927831143905607708)) (node (node (lf 16174686353) (lf 1107960283042971656) (lf 16174686353) (lf 16174686353)) (node (lf 64327135043605) (lf 1071941381091835930) (lf 64327135043605) (lf 64327135043605)) (lf 3490073) (lf 1080958479508570156))) (node (node (node (lf 82208726765350394861289480) (lf 963882481382768716) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 137451705688218) (lf 693632409685639182) (lf 137451705688218) (lf 137451705688218)) (node (lf 1056863) (lf 134148203790374) (lf 1056863) (lf 1056863)) (lf 3408225)) (node (node (lf 119859250954395) (lf 9298086840443081441308) (lf 119859250954395) (lf 119859250954395)) (node (lf 178125984563269) (lf 9224443971639603740686) (lf 178125984563269) (lf 178125984563269)) (node (lf 68727597867061) (lf 7748542345840383574084) (lf 68727597867061) (lf 68727597867061)) (lf 918823943845543952)) (node (node (lf 32438747504683) (lf 630578717038575624) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465358) (lf 111055640805398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139105067245757) (lf 837759151492251678)) (node (node (lf 93091568025198314593337364) (lf 1071931485487185928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 3355754532) (lf 65426781003799) (lf 65426781003799)) (lf 3178789) (lf 981891932828155950)))) (node (node (node (node (lf 581671) (lf 837769597188259894) (lf 581671) (lf 581671)) (node (lf 93696104730989123407757334) (lf 8781695088973470040072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 137447141163044) (lf 8120901705) (lf 8120901705)) (lf 3424565)) (node (node (lf 46732801187861) (lf 981901280086278228) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 9224065669270903930894) (lf 16980091053) (lf 16980091053)) (node (lf 7449960523) (lf 115454224252970) (lf 7449960523) (lf 7449960523)) (lf 3178869)) (node (node (lf 86441664234464075638292494) (lf 9298239977124063477814) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 57730333745221) (lf 1098959680723795988) (lf 57730333745221) (lf 57730333745221)) (node (lf 1684412239320891446) (lf 9003056058540317540434) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 878297595049787416)) (node (node (lf 91277957943850287122169870) (lf 666607514997129224) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416017) (lf 134148203790358) (lf 5436416017) (lf 5436416017)) (lf 1056889) (lf 837761900606865448))) (node (node (node (lf 24740957921293) (lf 927843788759089210) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639157) (lf 666609714020384780) (lf 12416639157) (lf 12416639157)) (node (lf 137453652033738) (lf 1071984262045827108) (lf 137453652033738) (lf 137453652033738)) (lf 3424585)) (node (node (lf 3691241495) (lf 1135026963804553306) (lf 3691241495) (lf 3691241495)) (node (lf 17114325179) (lf 1098956382188912654) (lf 17114325179) (lf 17114325179)) (node (lf 62129856700463) (lf 1098993765584617514) (lf 62129856700463) (lf 62129856700463)) (lf 3375485)) (node (node (lf 1319057) (lf 78073982959630) (lf 1319057) (lf 1319057)) (node (lf 1486246157188956235) (lf 84665750994966) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 136905775456441) (lf 1135014318682636312)) (node (node (lf 3288670225) (lf 1125974681820774408) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 84665214222362) (lf 185823237144659) (lf 185823237144659)) (lf 3408145) (lf 1144006675268616232))) (node (node (node (lf 43433863553039) (lf 963880282359513160) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439015923739) (lf 76969169731596) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087631) (lf 137447141163046) (lf 6376087631) (lf 6376087631)) (lf 3277139)) (node (node (lf 32437673631771) (lf 6420178589958019465240) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 1044913185855422478) (lf 1564861) (lf 1564861)) (node (lf 111225898279995991730552880) (lf 137447141326898) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 734173610343907344)) (node (node (lf 57727649128487) (lf 10805100582) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980237) (lf 107756703236118) (lf 13758980237) (lf 13758980237)) (lf 140204578660539) (lf 981891931620196380)) (node (node (lf 168229171789875) (lf 74771488620552) (lf 168229171789875) (lf 168229171789875)) (node (lf 134704470319253) (lf 1098962979258777626) (lf 134704470319253) (lf 134704470319253)) (lf 3293467) (lf 819750800632234030))) (node (node (node (lf 82209907429036952849055752) (lf 1117004868713644108) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 78068681195534) (lf 4094124061) (lf 4094124061)) (node (lf 2900074) (lf 1071967769371164710) (lf 2900074) (lf 2900074)) (lf 3514795)) (node (node (lf 85835946946058649289785356) (lf 7600878300367170224158) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 954875284611965122) (lf 945837291111366676) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1675405039931916340) (lf 945866977925742662) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 963859940119330832)) (node (node (lf 1342130966965370923) (lf 639585915353808904) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 131405666967695) (lf 135247849406486) (lf 131405666967695) (lf 131405666967695)) (lf 69827243728991) (lf 918823944785068062)) (node (node (lf 103366442524820) (lf 945830694041829384) (lf 103366442524820) (lf 103366442524820)) (node (lf 65426780905495) (lf 127550328455204) (lf 65426780905495) (lf 65426780905495)) (lf 3326247) (lf 1135002774548742190)))) (node (node (node (node (lf 40133852274697) (lf 927848737836482614) (lf 40133852274697) (lf 40133852274697)) (node (lf 16510337207) (lf 5682236762817187397644) (lf 16510337207) (lf 16510337207)) (node (lf 67626206978123) (lf 1071964470836232228) (lf 67626206978123) (lf 67626206978123)) (lf 3506491)) (node (node (lf 99516339658901) (lf 1144030864524427348) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228341807) (lf 78070023487502) (lf 4228341807) (lf 4228341807)) (node (lf 7181262891) (lf 107756837699626) (lf 7181262891) (lf 7181262891)) (lf 3252619)) (node (node (lf 105014032031887) (lf 9371846811632964010042) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754527527676485861384) (lf 882786895388819476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905775308983) (lf 878304192119652376)) (node (node (lf 104465417232526) (lf 693629111150755848) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948559) (lf 1071967769371164694) (lf 16174948559) (lf 16174948559)) (lf 2105593) (lf 927848736896958504))) (node (node (node (lf 1207006484530069517) (lf 981891933633462330) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416622761) (lf 9076464693983683182604) (lf 12416622761) (lf 12416622761)) (node (lf 1126020317460381850) (lf 4697964582) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260747)) (node (node (lf 1253401) (lf 1135039060579942512) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 78070023536654) (lf 12819226783) (lf 12819226783)) (node (lf 140203907735759) (lf 1099009158747635754) (lf 140203907735759) (lf 140203907735759)) (lf 3473789)) (node (node (lf 160532187643941) (lf 1098956383061966862) (lf 160532187643941) (lf 160532187643941)) (node (lf 119860459299010) (lf 1107970178647539734) (lf 119860459299010) (lf 119860459299010)) (lf 1153058410315186360) (lf 774708756574732316)) (node (node (lf 11879702697) (lf 74769609555976) (lf 11879702697) (lf 11879702697)) (node (lf 117661972979906) (lf 945840589646381082) (lf 117661972979906) (lf 117661972979906)) (lf 3522833) (lf 837764099630121004))) (node (node (node (lf 113811198713999) (lf 1080973874818842696) (lf 113811198713999) (lf 113811198713999)) (node (lf 94902964506261946789871642) (lf 9076680866765797359628) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8523604055) (lf 1044942872669356070) (lf 8523604055) (lf 8523604055)) (lf 3424597)) (node (node (lf 1270064576834273307) (lf 7896026202248525037592) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548465) (lf 8560199055398266290190) (lf 1548465) (lf 1548465)) (node (lf 132507192074449) (lf 1108000964973576242) (lf 132507192074449) (lf 132507192074449)) (lf 783715955024183312)) (node (node (lf 57727649128457) (lf 130849265991713) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758931085) (lf 127550328455190) (lf 13758931085) (lf 13758931085)) (lf 139654822838458) (lf 1134996726765027356)) (node (node (lf 33538661834789) (lf 1071931485487153160) (lf 33538661834789) (lf 33538661834789)) (node (lf 134154714497172) (lf 9224254827052323602458) (lf 134154714497172) (lf 134154714497172)) (lf 3473693) (lf 918829992434565166))) (node (node (node (lf 114910844559503) (lf 954876383787122766) (lf 114910844559503) (lf 114910844559503)) (node (lf 8389107765) (lf 1044913185855029262) (lf 8389107765) (lf 8389107765)) (node (lf 66528037642281) (lf 1071972167417741350) (lf 66528037642281) (lf 66528037642281)) (lf 3260771)) (node (node (lf 85837127663781805736230924) (lf 9298086841542593069086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 81367216193556) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905641074869) (lf 1044950569250865222) (lf 136905641074869) (lf 136905641074869)) (lf 1080953530431176720)) (node (node (lf 24741897609229) (lf 639585916695986184) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074416656526) (lf 111055640870934) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 115457138711704186097745982) (lf 963877533244899358)) (node (node (lf 1499191) (lf 1107960283043086344) (lf 1499191) (lf 1499191)) (node (lf 16510542034) (lf 4697964580) (lf 16510542034) (lf 16510542034)) (lf 3260715) (lf 837768497676632116))))) (node (node (node (node (node (lf 319497) (lf 954862087988478004) (lf 319497) (lf 319497)) (node (lf 65425170161715) (lf 1044909887320539144) (lf 65425170161715) (lf 65425170161715)) (node (lf 5973401685) (lf 135247849406500) (lf 5973401685) (lf 5973401685)) (lf 3162419)) (node (node (lf 7674638256168252850316) (lf 1117005968225271886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107373) (lf 693632410490978318) (lf 12685107373) (lf 12685107373)) (node (lf 132506789159081) (lf 1108013059601661990) (lf 132506789159081) (lf 132506789159081)) (lf 3375473)) (node (node (lf 720662262378037388) (lf 6862999537914772619308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120453701) (lf 1098959680723779604) (lf 44535120453701) (lf 44535120453701)) (node (lf 138554908508340) (lf 1099009158747635782) (lf 138554908508340) (lf 138554908508340)) (lf 734172511369134104)) (node (node (lf 26941189349415) (lf 9002650693891923230728) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465225) (lf 137447141163030) (lf 5436465225) (lf 5436465225)) (lf 140204310388927) (lf 1134996726899245086))) (node (node (node (lf 110512261177481) (lf 1080963977066709046) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639543) (lf 7453124193896525578252) (lf 8120639543) (lf 8120639543)) (node (lf 67626072629275) (lf 127550328717348) (lf 67626072629275) (lf 67626072629275)) (lf 3473729)) (node (node (lf 116558702772373) (lf 1117010366271782998) (lf 116558702772373) (lf 116558702772373)) (node (lf 8523341879) (lf 78068681326606) (lf 8523341879) (lf 8523341879)) (node (lf 16913400012) (lf 111055641034794) (lf 16913400012) (lf 16913400012)) (lf 3473785)) (node (node (lf 270367) (lf 1044909887320236040) (lf 270367) (lf 270367)) (node (lf 127557309112516) (lf 1125981278890704916) (lf 127557309112516) (lf 127557309112516)) (lf 139654554370230) (lf 954852741401444376)) (node (node (lf 3288719405) (lf 882780298318888968) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 1071984262045827094) (lf 16174948553) (lf 16174948553)) (lf 3449251) (lf 981877088682983464))) (node (node (node (lf 94568470151309) (lf 1144016570873266234) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622809) (lf 1107962482066112524) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 4698030118) (lf 6241820749) (lf 6241820749)) (lf 3490125)) (node (node (lf 84628054252200188107194376) (lf 1144052854756982908) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516145) (lf 1098956382188945422) (lf 516145) (lf 516145)) (node (lf 139654084812974) (lf 1044942872669356082) (lf 139654084812974) (lf 139654084812974)) (lf 3408255)) (node (node (lf 3691372583) (lf 10805100566) (lf 3691372583) (lf 3691372583)) (node (lf 51132458639373) (lf 4697915414) (lf 51132458639373) (lf 51132458639373)) (lf 69827243499579) (lf 837759151358033948)) (node (node (lf 16174686381) (lf 1044909887320260616) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 84667093303322) (lf 64327135158341) (lf 64327135158341)) (lf 3408153) (lf 954857689941966892))) (node (node (node (lf 113261375897743) (lf 927853684363739212) (lf 113261375897743) (lf 113261375897743)) (node (lf 104466222637210) (lf 9076897039547911536652) (lf 104466222637210) (lf 104466222637210)) (node (lf 778333) (lf 115454224416806) (lf 778333) (lf 778333)) (lf 3490139)) (node (node (lf 120409073901723) (lf 9297942725255005323292) (lf 120409073901723) (lf 120409073901723)) (node (lf 1728707) (lf 9076842997451894620174) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 909834881834991684) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 878304191582781456)) (node (node (lf 127555698294953) (lf 1044950569250865185) (lf 127555698294953) (lf 127555698294953)) (node (lf 52232104534031) (lf 3355787286) (lf 52232104534031) (lf 52232104534031)) (lf 14020102025499227422780) (lf 783715955963707422)) (node (node (lf 64324987412501) (lf 882780298319052808) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254295) (lf 9224281848650087874586) (lf 65426915254295) (lf 65426915254295)) (lf 3473695) (lf 963865988708352046)))) (node (node (node (node (lf 581647) (lf 1116991674574110772) (lf 581647) (lf 581647)) (node (lf 65425170161703) (lf 8781559980984648679432) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385289) (lf 127550328553508) (lf 5973385289) (lf 5973385289)) (lf 3309875)) (node (node (lf 29139004497941) (lf 963886879429279828) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 7453178238191565750286) (lf 12685058205) (lf 12685058205)) (node (lf 131957033337000) (lf 1108019656671526950) (lf 131957033337000) (lf 131957033337000)) (lf 3482023)) (node (node (lf 1302559) (lf 9298059833138968330294) (lf 1302559) (lf 1302559)) (node (lf 57730333745223) (lf 945837291111497748) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528440148023) (lf 8781695125257353756746) (lf 66528440148023) (lf 66528440148023)) (lf 774708756306296856)) (node (node (lf 61027123585067) (lf 666607514057605128) (lf 61027123585067) (lf 61027123585067)) (node (lf 7583965261) (lf 111055641034774) (lf 7583965261) (lf 7583965261)) (lf 1153061708850118846) (lf 878297596123529256))) (node (node (node (lf 109962438246537) (lf 1144014371850010678) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825541145) (lf 666609713080860684) (lf 3825541145) (lf 3825541145)) (node (lf 120410684874907) (lf 1107996566926999588) (lf 120410684874907) (lf 120410684874907)) (lf 3178821)) (node (node (lf 47830836387863) (lf 1080983770423492698) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325111) (lf 945833992576614414) (lf 12819325111) (lf 12819325111)) (node (lf 1957999) (lf 137447141326890) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 1319071) (lf 693632416597884942) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 9003056024455457079316) (lf 1663051) (lf 1663051)) (lf 113643749955257345633878072) (lf 1080953530968047640)) (node (node (lf 3288703017) (lf 1071931485487022088) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 1108019656671526934) (lf 1728595) (lf 1728595)) (lf 3244301) (lf 1116985077504344104))) (node (node (node (lf 1171471) (lf 927851487487967304) (lf 1171471) (lf 1171471)) (node (lf 33539064487963) (lf 882782497342275596) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241755165) (lf 130849266090022) (lf 6241755165) (lf 6241755165)) (lf 3162451)) (node (node (lf 101165808427156) (lf 6198817656675055681552) (lf 101165808427156) (lf 101165808427156)) (node (lf 466993) (lf 1071934784022134798) (lf 466993) (lf 466993)) (node (lf 13577380161132323209296) (lf 127550328717362) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539327)) (node (node (lf 31338833174565) (lf 135248588226582) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027432139) (lf 135247849357334) (lf 14027432139) (lf 14027432139)) (lf 140204713140443) (lf 927848736091652124)) (node (node (lf 32439284441139) (lf 1125974681820889096) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 1125984577425588250) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3522841) (lf 1116987276527599660))) (node (node (node (lf 82209907356971112272592904) (lf 981896879892283468) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1548349) (lf 78067741671438) (lf 1548349) (lf 1548349)) (node (lf 778273) (lf 135247849635878) (lf 778273) (lf 778273)) (lf 3440993)) (node (node (lf 119859250970779) (lf 9372080982320913285148) (lf 119859250970779) (lf 119859250970779)) (node (lf 178126521434181) (lf 81366410772500) (lf 178126521434181) (lf 178126521434181)) (node (lf 66528305913909) (lf 9224281871739832057924) (lf 66528305913909) (lf 66528305913909)) (lf 927831143100301328)) (node (node (lf 58827026571307) (lf 630578717172793352) (lf 58827026571307) (lf 58827026571307)) (node (lf 100949364644900102929432590) (lf 115454224187414) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980598973) (lf 878304192522305566)) (node (node (lf 93091568025198314593222676) (lf 882780298319118344) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65427317907527) (lf 107756703236132) (lf 65427317907527) (lf 65427317907527)) (lf 3260709) (lf 1080959579020197934)))) (node (node (node (node (lf 1122313) (lf 900819991971561526) (lf 1122313) (lf 1122313)) (node (lf 12752191671) (lf 9003056017858387312648) (lf 12752191671) (lf 12752191671)) (node (lf 5973286937) (lf 107756837699620) (lf 5973286937) (lf 5973286937)) (lf 3359031)) (node (node (lf 1243022086335823893) (lf 1080980469741125716) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16980091037) (lf 78067876003854) (lf 16980091037) (lf 16980091037)) (node (lf 7449960491) (lf 130849266090026) (lf 7449960491) (lf 7449960491)) (lf 3277173)) (node (node (lf 86441664369572614550798358) (lf 9372080996614564446262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259970569) (lf 1107966880112754708) (lf 57729259970569) (lf 57729259970569)) (node (lf 1684415537855774774) (lf 9003083092232709718120) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 810737553325326360)) (node (node (lf 91277957943850287122137102) (lf 8559955857719852957704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 135247849635862) (lf 7583965201) (lf 7583965201)) (lf 1056881) (lf 900812295390167080))) (node (node (node (lf 42333143965709) (lf 954865386523361338) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639145) (lf 7231790286609372577804) (lf 12416639145) (lf 12416639145)) (node (lf 120410617757850) (lf 1108013059601661988) (lf 120410617757850) (lf 120410617757850)) (lf 3457353)) (node (node (lf 5838725143) (lf 1144034163059310682) (lf 5838725143) (lf 5838725143)) (node (lf 12819292335) (lf 1125977980355788814) (lf 12819292335) (lf 12819292335)) (node (lf 61030076637231) (lf 1126015363751493674) (lf 61030076637231) (lf 61030076637231)) (lf 3391869)) (node (node (lf 29140078370853) (lf 78073983025166) (lf 29140078370853) (lf 29140078370853)) (node (lf 1486246157188972619) (lf 84667093172246) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 136905641238713) (lf 1144003925751349272)) (node (node (lf 7583703081) (lf 693629111956094984) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 84665751093274) (lf 185823505580115) (lf 185823505580115)) (lf 3440913) (lf 783720904101576748))) (node (node (node (lf 43433863667727) (lf 963880284506996808) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949035) (lf 1071933684510441484) (lf 67623924949035) (lf 67623924949035)) (node (lf 8523604059) (lf 107756837699622) (lf 8523604059) (lf 8523604059)) (lf 3293523)) (node (node (lf 50029859676187) (lf 7600770210677578252312) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 1071934784022298638) (lf 1564857) (lf 1564857)) (node (lf 13577380161131920359472) (lf 1044946171204288562) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 756694357259911184)) (node (node (lf 57727112241161) (lf 8657616934) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432133) (lf 4697931798) (lf 14027432133) (lf 14027432133)) (lf 139654890217690) (lf 1080953531236483100)) (node (node (lf 168229171806259) (lf 909801896485896200) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704470204565) (lf 1107970178647736346) (lf 134704470204565) (lf 134704470204565)) (lf 3326235) (lf 837765199141748782))) (node (node (node (lf 79724190736521) (lf 1135019267223158860) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 78070023372814) (lf 8389107771) (lf 8389107771)) (node (lf 1589410) (lf 1098989367538040870) (lf 1589410) (lf 1589410)) (lf 3539297)) (node (node (lf 85837127537679366701088780) (lf 9297978755151535980574) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 112163609419970) (lf 1071938082556788756) (lf 112163609419970) (lf 112163609419970)) (node (lf 1675407238955171892) (lf 1044946171204288582) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 963877532305375248)) (node (node (lf 1417261) (lf 5682236760618164142088) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 137447141097494) (lf 131405532717199) (lf 131405532717199)) (lf 115457138711704186634747998) (lf 927831144039825438)) (node (node (lf 134153036562613) (lf 1044909887320375304) (lf 134153036562613) (lf 134153036562613)) (node (lf 103366625961301253300994070) (lf 130849265991716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3424553) (lf 1135014320159031342)))) (node (node (node (node (lf 40134926016521) (lf 954863187500105782) (lf 40134926016521) (lf 40134926016521)) (node (lf 1515577) (lf 639588115316588556) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 1098986069003108388) (lf 51133398212635) (lf 51133398212635)) (lf 3350935)) (node (node (lf 117108525703317) (lf 981902377450422358) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228341791) (lf 909805195020763150) (lf 4228341791) (lf 4228341791)) (node (lf 16980517069) (lf 909834881834975274) (lf 16980517069) (lf 16980517069)) (lf 3375481)) (node (node (lf 855771900802187406) (lf 630578723279699976) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128107132035269) (lf 909808493555695636) (lf 128107132035269) (lf 128107132035269)) (lf 140204310192311) (lf 900809545872900120)) (node (node (lf 130854635831471) (lf 74769206788104) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027448465) (lf 1107996566926999574) (lf 14027448465) (lf 14027448465)) (lf 2105585) (lf 954855490918711336))) (node (node (node (lf 95118293082253) (lf 1080966176089964602) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622745) (lf 76968364261388) (lf 12416622745) (lf 12416622745)) (node (lf 6241869909) (lf 111055640805414) (lf 6241869909) (lf 6241869909)) (lf 3293515)) (node (node (lf 13745439023113) (lf 1144046257687216240) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 909805195020812302) (lf 17114325167) (lf 17114325167)) (node (lf 140203907735727) (lf 1108016358136594474) (lf 140203907735727) (lf 140203907735727)) (lf 3506557)) (node (node (lf 160532187676709) (lf 10804838422) (lf 160532187676709) (lf 160532187676709)) (node (lf 119860593516738) (lf 1125984577425457174) (lf 119860593516738) (lf 119860593516738)) (lf 1153058410180968632) (lf 783715955829489692)) (node (node (lf 11879702673) (lf 74770146426888) (lf 11879702673) (lf 11879702673)) (node (lf 119860996235458) (lf 1071941381091803162) (lf 119860996235458) (lf 119860996235458)) (lf 3178773) (lf 900814494413422636))) (node (node (node (lf 113811198828687) (lf 1117002669690388552) (lf 113811198828687) (lf 113811198828687)) (node (lf 94905178124558541550665754) (lf 9224254819355742208012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376054815) (lf 1071964470836232230) (lf 6376054815) (lf 6376054815)) (lf 3359063)) (node (node (lf 1270064576834289691) (lf 6715326497336932417564) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1515697) (lf 8781559984283183562766) (lf 1515697) (lf 1515697)) (node (lf 132507191877809) (lf 1071984262045827122) (lf 132507191877809) (lf 132507191877809)) (lf 878297594512916496)) (node (node (lf 89464347826477860678582280) (lf 130849266090017) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 936861435992506508) (lf 130849265991702) (lf 936861435992506508) (lf 936861435992506508)) (lf 2072701) (lf 1135014318951071772)) (node (node (lf 33538661834773) (lf 1098953083654029320) (lf 33538661834773) (lf 33538661834773)) (node (lf 134154714382484) (lf 909811792090808346) (lf 134154714382484) (lf 134154714382484)) (lf 3490077) (lf 927837191689322542))) (node (node (node (lf 97316510998665) (lf 963883580894396494) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094009373) (lf 1071934784021905422) (lf 4094009373) (lf 4094009373)) (node (lf 62129453998121) (lf 1098993765584617510) (lf 62129453998121) (lf 62129453998121)) (lf 3309923)) (node (node (lf 86322065875085) (lf 9298113863140357341214) (lf 86322065875085) (lf 86322065875085)) (node (lf 5302198343) (lf 882786895388770324) (lf 5302198343) (lf 5302198343)) (node (lf 139104664330421) (lf 1108000964973576262) (lf 139104664330421) (lf 139104664330421)) (lf 1080971122617221136)) (node (node (lf 11879686285) (lf 639585917232857096) (lf 11879686285) (lf 11879686285)) (node (lf 130855844044942) (lf 115454224252950) (lf 130855844044942) (lf 130855844044942)) (lf 115457138711701987074490430) (lf 981874339568369694)) (node (node (lf 31339772796967) (lf 882780298453483528) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761490) (lf 111055640805412) (lf 1761490) (lf 1761490)) (lf 3309867) (lf 900818892459933748))))))
set_option maxRecDepth 524288 in
private def p27215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9432e46358d4a18d230cc6a50c31199635c86648c871ae4321461b8d72186a331c6c50cc519de34186968ba71a0c2e945af8d3a16ba338c6ad0d2911d633f847488e319dc238466f8ce211c2336c66f08e119ae33684708c5319ac23842d38c520b4a313c62705a504560938114822f049c08b4119824e0462089c127022501ce09680728237049c08d44bb872612ea2cdc59b1bf104d609a8dfc8b3f04b46e5459d8b2e36b219dc23d1b4104c61d08d88811704d40454085826a0212044c13501110426098810885ef0b8c17b4087826a021a083c131020d042e098810a825f0b9419d4125825e0492091c12f0245139e2cf84e6877b0b9c1de4599893a0cd21e0c5971a350bd617182f4877f0b9c1df413385ce0f02066c1330199033e09980ce867b0b9419e453f8b3a14fa2c7c5990b1d14f62ce853c8a77167429d45398b3a14e2090c12f024116362cc858c8b1716642c545898b3216222b8c59b0ae1236e09a88da86470b8c1914d25826637ca4acc2931b0518960af82d30c4a17de35285f68d47075c2fe81728c570b4c23886a30c55188631082d28c5b0b4c316862a8c1b075c0ba85fd8bfa18324a4c0770095250e0b8814302751ac603b80608347064c0c88c3c8343068416c81a28c071b1430145ed8bda04ea33dc94912b225244a1413983ca04e22f6c4750cf617b22a6c54d1a4a1ac2704c4250cf9381e0be81729287004c4a1467d8cfa0ee2702c49b1a51380e10480f28d031a0423a4e01893a347a2d1c49d0b45378e063831b0b9f378c2e74685803a06c401a8dd68977165c0db847f09ad0cce24a84bb066618fc34248db8756073404445e18732236a164c1190bc21b142d985d900e20b2407d4dff874211ca26ac59709a937f61d480869bf706b42694df989fe15c2086c131021937de14185669beb1abc2e24df38472033a6f8c39b08e537be2418485005d37b6175838d069537ae093838500ae371e2388dc702350c6620782eb063137a620680af018503f60968037089e03f26f3c12904fe00d407e4de585ce0f541df4db39b660bba2dec5bd1bc718b431c45db8122112c2ed4de18d2216ee33a85ba9b9706e41cb80708b5704a414184510b56372a2fdc1290bf5377e09582330832030c6e7852e8bd71afc2efc6750bbd16b62d685ea9bbb11f41188d619ac2135a2edc12b0bb5376e16980c50c4a172635285c89bb318941694d9d9b3a0b4a6ebc12b018e01d46eac5c90d4a16da30bc6c50c2d374e6b980fa9ba308cc29580c71b9f1aa42e6c6750b9937360d684d69b970a0c07e4dc988e201c42d486709b8f1abc33545b980ee0dea2d4c5a90b71371634386af8d8a178217dc2e305f5176e06385db01f91826304869b8d5e1a6a30ac3b51a92074a0f6c61503d9370e24581669b830c041774da79b4e0bba6dfc0a30a010c8e19182f69b7b0bc46ddcda7027936e62d685bc9b6f080c6b14db58c5e0bc233cc67908e9347e23a8d1f066536ce6d3813a9b63028c0fa45db8bb61ae42e3468d8b521a3231bc6a70d1e18da6d7c6350d4a1a2a2fcc5ad0bf136b60dc839709ad1ade35c86b69b570bc46d4c6330be604fa6d3c5f10c6319a431846158c2a1a9435d4da58b5a173a317c4750c5e19ee35686788bf7114414180f90b57177c2d586bf0ad1168e0b885fb0b4619ec24e84749b4716642394da1838605926cfc2d30a5a36762d386249b3735cc07e4d998b2210fc2a38d9588e236542bd4d9788e2359c6cac6c30cd5364e17383fe9b230adc10b4d8f877a10da6c6c2df1b170b5c0ce48d580aa014c46a4d8985e60d7a46dc33906f5235e46b805111b5188e31182d29a4311d469081709b0f0e6c1bd42f985c60be26becd7d05a536161048b168d4716b433b45a78b4e1a8a6b9c4710bb61ae433640f59ae603d20f5c29b03d5360e09880450215196e35c865a8ce716ac3398470986730ac1f58c328c8f19d43234d81844214446bfc2d31ace35f631086c38d8a1b0a0f5c2710442073c1698d7d03d5184e35c86129afb184c35c86228ba31a742e84d7b83860a340c14d79851a07da6bbc28d03860b82065c1330195047e097811e9aeb0e84179832c9ae7177c16985ab0c5135c612180d09adf174c2fec6830bf934d669a817281a304cc0684d6d825e0acc08f4d6b8c76194a19fc2e5067d35a62c085268aff1644230857e9acf16442bf4d658d72176a6b1c59709aa3586169868d0d1e189a6afc69d0d61197e362865e8c931a1c300c6c50c9116962d286009abb127419b8d3502e917d62d285f48c771a7431d4d5b878e35322f9c5a50be5356624b8d288b430edc32785a10c5e129c6abc34105e135561e383b71aa70bc46a8cd2d0c9d16fe35685be9a9f07546a483b68caf19a432b467d8cfa11d26a6c475076e19f633e86558d0619526a5c3b903ae352632b86690c1d34ee10580f388ea34ec0eb409b81e6026a6a3c67d08e9351609f86071a871ab42f64d419a7a34fe69d84749a7b07940ea4d1f9a3e18ea69dc67d1a731a0c3064d2f9a5e0cda69bc63f066d34d62ff863f8cd218fa699cd2f066934c624b8d1c9a5f349431d4d2d8d5a18ba695c07700c934a623a8d2102e9349e34e85fa9a4b168c691c67b08e9347668e84751a4317ec68fc69d0cf525260088015129134760c681749a370e4c0db847f09a9) (q (ReplayFast.packedGroup 6 0x3ea6c0c1b9072e36021aac355067917762ee80749e0f08bc7834f0b8a62122a784c4211a65367e11984191b3d3a6e2328e9a8d431a842974f07803606d4782cee5018d185e01980748427188430b82129e0719b433083f89e0318b434984d29d03165411984191d0214b277fc5a90c4d386605682251c2e046a60fc18d1c31256e4ad8b070792307a4adc3c707962bfa493c17d0275248e4ad892702a6248a4adc15102b6256a77ec0e302153bee204845b08e13be612084fd0a7d022e0e2808a9def0a340fa4ef5852a06ec0c14ef3867a0e6419f4ef18ad6156a777c60b0ca607541db81d9078602aa776c49708e918761cc826c84c30a7c130861d02313bae2c084c49dd30fb46a54d459a8a0752773c5310a0534d62cc849d1a69176607c81170d5e1762772c5c91bb13b8e23282ad02313b8614185649dbf03ec2ee80708b630d0c2d84edd806200ac1d4826c9db706e41cb84d49db30b9425e839d06f13b5e15e84bf0b1d37561198419018a37540394d8785ca361a76ac391088e19b2769c2330a55000e00680029da310941db4d51876a35441774ecf85763b3628f858e8b370a442cd4ecb999e139c1d5802e99b315ac2ac46338b8618ca565cacb19a333441b4836b1995334666c836519a13b26160811e959b13b45c14acb959e2b2c1b18acc9d8f15542c54e5f857e397a762c2bb0b153b0e11c82168baf175c3204ec186ba0cb2667c3a709cd331e667830d198d3afe1cc837c9d7b14fc2914ebb885a04ca75cc2b302493ade0e1828704d53ad61ce84c10382139a733c49b1ccd3ace2c085209d6310b419e4eaf8566039c0914ead85260422718c51d1c6110061dd84009d57023c20680c28c470a6c11086229d5308b4276852a81ef00dc07b4ea78576147c2c54ea586a604ba751c10501493a8626c8e3f1d3f0afc2624e3f89b213226ffc04d009207140444df98156029c11f80d08cf719ec71f4df38cf637e26f8c67b1be5199e33d8dfe88e719ec6f842e18cf6199a136c67b08e509ae33d82e083f709ac16a826c83f307ec16d81f89c0b095c702469989ee0edc32b86989b7736ec1774e9d879635326cac465055a365274dc2ad0af93a66361857c9d2f10c40754e95877610da749c55701ce1562748c07700593a3e07d859f0bbb16a42ee46a78466106429684d50d1a1a9a746c25b02e93a2e26a8de100e53a26213825b1ab93a1e29184008be318fc2f845bd8b7a0c6a742cd4302793a0e21183b69d03169c3364e7f81fe01326d9c47d1b6524760ec891b81fe02aa48cc91b123212c448e4e7d8d3e1b0c2bd4dd3825209fc01d8dd29cf716a42f34e79877610d273bc49d1a5136a66d482ec9ceb052c0bb813a9ce70eec1ec4e718686347a737c7ab0f6a12cc3c64e6d8ff212c43f74e6b8d6e19aa734c59d1bc2167a317c62f05dd34de69b85fe9ccf095c0794e6588420ee233ec4210cf934fe69f81d29a4306346904e638d1a1b2a730c355025d17b60be85ec8d47095c3514e5f8986163a72ec10702160a3c0544e5b88620efa72cc2390431395e00380111351386612a8e189cab09dc2b28e538d6e188a728c01519a1393e15982669c9b10c40994e4b802a330a724c00f18ad391e14282669c8b08340eb4e4385ce0002720c4310ab938fe14681bb05c138f61b7864909a92c561e38b149c7700446334d7d9afa15f271cc0071309000e00189d49c6f0f0c20d83b69c6b319c719c01316b538c611d853a9c5f05cc2fe81d4843b208410dc21d05ae086a716c41b1c570d042cc4e2987a60be2713c20b13493896247848b048a14ea4b9c15312e5388e0e1804a9ad735ac1db45178ae6145a710cd6b066d387e138862a8b630bb401e85b10c6538760df819e9c3700445a34e198416183270bc5e905a538561058b449c27169c364461d8bd21872708c0071385080610782010c55383e326866e9c1b2fc40098b409c170f0c6d64dd18c36188a289c5150a2616441538dd10af937f603b802e9bf70d041e182fa9bf337cc6fc4dad9b5a11d26f9c2631be537e62ae855b0b0a15b41704df7874a02226f9c26505c11a8635086b70ac937b633886069bd70ae40924de983b207526f1cd4503a5377e17180009bbb0aa46f54dd18ce61b326e6c01316a5372e0098b549b5b195c1da4d9b9aa60ed26ccc0ff01d9362621183369b07108c1dc4d8189a635de346866e9a370f5c17d42c982520b2246bc2a71b01235620b8de28d8b06dc6ee46b98252366a07ac12901e91ab61508d988d0b0e5434246a58b2a374234ec2371b21176e20985da8d2f235446b46958b2e37ea347c5951bbd0c661c683188d0704ac6f4467f888e37b233ac5931bed19a62cb8dcc8ccf08f46bb452f8b2a14ba296c5950a5903ee09480fa81f304a407c40f7825203da2bdc5910af515f62c8857c8aef16442bb45798b2215e2036c12d00d901be096806e8a57165429545638b26158a03ac12d00e901c6096807089a3165c26844cf8b2e133a26bc59709ad031e09580c6818704ac06140c182560302062c12b018915962c985648ad3164c2b445618b2615822b3c5930acd134e2cb84d28c3f19d433345e98cea17a2308c61f0c21175e30f85d68b87187c2e145b18c3e16c22eac6690ba9170633485c08c9b1a3c32646458d1e1912302c68f0c09198635286608cbb) (ReplayFast.packedGroup 6 0x194c32c81d91abe184477381d70abe07f47a785489fab04443c04f858a62096463282091e86075c1f0860f0a4a148432b85871da2085c1e182351fb5380e12c8cf9078e3b4432c861103ae08246324d0b84b2109406983af05ca11dc0fd843910751ace3598d0b0d6609642128e0307860f1c68390110a95380e12c8ed10cb218440eb820918d51ace8058e031f09152e7ed901503b2157c0ea86b30a95382617280009c0709642498e03078638241f090210a623f6c2928521046a3f52704c4931c113e167c2900a9feb09647fa50238ad612b27b7c4d909153c467fd8fb09bd30f0c6f44ee982ee12b228bcc6f18da0fb41068f730ad60ed412586510ab21a6c28b460980162aaa28ac5070a02076429481d30c121452722cc3d18de09547228ee90016184420d842315563dbc6328f1118d540861e38c6ca03f3e9c5bd501d879234b280dc3c91e9129265248e61181940660098b50a02f004c00a8b509edb2d5c7b68c3ca02b14c4280501380222dea7dfc01118dd3ba61068ee8972b3ee45ca4dc19f7e2dea6d6c423196534b633c8dad1a5a3702808c49b092632aa807cb6b09362e62806c01316f9402e0088c7099f7109467d5009802a2e5a803c01318dd40162b584a6a00707240445001851612a27ffc2c10b1d355e6ab84ac9ffb00c401681c902cd185610683ed0c293fee24e8b509ff315ac2834c1f892e307a7fbc00d151117de2fb815e8d4b10643524f6d9eda38227fac1d7016a037a7f9c2571ab93fc60068a9498f7108c63d4b9d892e12745ce4fef80222dba7f6c20d1fa53fae104820d19013fa60068a829fcf003454049cf84ae273a7f2c005001625ea7f1c00b16bd37a66f485069ee70fb47b98e449fc3002c54a4fdf9ace046c7eec5ad0d9d3f6e29885049fb3003453c4fd784ae2f0a7eac2bb042d2c4e15a858e95ef2bdc0088b12973700445cd4fd3967a08245e04fd184aa09646044fcf96ae003453b4c2983ce30a27e6c5951bb53f2e15f84c30b193f26537800d168118de296863706352c861ad826c813707a41e683430135175e1e68b2085df0f1c0f282ef0c0e193c7e440b18c2202c22ccc5990bae037a7e4c3b50176074a7b6cf6d0d013f1e219833c9f8b195c77640b1813202c40e94fc380ee01227e0c58d0a453efe0088c469f7b00446324fbb80222aca7dcc01118d93ede0c881749f6b00445f84f9b802230f27c8c259195d3d8e7cd86808c0712747b145fd84aa3e442fe8d3c832f180c0cb4fb38cb6373c06242ff85fe0bb27d8c42308ea34bc32b83031b053ebe2d3865a9d0719741e74633878e3a0a04dc63301353eb60098b589f5716042ae4fa980263e9e00a8b529f4b0acc0914135805604d40184fa187923e8230fc61f0d7d35160be8d449b4b36943604fa383c628ea349c15f0bf21a4a592c1e503c62c92331c66308553e861e38b249f3f004c5b04f9b8be63e6a7cec433067d3e6e0f1813c9f33004c5b34f9783c6265a6a4cd4907713e5603b802a9f2701dc0234f9184aa05ca2edc2750bb53e3e18589c69f1b004c4d04f8b981e055c5f64d4b816a352a359c6110d653e26798802e8c6718cc1784f87819e00aa7c2c425092635327c1c17712913e062af85569eff0af40914f7d81fe029a7bdc1c7039a012a6fbc0471bee01327bcc1f7051e029a7bbc49b0cf13dd614281f69ad7108c6b54f739a920ed27b8c35b0102012a7b7c4970d013db612a86110176075a7b5c0e51ec93da6157826a9ecf0b5c0924f65851204227b1c2551a813d867b08adf092e2afa7b0c495093a2b127afcef304d93d7622686729eb72a3c5498363151929d653a8a7304aa29b27acc0490526012a7abc2bd02493d5656781e515d13d4e0df80889ea30afc2c64181830205fc1354f4f8ae6148a177cd431a5a19c409e82ef090213d26f6cded09ed3ac6559801515ad354e24e83368767354c1d9461d86e20d44097442d885a3ac430e833e9e9b2a5c0088a6e9e97004459f4d6b9ad60cd22f7c6770bdd3d2621084991a993d1e0f28ac69e8b183c20d86311aae0cf27a1c259084a352a7a0c01314e13cfe12c84251a9d3cf60088a769e5f03440524e198256386246bc59111ad0f4620983d09aef165c6bb4ddb8256376a6b0c12d1ac136060968d809b3f04ac6cf4f07825a3c1a6cac1271b29374e2278dd291ab04ac46a46c58b2a1b12356c4570d593c8e14d8f229d0304ac7404efb870e3bea76ac12d1da9188e13886228d0b105c34246a582561a92794c3991e5d3c3e0dc8f2895bb06b456e40f7889e03da755c22b1d5517ee2c985fa8cb7106432d4ee1872e3c3a0b5c4511dc105a60b582df02d1000e00780029da71064769467588a219d279dc2b902453ce6160858a9e6f0b040924f35848e14fa799c247019d3b1e15a8ec69e63090c0674f2f87360bda796c2d905be085a795c44706913ca61cb80711bc23c3a793c41508f614b2792c1bb033913560d684d49e4709c4110862695bb12d426a4ad595aa2b941b18adc9e430adc0ce4f1f85be0b740fa465b846614b21e8c091018e0f4432d85c69bb710641198dda9e3b12f42c64d6183720e5c6b04f1b888615826bbc3971aee167278cc0d70edf1dbc3b684769e2f095410588149a43125c6904f15842e149a789c4d9098d3c461bb833e9e1f06e42694f0d8bd6))) (q (q (ReplayFast.packedGroup 6 0x41861d083a309152bfe57d8aff131e2c1418b81570f2d417e1948fa120c227044e1830b20bd41867d0815717de0c5c82fc85f08fa216a7d0c7ab0f5e11ec3cb4c31805a1cc438f870d0902271c00f86d098330a2c1344c15908e12e43eb4b03802a302a4adc95b183230c41e68b02976730547e88bb2994317ac07c4b1d884e096c41d45d78bae32841e58b1c994b3e84652505d838633861438182965f090c026804903862ca6011816483d32ca40f181e919c12ca659781e51651416e1c784d6a0b3115482bc38506620db282ac1bb033d414e14380eca0a33c843f5504f83ca1ff2826c2c1024536b66d68cb697972f242108bcaa09717ac0b5431985fa0c62824c00d02351a860a986a0a08f0b4c2efc5df01f14116028873e8ccb00543324bd397a62f2a821c035006e1f02820cb21030540fe01780d09d07114c1d884071d0619b281ec4a7038e060a81dc2690e3910ae22a83850855391e1598e46960f05a43c5870f0f9e1f1c3dc8505015213bc0498999160e056c597503993b6286410589f6a06f08c423e852ca06b06e403950339d4e132a818c0eb051209a24fdc297021126664cc89bf1396079c4c74999933227ec0f48994933307940f18998a05f285c4e381e513ed40b61cc831f05ed40ae17b9029873209b2813c43b02652fa62108d2e97a72fa412b8bd2a04b206c40e800090970e6c1d38eea9093212442584769abf1874136490d921a357a768c90d1da136564868d949ebf24347af4c7f921a31fa590c90d164110b6486842c830324340c04edd921a3b7275bc90d1d6d19ee486867a9be724346f94df1921a37c2333c90d0ccd11ce48684729b4724346d142e1921a0b82136c90d04d909ae486826aa04316441538dd88117010c0454df58832375a4a3c177204524fe1b081851ab9044e6fa8112921b251c49f40998042026247cc8f9121a02bc47948f9816602b447c4955893a05c249fc955002624fa4a3c0150022251a69bcd3702e140660b2848e9b7b029c0ec83c31b7940460758266a0170bec1934ff5955a2acc1b18aaa9fb70b5c16a81f49f7f0a442b84d7f88c216440dc84b11afd398e292858a9a0308fc04e80ce99f7154479c4cf585ee0f6a5efc09f019d16f620a801f090216f403946658cca2f7c67d8cf48ccb1994680842717c11996211842117c910ae19884410cd61994215431b85fa0c6a38ac2fd06dd1c46731857c8bf31c7438887150001057e0af85f90d551c56387816d0e251c46388816d0e291c7638d871d00013ef60e181829f730abc10b4fb5838a060a30fc61f0ac93e6e1478f3e8ee71dc43b980009f0b0a4c0c14f73837e06727b6c28904cd3da6020810a99e30e94255496785d62efa4b1c2b9042d021e1d580869297258c4a583eb12cd33be16a821699db08e40684c838552046263fc2351ed131ee21b8ef097bb0f541de8fdb08052f6e08580a497b30c7c2474adb8142033a548ca9115b6109c5714bbf977e2f64211842519dd2f66678842719d92efe5ee8bdb08422f625decc8d177e109c63a4bbb9776320c5de842718e52eee63d842508422eea63dcc7b1785318619c843a962b2efc0888b5e961f2c3c62d8c6107962c2a587cc7f162a2c3a63fc3cd079231fa7a7c12300c13d0e1388f429e8b0eac2734f438452188279fc09d0211021e0e680869da30adc0e0826a9d1b136425584a7052a15c273ac399073a129a722c4f9094d38666bd848e9c07140414881f49abf357c17c4de98ad6140a6eec3a7094d36c6248848b039605926cacef31b45360e28185010a4a0a3c11a8db09b0309a415980ea9aef14641fe4d6181fe03aa6afc66705f5310e12c8c429aaf08dc0b24d4b847a09042484ca38786355a64bc7ff10060bf440445ef8bde13ca63ed01918792e56651819318752b760c5819118f9175e1e385d692af062c0c98c9692a70a9470c48d788c63772359c45d11ad0f4622583d08d4704b46bb46538b2e3602304c5971ac117462c88d948b57126c351454b8b2616aa2a4c49b1d19145e1c48adc8a2b03fc07444f5847e07da1aace7512910bbe12b8c708177004c05d424f850e099a0ebc56b0aad02ee1278fbd09ea108c17780df0ba2182c32981d70176360a177c0b71a95093e0088e451f6a0d54008824f18d230f41778c6d04aa15ac28b8c6b0a2a182228bceed092e195c34080f3017618446f483b48a2b25541bb812f1dd60e8c1364355a016004461e849b1ed9093e009824f0a920d541f6820d1e86004410683ed09d231c428b856b078614522a4cfb9078e093c7df8f7309eb09547cd43559f7e093e008824f17e1094e11a8216849f093c2a48e031729093e1aa84791f6a108c7dc83c70c6607943278d4f002200146a1867104a6093c4a98957027a04fc27a8231035e18922a4c355084615247dc86330ca6196400885d10c223fd46384549884615241e1801118e2096424c854a8a93152480543558d663ef47da83551abe380e1e1856b2029357e1aa8b95875e14c42b58ee703b22e540fe8d0b87fe14925cac1d31bc6183c0bb86311aad0d561aa8581172a0f1c5ca8fb503ca342c125855d0ab2106c2af86989a1707946a78f451a790d567dc83c7002231ac5f88c3d03ca095424b8d4f0bfa106c0be835514a11ace80586b31a163e1470145498a6209642128ed11e7e) (ReplayFast.packedGroup 6 0x6c37186e10dde04c401989f50dda012c1c28e1f09f21c0c2538ec184fa11341d38569065a1af417486450695387e370812b0a0e1bcc2b584a10826111c13486fd0dca165c0db8ddd8536387a4fac3a11d8104c637081830db604dc7c581cf0dca099c1348f9d13ea1bb40988ff893eb0d0481149f3920e0f4484a85370482091c17980a907ae0ca230bc8251016073c41d43d382a62712179d0950a6614dc12282410476087c16d82f309f20f4c3c987910f3e42dc049899487a7187c1e990b72156207c049899702a6263a1e9c61f0ff61b8440190c5100e0e2c0da89e11322104c1068091018a1d0c2e5810d0b52185a179c50705e60f4c4ecc32707423772179c3c307b60bcc09789d90f261e443cd8799216e27944fa89f3093a41e285bd0ab0416266c4e650ab9376078c4c849d98c3e431c4f089d5137626444ec83fd03c60fa4404490787a242542998537048a090411d890705f20f5c71490ab102e1e5c85290b72072431c0a989bea15742ac010801d0dad42ae85b90c7216627f44f889f521560fa41fe87a2a18f4314863899b03c61e4c0a98996a18f00544e150c58ff61e4481c820b02a6273285bc9d113aa26ec4c881e307fa325a483c3d1212a14cc29b8245048208ec4838429216e42fc3c986d7003a3e3c81c89ef03c6266c4c849ef93de0c2c4f8499b83c6082c4cd50b78ff61e4485290c11f1e430c85b89daa187054c4e9830b13a942fe85290c11f1e078c4cb90b982a626427c7c9c31f1e2702214d0950a6e0914120823b102e1e5c3ff90a5085220c40e7861fa15626fa214c24105b60b5c13382690ad6150406987ff09d2141c43083db04fa0ebc21888590886187c214490787a242542998537048a090411d8247043e0b6c16f82d704da23e605483d5014a0234274838307fa241c0c18e6101fe099c091843718f6428447c9097214a429e3cd879705fa1e8a852c01b00421ba284bc9b51356268c58e899c920f241c85287ff192e425a852d0a5102e1efc42a86e9026e02cc00d899ea14b105c01080c70b8e184c84b90a7026e09e40f750978042270c4ea815311a90f46120824707a242fc05449078f221e5c85490a5213d0f4684a8537048a091c1e890971c52241c38690b9217f13e485f826ca18342cc66390aaa17f0eac85ec3a5094d42e684b871f0e4e09b41d583a50e5e1c8423f82eb18ba280c0a88c1a920f0f4429982db05be241c0c18043217213e420183bca177104c20b88508bb71e443ff8743100e00842ed50b9894e42be1d5826c920f0f4429b9095212e38a42998245048208ec16d82d7215e241c13384031c99241e16b82db0476090412285370a6642541e890971c5242bc48384311cb613e42ad50af84d242bc3fd87910ffa1ffc01089cf215642d40a990b78416286285acc7d04ae278a857d0af0f261e5c3ca81cf198e27bc4f8830b13ed331e6638313062e330a859c9bf18160c4c60750afa15e1ef440a8831026e00844df90b1939a082c4dd50afa15e262c01081cf0f7e04dc7c550af939e04dc3dd81cf215727440a989f6939f26f44e789be920f14dc84a9097048a090411d82db0212241c3a487430e761d143a3873d0042073c09b89be920f04ac29b909507a2425c12282410476087c48390ab011e02443fd879110061ff43ff87b9100e06bc14d8417070e13e4408859308a218aa855ce2915fe42ac3c887fd0ffe00844c6899304aa2652855d0ab2132363402c90b1026e1e4c3ca90af0ec542c63dd87bd0eca42be0e780ad215b035459a50aba15604dc3dd87bd0f7e05040e7802113a142ae3c9878b0f2a073c0b68b1aa1331e3409b87b687a30f4467ac3a504d92c2e104820b15f1262e3c98021102d0f4684a85330a6e13a412282410476091c10f82db21320bdc67a83fd07a21c6438b871f0e421c9c394872305d60bf45858b890412330a1e8c2f707a242ac4c587fea157427c8548021002227521e8c2f7192e262c1e8909d021a00fc00990a4a1531e4c05987a2a14f1f0c17e87c89317205c3cb885510a202cc846809313162bfa852d0a705fa1e6c85287c2a14f1e8c3e490a5804204dc4cf48f9880a428484f88f8a143428441080ad0ef5428e17b87190e3e1c8439387290e461c2c17582fd01722e22850c0af01661daa84fcb8917260c5c4d448f9880a23e43cb8855211a2d1c0a889a8931705444c543d1a13e0bf43cd886707a221ea84fc7a3111e21b41e8c02105d60f4284ec7490ea60bf43a6509b8126023c3a85099a12a14dc84bc3a90655425612282471db9424e0189091875209b2847c03303060434387803b0e0d42365ab8b6307d22d6a845c70d02821c4a585cbef1616078c62245db8e2e176c3fe490784ea09fc13d8906a10f09442329086a113072c121826d09ba059a843c25504ae3f7608b8fdd0af542162cb81b70c41420e22f846511554206277822d0a5541fe04e81f4a0fb0044804503183f60ac4818507b84121f5283cc3311a9941de78f8fdb033d41d672d8122a0e706f40ce50718a9e129a837c26d0cce136c253854f098941b663e801116e940268048b62a0d7005c00e801b0ffe1e442448168a0d30e4422680710ace1adc2da5067831606347874da79b4e04fa832c3990095418e04a80930e0d0d461a8812f073e0122701c1f9047e380a78ccf191075)) (q (ReplayFast.packedGroup 6 0x9041228791012608ec123832b0a3209b43da902f0f360eac1d283a90f56131417b879709623e3c4f7856983ca286a299c2450f3614d410982410f22024c11d824705be0b5c0158999205e02a419585190ad209b41d183a7025e1e6417b879707b23e3c4f783bb03ca1e9c1988a1088d71b5c015879b0e1a1e4c3b18063015a014c4ba432b8e1a42a44cf89a503ca26c2109c245048e1c3409582410f2208ec3c98093043e0b6c16f82d704da0cac3cd846b0a1214d429983a907420e9c36b87990f5606e42cb85690a321e8c854840d08561e540e7829b04e2084a215c26704d21554069854108561e9a2b4c7ab0dae1e6c3da84c50962067c3c6806500aa3d5455145338e1a0cac3cd812b0f261e5c20b801d0dae0eac1d287ab0f320bdc2cb8cc7039e1e54133826901a6150421587a70aaa10c4236c3ff0a4d11ae12282470e1a09b419582410f2208ec0498539068b100c23c879b07061c34095879305ae1e8c854845b081a04c428887b50b1e12bc26e84c90f5638946c6859707520e8402786d70f3206e476d86870d2218042dd867306da0d14038446984160c4e5bd83e916fd05661868313171504c65c28b4f03ca2eba049c245048e04c40ac870d012609b4195c39f07360bce36b81ef803a1e5a049c245048e0564386813104da0e0c1cf80930736105c3cb409382b2091436b82410f22091c3868131043e0b6c16f839d07321eac0dc84ab0306129c01984f91bae024c3cf415982b204c484a85330a6e13a4120823b048e087c16b82f304da0cac20181ee86cf429430f86e3102e209c0da841708fe271c09b81e30f76375c019818283df0e7c1cd90a50c3e0e6417b839d06ce10a40f181dd2142049402f84671042209c3ea840d096607ba233c20d04122782214c42913590d761ae90390853267c0a989a086bb0cb41ae8b410827056c5ae435d82a20d72179c7fb0e2e09b41cf839b073a42943ff84131019056609890950a6614dc12282410476091c10f815904da0e7c1cd839d06560bcc85287ff101a1fec209c47f20710bce29b9095043e091c11d8241048a14cc0988159073e0e6c19590a50c3e0e6417b836703ba0bcc432882f218640e21b3c9cd13763e3c1058816865704c41cc839f0706091c195872085e714cc16b858f095e04c472f839b07320bdc1ce839f212a14dc274823b043e429417981ef011a15a485f881685e704c41cd839905ee0e7c2998469081a105c85d885508520f541fe41efa14a031c2e385cb0c261a340f782f3102e0f0441342f3a14a40e486181530dd21f6449282a31e0d05663c9870d0f221ed40958da31cbe0e7c1cd839d07321e3436b87970f560bdc15181ab082e00747c78597207227bc0f181dd1e0904c6299824504820b5c09881590f36118422d84550f6a1e8c4f987a682b304c4299824105ae0564401846108b61154409880913e6202a0acc2d7043e091c11d8241048a13a429b8533212a04c40ac826d05b6119c1b3846105e50d9e30f881b039e15a441a80a504ce0394070888108b21dda179c537212a08ec1228533026209b416b821f048e0904274815908ce187c235846905b60b7c22a846d07520e8420982f3025e06d40468dd7018e00cc2e581830b5201cc027836700aa363484c89c488db04c422a845b0476091429b853304da0b5c10f8247048213a484a815908ce0b6c16f846d13ea15a405483d711f127d6412882f104227ce2c583fd0a9e11be1dd850688db14dc84a823b048a14cc098826d05ae087c123824109d20564233861f07560e9417b846d0ad2205c4138f8f08fe3e5a236c26d074a0eac12382411c8a02a2233c02100360cb41e8846108aa104c1d4898b10ca21640e78ec71061104e37187050df2073c76386e487a321341d486ee86bb055c1058c36865b3e2c0a8815b18990566237846d08ce1c6438b870d0e46118422a87370e56162c763854f0a821c7439981cf053609c430f85651f161b040ac862c826342542998537048a090411d824705b60b7c1e881310e321c5c38686d10e460e2c195872108261c3c0c1804506ba0d6c052832d0ad2241e00f871e8827091c09883d10e461b441c5832b0e42091438682410e2e08ec38c90950a6614dc09b84130a0e35d438f801f216242ca209c245048e04c438682410e2e0f4439186d107160cac390823b0e324254299853709f202a42098569a16e187a209c01f0cce1c7a1c2cafb02ae2c12195c2470da2091438682410e2e08ec38c90950a6e13a410f82db05be0b5c1a0832b09f202a4393908f070a1c3c0258137021a418c5174385894215ac39782690e3a073c14d82710c3e18240ad8f8a86571b440da812d043e0b6c16f87330b2609f4226832b0e1e060c01985690d7a1b042d4862d00e20a8c0278d8d0e250cae1a08ee882630f4484a853709d20914120824705b60b7c48381310f221e6c36b838b13e6060c3c5827906561e6401c841309f20e12209c79101521e7c08684130126111c39d89290d710cae1d0832a93e70914098879b07a21b5c1c58907212a14dc4f989f50f3127ce01982450dae09043c8823b0f2604ac84a853709d2087c16d82d70682012c1c284f90ad612843cf82690f56104c22387950b2e06e46ee43858682129c76087b0826327cc48383d1212a14dc27482410476087c16d82df05ae) (ReplayFast.packedGroup 6 0x30a81dc0d701f140d61588eb698ff0a1463f502185aa0b740ce4fab9f562eea7a9c05d1ea5378e0f2817d1bc5362e0de8d8b02c93f7e11a821905aa07da7dfc32500593e5e018802b07520c9a7bccf7901513e2e0758eb901d93da616e82df03ed3d5603c80489e0f39740534f0580f6018a617c45d185d2b7622e8adc8b8b1a0c14f845f015e171435781169bcf15c47df8297015517766f380350bb93bd62c084c69cab164c14f8e54842b088c0a082149dd30e545fd4edf870e1c520afc47d02be40da349c4bb003e11fc3494ec788ca015c25c8fde9c7b090c0b240c18a2e015c15480c08c930e2471e436f871212d428b864906dd384e22b82a70a1a15ec709852c81f7114414180fa961700741128417018928465858a1115dd3b0615f858a9d17129c77a84aa9b8b3b8c6e28eda9ce700445794e458b2e164c45e4e27872a105c00e822b011e375a70fcedb1bc2084a6eec48f091606f4122826a9b0b0f541de4d758b2212cc1c78d969a2f04a42288e6b0ce9121e0e58487199d337e14b8f68998f13e429f46b9806e1ae2644c29f023130be285857a981b13e429d4bfb80a206ac0394bd9815a08940624b8b882242025bfc24701a12d7626181a0858b0b1c1628ede81170e940454b0592920a4c0244b03848e14ea56ec5110af52abe1c784d28e2b116c38a45d98256106433943678a3214ea11dc45f01721762109c397206905565578add1881024e0f288088033006423982410476024c3fd82470e3200641098245043e0b6c16f803104da0e0c1cf839d091e0d9a049c0190426024c1228241048e09b41c1839f07360e741a2848f120e0554370880d160611fc3ff4b03836a276c29981410fa5286e38b872f0e3e11fc8174907a14a241c3684a11841a3612233c4670c3d27f64fa81531a2e079466f49f599120794627499f933e389c4d949f38fbe220c259888c93bf0cfc44086171595272e4e884671341267e233821113f9168e40d81410fbd15fe845871880330064136453584e209f44224205897e067a060cdc5023500661098241048e030400c871720d6008437083a90ffd03061238245068a084c04982410182200c2d187ff040a0eac1d2880d091e04bc17b880108fe280c5038a0d05d6325c19888071ce6202a102c247048209141a280c10e2e168c3ff8417100608ec3fd83830426024c10f82df05ae1b8429a81b51b1a067c02784af138a01cc29c861f0b6616dc2dd85090d86172434880c507820814406857f097e204a2d1c247048209141a280c10e2e08ec3fd83830426024c16f82d707520e9c370880d036a14d40cf8533098a11e429c8519101202cc21445358dc2200c3e98065028201544bd453385be0b5c6c6819f009e12bc745434580560ea401840198426091411d82470a6600641a281851b1a267c1d483a1074e018c09784c5139614d42d1815113be27cc617820b181927ce4f9820b002a30aa4f9ce7717f5277e0e78b028b4704bc63e89df039e2fb462481370b45277e4ef801b13e5277e4ef871c93e71b944efccfb094d272e1d4824704760914109853301260b6c16b8539065a212c0e782690dca006c38e499f8032091c11d8245042614cc04982db05ae271429c832d039e267a4e2c4dd091d267e4cf8021214a20c41d58eeb04d1267e38f871d003e09a436883ab1dd50d1600c824704760914109853301260b6c16b86130992132c29c832d07560e9c2c081cf214a40ea00cc24704760914109853301260b7c16b819f068a006419681cf0e42267c4e289cb0e261c7c25a801f0e5e0eac36849cb804242943ec83ab096a216a4e2c723004221324cfcc7d0e42125c19683a900ca267c4d8c71300361b724cfc19111f32a5c6a08ab48e4332140ad8bf68033091c122821305be0b5c0cf823b0a660d1439083a90742019409788f900321b4247cc01b0e4615a43894721891e0eac1d190a500ca04bc39187130da215a602a8ff48a671c644c5801b07521b8a1a2d08b0282008400d87d907521b72060c213012608ec16f82d70ad20d140cf853311f214d42c787210282030247cc569205e187c2148153041226f40c687d4868b091c11d8345012615a412089990152084c16d82d711f214e4817861f0852149c2c08153041209a44e7881491f3024c12282d70a6a0cac26e86130b1638945ec8d8d07520f640318e4d02450d1647c89250183084c049823b05be0b5c06083450ff20cac0cf49258a32100a490c8271cd21b8a47cc0930ad2084c16b818502821c8428c85390c26163a390c23b018220ba309c4dd099115a62b489d0868b20bc0aac61f0ad2082421440c18126266404682130476091c10f82df05ae0d14817861f0ad2054c0aa8921139626f40f080c10a66136c26240c1895e067c0c687130faa082481085c9018115a64ef81e513750d162c88093042608ec123821f05be0b5c23c832b033e14cc1a287df10361c8c15181a9028204ac4e889df03c218921a2c4b9096213843f7432b89ba1312109c093048a090411d82470f22084c29c832b068a09b2299c9c90ad227e2195c213048a024c136839b073a123c29c4213842609041228791048e1c34049821f05b60b7c195826d073e0e6c1ce8399070600ac36b87970f5612ac4cc84170372060c04680331bad0cae12282470a66424c29985350426)))) (q (q (ReplayFast.packedGroup 6 0x8542ad85592052146428d835f1b1e199c23b838300ca00bc11d82cd11461f9c42a887f0dea1e8c25a847f00aa2b92166c06516fe3cdc38587710eee4284869423b821e049c2b080e908be41fc1668619047621ec86988508477101c3d442159d4a06ec77a81c5038605fc16c856b094e1b647fc828d042a08ec23b826706be396c1cc83a107fe1586087806111461f9c42a887f0dea1e8c25a847f079f0144572423b842a3a9416c86d91ff20a342b58501048213a423b81f5011a099c0698e5b079e17ec11d85190ef603843a9423b81a615ac27481d711ce039411d43cf8ad622a43c38d7711cd085675281c5038606ec2b58501094e1b647fc828d048213a42a087b303ea023410a85550a3611dc13689d907060e640178715079e226c44487f50e0622d445d840708b610fc43143cf81a617ec3ed84070892158435d86bd0cba1a341e783b1115a216425d87a68fb71de407087508e2b034c087812708be03ac83f82cd0b26186438a82a5022e178c35b8f1b0ac2224a38ac825103e10fc7414619821e0f8485080b90e310b364308889105a02e486942159ff23a94146856b0a0209040fa808d1cb6034c0e281c30376069428484a709d215040eb88e701ca09b4814866707063cb410a423b8f0e17ec39c4215842a101c11d87db059a18641538add0d8e1b2c35b864d0ac223ec47888fd11a2015425c87148fb7101c093845f01721ea448789031222242448a88d3122e0bf425c805108fe192211dc40704761864093845f0f5224444848c1b122d186647988de847708ec16682a715ba117420386c70d921adc33083fb0ac223ec17e88fc8ac311242b042cd920217ec472423b880e049c22f82a50f52045c47186af089608ec1668628842b1f6c22f882901720a9408b85e50bd218643668add120a0854485482991d217ec48947db91c217ec47f47a98b2611243d447b390523a9236ccff91d4a0a342b5850105ca0b9c36c87b30fb620a616c824e8fb7090413582b5086e075a3d9c4370ab51eb600a8be08f5319ac3d2c6b70ac11e86096840921a91bfe5908d7a8dd7368424746d98ad614047fc82411d4a0a3447684a70db21bfc17182e50dd60b6415a82c10306011407446ff85c60b942b5855904ca1bae0c0835e8db315ac2808ff904823a9414688ed094e13a41d2835b07421b642ac81d701ca35ec77b80a7005e2dfa36cc4a707420d6c1d2839907063914173828d048235dc47782e10cf609ac247802f0992069429e851b0f661bac77b808d0db220743f0879d0de2221411181410d251b662a086d90aaa1bfc3d087e90fca1fb43d286de8dff226437f88a5115e1e96224812d1d051e8625a84d321721a243d486b71e351bae42b8853109e1f6c375885d08b6101c45e46d990521e943d687a10f1e1b64204845b117b1124431c4b50ca520a617189c12172248c41487e90fca1b7c3f8840908b6112423f86a2905312d442088291132229413b829d044611243168efa8f67218c45e888b0fee1ecc25a90b891df09042c18b1091db15ac0e38df104d623ae2ac858304da138429e48e78ad615640eb80e7086d23361f682111041232e5438aa714e202ec55448c9a14202f448389a51366268c4ce89af183e268234bc697119a232402b88ca91c723b447788e311ce23ac1538ec691ef0fd471d48f5972e2e7c1b28a8091e723d447988f708b60e1c2c98d169d8b00545c84ea5a04615ac4f484a89c570a140fa4ded80222e4259dcb3f0b022cea6e7c65b0832373c0614d1f83ca37b469e4adb86a62b6c7524a4d949a079c0f28a2e95df146c7624adb88e60bda308c23f15b504fe1738b5b05c62d545ab813f1a5a0b947fd8b58827f0b9c5ad8b5705ca2d6409f8f11166104fe1728b591ff60b8c5aa8b5705ca2d6469184750cf21a0431d86311a86184409f8a3f05ff0d0c17f8d1e827f0b9c5ad82e316aa0f2457783c305ca2d6448d81d916a62d040ea813f049605dc6cc8e7f083638ac5a84f7f80ee3d3a70cc0ff008d2c4670c853c95f3018c7bf806495eb05440ad8b1095e72bcc57a8af8a1af056c0f450d5872a19aa56cc2fd00a62b62869c2fd213d2bd61f48af4812b13c404a85faa1a3098c2ac50cf81da048a866c2e500b60dea865c12d0ce5432627c83d8a18f056c86150b985c61c844e044fb852213ea613c9630a4d306e1548ec688d7023c0488806817b02f4179846a97df072c0b34461870e16442308fa2938327047c78317061a309a4e0c9c11836055c5f74997932e42e44c74d7d8b2235f246cc40f082e236229cc4f90a714316123853c9f47111c207866f0c8a19fa65ac9a1002627524d3c30b134d32960a8815313d529660c6819314e51c86338872113b919c60a88153142913ce33884f28baf175c6528cb4949b29347d18a589d3316441508e991e85365e2c8845d0a22365a27dc24109f607da85fc2ad0af5412e82580faa1770d6413649e9874609b2194c9e905d226f463e89eb02d20ca40a9830b0f2d42ce29190b1856a1632855c0ff014917760d885dc9d5b0124756804a88df154c23750a987360ea403150a58026268a84ac373025d424e02f8f56928b004c4a24be989322fa27a9c39f1ea5423e0088974a117236c6788088a10310942138cb0a0f309c40e786230c36097a73dc0711cf63222835c2250166) (q (ReplayFast.packedGroup 6 0x420c85f86cd0bd20a948248b628af70ac4810826689070a14308826705ae0ac40fa87e70e26023434143b181fa15043bd878904361dac153851115ba1b242e4857b0b320ec438590a1081a089483580c516c62d3c046815103c61d8c3b4823d1c550ec607e878907621de42bd85990ef6150410d876b054e2b7436785110b2218443b486bb0412120c63746bb84361dac110894d16c62d3c0ee862d16ea061c0bc814d0ece1d943b182432069120e3bd821b0ed6144410483eb17f21aec0f181e514220f54241459984961dec2a0821b0ed60a9c56e86cd0a22164422e8961170a326c66983eb07ca1aec7268ebb026609b45eb8cdb0836154c1c185991eba1e1a2bdc77b0a821e2407e821b0ed60a9c56e86cf0a220ec43bc85910ab21dbc2bd90a10e1618443b482710442073c4b08c531936304c31681a502f205343b28763094238f4011878303721b522bdc76f04361dac5c28b75039e09543b483cb967a13fc0fc80a301d10ec63c4877b01fa0f0c1de857b07961dfc1d8821b0d771dec3b5851119ba32041048ba28af71e243bd80fd0a8215643c3857b00321aec3b582a70a222b7436386c90d6e172439c84e909e23dd43b447398d761dac3c384070786120c283828502d607d439c808d013a41ac385457b8f0e0f0c3bd85010f0a13ac285848399ca323c10d8baf04121daa1e5c3c3077a1dec203878901fa15042a9876f0542120c3c2850b185e1b242d385c917161da42bd870b04364284769823317460f2c061457b852208fc2b581f689071e243bd80fd0906144410d876a890713ec3b485530ede0f0c1de877b01fa0c643b581cf170a0e4e66e83eb19a50c6610d80fd8a8214242938521003221fc18c84830ef61e2422e859101fa1de420383930aa61dbc150857b0d9a40a4136877507060e7c22390cb0da903f624187890ef6117418c887f0a4200642938509072613e42c884fb0ed215042a990290ede11cc136877505ee0a84138839d073e0f7c2bd87830daa023436386cf037204b46b2862d01fa08ac39c809f0e15120e29080190a4e3644241466986e20dcc0d044838a4200642938cef0a4200642938fb90906148443f83191126420c09380190a121504239826d20520e0c1ce839f05ee01841c0832f1d76432444d889908f212ac0e181831b4200cc00b88a5217e1b1c36586430b521a343348f2b0fc62fec379466990e619a43ee48a5917e219443c889d0b2e3e8a44cc52110fe006444c47db880e1f6c42a489ba106049c3ca87b50f461e343cb879f0f561e6414f8409088e35d2241c31909060c64290801908e6052c43f848f113315ac29f489389063bd231cc2f710f2219444e84d585d60bd218cc5210032149c18c83939f7215721b7c15115650c66290887f09f6149c28485410aa6224c14c82d505b20adc265806706321dbc3bd87890eee1da43b3845d0af612e4365868d06de1d8c0d48e9912ca251449c818b12b90dbe00c816708f2121428b87828633132c00c9083063205940b3801708f21224242885706de42fc36486cb0d9a18d434685e90c721f7c42688830726135231cc6390fce1f642048387063518e644d8517107d0dbe84188ab111a1fe443288bf00ae0dba18cd083024e132c27d88991156211c44688130f6a1fe413882290352015c4528f430c5a0b4c35786390b76322408d80d301aa02bc3b0873713f6042c5bf809f0066005c44e806d0e0a009466f8865063221e2452c931126a24cc49d81371a4122660938591217e1b3436185e91132221402b84b911362a8c5598acf0ffa1e540ee814d03b61882442c7d30f1a22140db81af0fde12843db489b80ae12e46448ac504aa2b3a44cc83510061e6c3ef81a91e85224e29080191e2922163eb8f430f1921fe29080190a4e3ee42ac487b81ca3db2431d083055a3f7242ec39f005d215e4f98e6d097212d445f48539e8e2ae23edc40f0812223a3d9c37504d91d76226844f0eb9036678c80d901aa1dfa36cc5970b2a22e217ac9c105ea056c0a88c5c85eb20a45014215842a0bd4241c39d04d90bd610a8ff91d4a071c2b5850104820a3413587b318fe0acc24190af05e9120e7fc8ea5051a15ac2808241042a071c13587b3056a1dcc24184cb199d0bd62b58ff91d4a0a342808241042a071c135877305ea214c36c87b3056a128c0b387da90a73fe4752828d0ad614041208215038e09ac36c87b3056a128c24287db88ee11860c187150f321e6c3cf87970f6a00cc23047b38ad623aa3b9c2bf0562156217acea5042a3fe4146856b0a0209040e3826b05ea161426542f5829615ac2808ff904823a94146821511da128c3d9903d005e012483f89070fb6100c752821509460bd42b5901508520b344148773102e02b438f4829a1863e3a3edc14b005e428c85088c9202a17ea3d9c6d908ed1bfe15980e7023d135e0db84d6842b3fe475286ff04291ea60a084b515651bfe2b586ff094d085610a856b094e199c247436f85fa0dba38ac127025a233a35dc2af043108562b58ff90a02090410a853c8cbb25ec4c1815312f117ee48384288ac303944ac42158ad6129c7fc8ea5051a0e1410a9040870b0d3c13642158ad6129c10a835f86ae09b2166c013140d08ee4cb8af50709085675281bb1dea07140e1817f0ad6140425386d91ff20a3412084e90a82) (ReplayFast.packedGroup 6 0x4c645384ed1011024e3bd8097056a155444f81d108b2154445484430266092c2a0809316de2d9c5a18b3301d604c42748306826322a45b981311042086c28d8d8282630a941d840938ef6025c15a8555113e07442a888a90262024c41084e9030d074606980d704ce0a243a94187854a116422185410761024e04b877b0262208404985511152155415a8b83030e20247ba828503f2006413388a701d613ac051888e830f2e0c2aa8b530aa222a412584ed114e006429d8d950b022e7468e8b808263155444f85511152110c15a81270a82086c79682170a36160463f819f043e229c40485030fce13b413e82a907ae2d82049c2a503fa155444f85511152110c09982b5024e15040e8809303fe061c1e58809026209f42c083d703ca13c45a48b4d1f8a0ed21ebc5930aca2eac360818d0c5a1f9c0d2819e87973dd40fc8019047e08f40468525114e1ca43d18b4f02a6373a0c3c4591152110c274818710120a1413380d30763045c3d285e2830f13a44548593024e076413e85030aca006435a86c10d5e18b408d81a5030e013c07ec26b20421f9a049c555026615441258b6316b614942c0801916be125c04980fd03b2382c283409396822d847ba809283a30a942aa81330aa222a4125820b16822d6c0e88b61060f079469e88090c1e3dd432b8019076a13ac45341d18aaa04cc5ad889f08b2154445484430496150427480fd04fa159435a86af07962d5a07ec1d50c1e195c1da83c30429025e07e83b1024e420c04b83e503a222ac2bd821b1042082c106850d114e0064183880909f615642ab824b1eea106c27e83bd16b635240ea43079156086c410850d041a082c5a0854103b2078c0f28a1116c236145ad856b0aae22a4283841b07860f5c1dc8b5716aa194432b83b31aa21a6c776844d060e0c24289457b83a2025c1f280fd18fa082c10e41d181fa086c0e8422d8ff2142c3f941d187ca025c0e88c7d04160ec407e852b080e00642bd853b181a13f42ac87fb0ac608b47268d85019e3d9430c87190e8a023c578457b877a08b42b1c3e907da2daa116cb6f07ea32a20e8c3e5012e0ec407e821b0a56101c2e0857b0ad6086c29584070ba214440e881d90af613a400c90830a82155c283882d04fa158c11680cf1ed6186438c874502d63694755422d89d2361411645638bc61adc2b1422d8786106c28882ad043615042e386b50d6e1b0c2be84971a9a08b41f383e31721171e10d816b0e8a027c30c9049211908b604685110b22049c2e3822d0cd611443a2809f0e3208ac34141d18a220ab4125852b080e006484185410ff607447ba84fb09fa182c274882d077a207c69386b10d8e178c2be84971f6e046c1f688f68d6311243d245d1843614ac2038019105e082c10685d110263dd427e83bd211917465a081e303ca28445b08d852119170604b80fd043614ac20385590ad615ee00c853a87f70fec0f181e516590fee6148b0087cb025c1f2857b07f516661ab82f68af70fd47d343fb87ca025c1d880fd07f514ae285850f105d101e462851110550fee10d8b7b06320fb430c882f199a142c1de882b0c2243145818bdd1e650f9604b80fd1f52086c410831996f6084462341ed811a13a427c84fd013e22a44048753044209f40f6816a816f08f47ba4097876203f404b8b85016a02da0e9c3ab098902de04b80fd06322e1441080b717ae39341c940b781fa0ec404b8319170a02dc2a0882f10421864069811115a2074c3a280d7104a154c4168cd308a20f942e8822d870609b20e9c2890216099c16b82b10d62034205bc8210c32156440a8cd307d6337472683bd17ae03543a2809f13f5025e1d880fd012e02dc1d880fd016a402204bc22d0762420c07e8541012e074c7e9848316ea2d8c12a8839108e20dc20390bf0d92198400a83fa890702e4104883904aa31f20e9c0fd045a0ec404b80e903a620e405c900883a7073c80480ad01721ca4404809d1e66380a04bc0fd20fa03f41d88483045a1574295857b08362fe45e080e901e2166452980ff162e078c0e9860f0b82195c04b83b9015e2d8a2cccde3042a323a2bdc3bd1902005467f452b84aa086c40a448381fa41b21e5c00f023508b61d8908301fa15041e584830ab20c644178821217e1b2436686cf0d86169c2f4906d102a15ec30c86110ff609c41568591024e0954771804f045a087c1218d8d0c5a0624442422d8c221fec0678c0d013e20ac074840b045a2ec40f2852a8af7421c5ba448387960ec407e80b78a82086c41080b72106086c41790bf0d9a17a41568b6316ea218c08d80d3009e062c2bd87d487970ec4841812701fa0a942cc88ab01722d8c4a78b75169e07fc1e586bb01a61ce43e881790ef205ec098862105a6204c35785cd0906062c08d477996ea2d3c0bc894f0a8213a42b588c70502394c2b1473996ea2d8c143824f05ae0b6415881830ff205040c587b515021ac40b246bb849622ac1e19083167a045c72685e30bca2e8c35b85a70d7613a43bc84f90e7223123bcc5410aae231c072816b0ec11aee5a78baf0262353c68f841b1f010f2e5ba8559108e073c12a83cb102516668418541217e1b1c6b286bb0b311ce6205852a8d770f0c05680b904121ca45fc86111012078c0f281dd1422323c1ea83d7013e3fac63187530176366c22780f88b33))) (q (q (ReplayFast.packedGroup 6 0x2d9c5be849d08260d041ab8db516f1104e5b384a7095a136c0bb8d2117010fde10d876b102a0fdc40d8e5f073e1f54371806100a229d21fbc76b053e0fdc53a805708510fde3b5845f009e42a408d88170bca102417e866107ed0fb6284821b04da024c04b83d706261dac00883ed07d2158c209881b0892018c03383a5075611a603c8e8a889329dc0c5842980a61f5437182bf1ee5104e10d8e5f073e1f54030818b14ed0fb61eb821b16de2e441f6881705fa206c72f839f0faa01840c58a7a87db1dac85483a9073629ec371805310350fae83e83d687cb0c343cb43d7a11a0f5c63783eb19010f5e1f683f518cd0c4e105821106250f36846846920110f2e0e481648773067c0d081bf00c50d7e21483b906bd0ec630c90a10e15063e1d88721031e10a41dcc1510825063e49186d9076a06a41dc8c7d031e0f2c05787850ed21e0c23e8c4d03ba367a1e5c6d90e2e1cc4397847d206e313435581dd0c590ee60c68ca4876b1d9c057871287630d7c1da80af0f0a1d9c1d88782876b1cc43978713076311f46008c35031a2fd21afc4291682055c5a5435d8a0a0be41ae895b138221421aec23b0a0a0be41ae87ff21ae26621aec50521820bd40f18807101e0f341e484811a290c8e17c85d710a2201c3cf89c1164a43020facca5137a055c60041ed89220e9c2464187830e055c0ad8a968313062c0c88c84830f2a840a88ab0826304c40c38aa68263062c0c88c4e81fb062463e40c38262067a05ac1a10fcd024e3bd8097018603f42c18217104202d404941d180f601820c4c9571571061e0c68ace8263020c0d081bd215200ba049c0c3012e03f42c18217104216043bd809310720a7c0988b67168a2d4c5c0818d0fce067c82a81bd037e07043e487a30dea228c0bd822302a61822098c0fd0186025c2c182170a4a208404988390ef615040e7880909f622a4098825501aa31f43a981ff030d04c607e80c3012e160c10b8525012620e441081cf101213ec454877b0a8204c463e8b3303fe061c0744131812620e407e80c3012e160c10b85251042073c40484fb115209dc2c9855b0b021dec14f81270a8204c40ff818701d21d4c59d8451031a1f9c0cf9077034a02348234187824e0a3c0fa81f704d6028c27481a5111e112472a413188362cc45ab8b5f1c9a10cc24b8b5b16b20ee41b18e2081fb030c0498839012e150410d88210262229c07e854f031207440e7880903da09540c380e9051e07d40fb80a3042907b663e820b16e907462a080930262229c04b80fd0a9e407c0c4c839115209dc10d88210ef602b43948b031e6613a4046818903da223c28384491a0215943a986bf01aa177a0c4c77b0436208405687291072082410681cf09062f044048d0101d103f610d882110721dec44f80ef01fa0c8c0e8413184362084061809310721dec04b81890262153c44f80ef01fa0c8e06d8fec826314a410d8821107222a419188090a06073c2768130864722a43bd821b104202b4394852910721844102888f0a0203a43a984eb01aa3fb45ea41898a52030c04988390ef6025c0e8854f0646062410280e9215a1d4a0c4c8a90a52062440443238436208441c877b039e202410280e90ea603540c34205851e07d46df81f683a3086c41088390ef6227c07780fd01b6061e598820b1679030e3bd809310720a7c093809705ae0b7c16d821f0032229c0c3872903a2202411a823d1042428429287a303fa030c13a827304ee1d4c3e488a9030600fc250802b091a0d720fec1a9036e1f9c10288a2818710642ca82d30c5a376c2e686ab002e030c1ae808d08f207e4274852e83a3061c3948019114e165416f82d70ef6024c41c829f012e09c40e8821b046e14242c087a3033e1f9c0d48d9f08f211f424088a3199e21520e8c1d9030e1ca400c88a7012620e404b8821214214940e780fd0a9e22a40c4c5031599061e00c88a7012620e404b8239047e20842928809039e03f42a788a90a0613b45c1813198a2084467240fd90721dec44f80ef01b62f5c59a8211176d024e04b85511152024c07e818721421ca40c48019047e04c20c4c093012e154445480fd030e428439484e90aaa04cc7ba880909e213b444788a707b23cd45bf835f064503f60fe80930ef6025c15a8555113e074422c85511152110c2a08189114e006410b882121420a9439483b1101209f411080fc87630a1483f9010831307f4049877b012e0ad42aa889f03a211642a888a9088615041d8882121420a941138729076a03f4137827d0506202483f875281fb164c09385650d6a1b04357862d02320694027818901f90ed62c98127047e090c40487a304fa159435a86c10d5e18b408c81a9035e013c3f38f250f910ec62a888a90b260ad4093821b1e5a085c11b85090b0231fc0cf821f04721e8c40487e70e5209f415481a91b3a3b4a0fec0930ef6025c15a8555113e07442a888a90886150463e83b1076a229c0fe88211e5a085c11b8c7f043e08e43d188090a061ca413e8c0508321a820fecc7d03fa0824108852519350ed663e8019042e208485082090e522f1464c8f3301d6340404f8506876331f4049877b012e0ad42aa889f03a2154445484e9030e2084850820904221ca45e28c9b04c6149400c8b7f1e6a09ac183c26d064a0584272848e830f086c796851b18fe) (ReplayFast.packedGroup 6 0x63453f440d90361f7c151812700d207241e8816504d6102400b802304de1c8c5ec82251dc907461dc8115070607441f183a9039205940b3826b002e008c23c826f081a015c3ea87d90e26102418d85cf17b110363b587670f061c2c15181ad096a04ac1128d6287c7120c3b380550da9074653b8a7114fe0bf41b18a5914f21f64061c3a1025d020e13680c1012e160c2c0851b00520fc404983e301860744041802f07360e84192840d025e056c1f784290892120c537815314f9120e02b80530db911265ac836514e110a637787df0b4601445384083818209b404980970b02146c014858307e20f8c00c83a9074a020c247826b0a7e104e2b684a687df2d5c5a3815317250f8e5bf83e307520e941cf848f05ee0d7c3cb90d30f350f8e1f190a907360e840d0812f081a104c21483ef003626c437784b50df90fbe4d089a907de26aa214c57f0d2e29c2209cb5f169a05444d7440d83421d8c36b87ab0f361e3425a805314fd0f8e24785fb0e1a1b5c3cb83e3003a0e644d689a905ee269a1f8c39d07460eac1d383b9025e063c5bf83b507c6241c4d089a9135626bc1f7c3630b450f8e05e870c876b00641da418f8756006408b8def17dd00a604b80c10a3616042c1801904da024c1d88b7f002e030c0e8818f0052008c0df83b5890a2fba0dfc1bf0ece1dc436a878308120ed43bb84b505fa015456b43b58b2e06ac09683830a820e641c087751de6153c2aa87870ede113413b85670d7a1afc2d4868d0ce601cc55783f1034506fe1c1812708be02e43ea8827102e1b8c2cb840900a23ba42d985a90c0219bc0df881b07320e0440c8ef3089a153c41641bf896a3b7a0c7c1d1002e0e0c1f1811702b602e43ea8827031e00bc40b839f081211fc40d831b1b5e145a0c7c3a907360e84371881b025e014425a8e1f1fea057e0a98aa282b71dac3b3814102b60ea41cd83a10daa1ddc097856882b71e0c63e8771091e11fc0c48ab0822f0eac1d3802e81830c641368093012e030408b815b0b06160429281a1042e08dc10f8235047207b41da834502be02bc2068763031e0e741d583a70eee241c36a877105fa01544c0415f868a07b438687310816063c1ce83a307560e9c39182f7120e30c438f82fd2186281a0adc11701820c641368093012e086c1d8815b0486034400b80290046057c05c88170dc606fc1ce8ad9103506fe40b882b0916209c0b3847b037a321c5738cbb03161f520afc3e70ed61e143b8822702be122c3c1847b07de321a0afc383073a2fbc3bb847905fa18da0adc21b03da0f8c0ad8017037e1dac3c282270816104c3b381410352057c643878309020e9c3b84413844e0afc0d0819d097e06943c1847d02be0fbe1048ce2837f005c0f680b91056102c1f784130faa0afc0d0819d1cbe12bc25f81bf1036209c371847d00a6387a209c231002e06140d4841304de10a42c782d91d96209c23e815f15ce062c65d44298b0a09ac26f808309920e6c017441383520aa41188595024e0e0c313862d0b521aac5fd90370dc60eac41343ef824e0b5c16f82db047e36342c787fb07de1f520adc21b07c607b406882d705be0b6c11f8d8d0b1e056c09380b90faa20ac3fd83ef85520fbc3dd813717f22a940c58c0687df0e0c0c1835b09b6129c41385510d8a09c440a415b8ed61d9c233814117f2056c643411784da025c08a82bf022e0dd425f8063074a11a21f1c79301721d8a060c31904da025c06090a9022a0afc08b8eb306ea12fc031848b00f62ea41af81691f41030618c826d012e030415f81a1033a3acc26181bd037e2d3c5b18a8103da2ea40a987630f36014c36b40c186324024060826d0126025c2c185810a4a085c11b821f046a08e40f6834506be1d8c38687950f221e341f18c7d14b22dc21f1c13104aa17140f18fc881830c641368097056a0f8c06083ef0fe60fdc2928217046e08e40f687af068a0d7a1fbcb7516c6062c54043ef87c6030413680970aaa3bcc18c81a116ba3acc47a888687c709b404b82b50632045408b8eb32011045e2c7819f1e5a149208ac061073e019a060c3190182068475981148183024c20580c108a609b404b85551de60ad42a883190706045c1f7839907420e8c83084c907c6163c22185251e5a085c11b8c7f043e08e41a2818f0e1a3e8474043ef8816165422988770eea04543ee8443024e160415483811b8e015c43341178126102c2ca80c104da025c2aa8ef3056a0c6422081150b0214941c08217046e08e40f6834506be1d8c3cd88d70f1904567f38b628183025c2aa82b50aa20c64136838301261dfc45888b5024e117c2ca840b018221bc22684710cda16b42d38ea910160a1413380d301d6045c08a820505520a9402782351b1a1f52060c093012e15543bf845f116209b477982b506320e641d083a3074a2204060806307723acc47a43ed888a11043a543e78816102442f40c18efe220442c88ad01821faa1f1c7871182218444488bb0fea030623d80c08633142413683830126025c10d83ed075e393475d8133077a106c2a7855507860f8c1d883f507e60f9c1f783f706322f443b5881501aa1d121fbc541041a20b42c98d170e890fbe04f810905b6033a1f1c509070615041fb841318fa2d5c5ac8b3112822d4c1f183ef093a11d412a85d5108a345c06e44138416)) (q (ReplayFast.packedGroup 6 0xe848308edb10be0ba41e08fa0846300e478741bf80520b047ff81d104be0d041a48375075a06fc8378132837f024c10782310d2216ec12f8349009e0ebc0148fff04a20dd41a0812d00321b6416081d1037e0b6c16f84af07060e4c1f880330b3e220c165845b07dd0fc61a08e8a875f0b6c16f88a30b3e00cc01c81830f910e4e20584190822228c394888f0b3e0f7401980370072027c0c1873c86933cdc014425f84621a44107812d0126006436c802905823ffc0e881bf05b60b7c257838302d6097c3e0887310da060c20584a7006633ec2a78f0f026621bc02784531d9219cc6cc843f07ba21aa12fc6910b761a1c3008019095e0e0c1cc83a120c213246c6804f04be0ba41a487a284bf0b6c16f81b500e201cc019801f03061efa0b5c6910b761a1c300820f00523ffc0498019095e0e0c0bb81b104be0e641d09061099236340278073002e05a4254854f026605ac42a801f0f4505ae10d816902d60d263cd8edf0f2d0c66070855a8463083c0148fff095e08c477088a28463083c01482c11ffe074404982db05be12bc205823106320d240c18b211dc221ca1a4c7cd0f823b6c1d0847b0f7d0c6625781b11dc200641c1887307320e8483084c91106216c6c682fd009e16f43d582e984860b4601681688463083c04980190db200a41608fff03a206fc16d82df095e08c41a08ee1059741c44564231868204b41c1841b08a61104099866f0c8a08c412fc177095508c622083831dc21f340c1803306960d24174833107b2220c44b839b05d6216a107c09300321b6401482c11ffe074416d82df095e0e0c37a86fd0e02102c10786db03062c8425386ed0a9e1be4229844104621a445578695099e0b4436e847b1b1a397c1e8804f07dd08c600c870108161b641c186730bb20b2c3688239048607b411886d6841f1bf4257838302ee06cc25584d307320e8434384c90dde1ba43008d8d009e3b7a0e8c3ab072506fe0148fff09b615ac049801900523ffc25782c10a0608d411f823d068a048c0f68f371c9a013c06081bf1042097c3d187290036119a0dfc16b0f5e1e4c386850f016640220b5c3d706be074418c882b07e6209a060c6f50dc61b5c36880b306bd024e014904d00523ffc06081bf09d20b0426e839308f20864257854101a639341d7839907424184264848f037a05941358df11be60674016826f0ada038c027816b07ae024c7998313011a083a1d7c0291ffe03040df82c109ba0ebc1e6841304d50f360dd81c30c260e6c4e241fd903221cc41981fd10010ebe0148fff075e03020dfc4dd0a76389424681bf073606f426443af89ba12aa1c9c39f01be0164264420f8e8a025c41642079036220c41a880303fb165c087c29b20f1030601480c11e6d037e1cf8f730991030629e80c100520b0410c8fff095e0e0c087804f06ea08440b3826b04de09440c28ed700b20e4c06f8821114e1e8c45186f5044e07f423e83f3025a081a06fc6d907060f341d7882b11721c0411181b7025a037c10782079ac6387c103832c841f04b40db822308fe217c1d0812f02ea189c14d8207041e31f473b8c4882eb1a3477040df910e0fc423f885f074204bc43a840d18fa314c63c8bc1093a0cc412a81751ade037a206c12d036e088c0a981571826084c1fcc2031dfd0ebe1c18231075e206c2248882846308c437186fd0a1e11f40db8969190e36dc67143af87060ebc1d083f9102e112442d43f9836a0bf42de43af825e0ebc40c844910e50ebe096845b08160e0c2a083ef08a2153c21b83af07f2143c413840d10590fe62058f0307f2113432f88bb0d3e40da228c825115a112628783f388fa0fc66438c3702a2387a1e6c6d9070615043c987af0f361eac36b840b0a1e116c09683cd07421e6420687b107de153c3d343efa0ae110470743cd8f2e3e8417e8d048727013c29e8e4d04be0e4c1e6879287270d7c1f78345005e033c1d09009079a0404582881907d21b8c3a280371489097e45387a311461bd41af847d002e387a128c37500ca0eac264421186ea0942060c0291ffe0b040918f3706ea030429e821104d609460cc807d00c908460148e4d01a60b0410c854105ba09bc131816704a2208441c88a70f46089c14d859503fa0e4c108820d04be25446e84393a00e0c661048c1302a6338a128c3d703a241b46198393041220ac40a87930b2a102c118825102a60534296894b1b39074646683f50626309467e81530f2503061ba804f0052048c7268219095e150423c84dd0c2601640cc826b037e14ec2748df30ada038c0b583d701820c4c1fa83f3104e1b8c40d81b90c9105ae45186f511523b6c3a986890d6e05aa0dfc4dd091a122c1928164818337c426e80d3095e00a42a0853b1be615b407180930742129a049c4e904de11e42478165002e00b4799808d03e6024c04b88bb1c3e1c0a04bc16b08a23282049c7470e861d1484e81cf19a500a604b809304da0c6406080190052086c29e853b20120ec45bf8017031e0c94247802302c206fc15f8e5f010506fe08a81bf0b0a184c13583990825020e0de81651e0a0672014c0c1003209b404980970b06160428d802907e2020c0e88449090706f40cf4449873204541c090711de5103622685971cd6159a0e8c3b9022a07443bb87df1106165c0d6840d0dde0144214ca7314e2) (ReplayFast.packedGroup 6 0x25bc4b9896c812715647578556805305341ce83ab0052138c26d8485029a13840498bef022e0342049c029012605341ce83ab09b60c8c2b7856b09c6030c0fb848585ae067c032812486471564159852a8187053427083ab074e00b40b484db09c60e8c17b839d012600a42b580c305ae00640cf824900ca0484726822d07b21212061c14d07460eac250804b0ade15ac27083a7005a05a426d84e305ee0e7404980290a7e09ac29082b905660af410e855d00ca030c090841b1dfa3934052803b07b20c8c5338a63147a125c74e425f8e42097c5fb8157186914ae2ac855701ce1bfc727806507cf0b740cf414d8052024c0a6801907ce0fcc254856b184e14ea1f9c4a50ab2155c15980e7049d0f9e049814d00320f9c29390050a7500ee1f9803b0f81101e116810b0ada0a242ac43e7829a00644b1802887a71d34377803710cd08b607180e10ab905360498029029a131c2628375057a0e6479284aa829b024c0148521029a0f4c10e854107ce101c42b82bd20aa08b428bc3a10955144e443847d110508b601480930a4205341e9821d045a0f9c2a0840710ae143e0df82bd033e0b7c81f450b9a0a005464344078a420f4c10e83e707320e6c20384f180be0682203c48b05ee08742908407190e318c637830b09d7219442d848389661f62203c2f7043a14842418407184230ac603830b031a1f62241c48b043a14846718cbb031a1fe43f387f30fde1f543ec845d044e080c73e8f26880f122c0a98fa107eb090c1f8c167038612aa1f3cd09002a322a061c06501850f4e15c8e5881872bac65f8d091916062c3f387df05fa0d943ec80c31a25087610e8407114d08b61cf83d310ae08b41218392845b0e941cf812f07520bdc245822d04a601ec04082191a1e32e46798d0315ca299424e83651ce108b6245852107cd05360498521005205341d483a5073e122c17b84c5045a0d141e9885704a60f9e3da87af0f463e842858d1887a70af470e42538e42417c61a422d839205a40b3807b1ecd05360498029029a08b40168325073613140df8253024a0b5c16c8166845b05a4245839b098a06fc129812505ae0b640b2421d8a5622ac2868820837f0af4241414d812615041a2814d073608b40df87b50dae1eac3d1879b08ba142c258857702eb05d436541bf81260d140a6839b045a123429081bf117e228c37e872f0a1606d400d821d139a054c4f041bf81260d140a6839b045a1314182848d0a4206dc23e83e7043a1cdc0df83d30e45087600d821c87cf1c1437a83d10a160f4e2588d18845b131424688c511721c0439887af110e006c258825e829b0d1404983d3029a086610c88b908fe217a10cc47d0902216a0a6c093068a0f4c483848d0a4228640a681bf8e521cdc2858730829b271c4ed814d13d6281c0498521143240e41c18029043a22e4453870110560fd415c8219037e14cc0c5822c843b2864049821d0e0a142c37a421d943240e410e8a0701260e0c014852b07ea0fa415c8dd51426013c726811e87a7123429087b50f5e1b5c3d1870d1f421e5c285801d1431024e014809320990d761198dce8693241c12f82d106c62754503815313850b4650683d313ad097e4e4867113b9094e032839b09160b420dfc22f036a01cc6ea85b7114e17241f380c48127094c04983f104be160401482c11c9a0d2402782171e5a13ac11c8237068a146c246823501c2038c2c08f85006600fc07f8ef1037e3ca41ec839b06ba1b5c3d58fa11cd113ae67881bf09ab0e64255446788fa1a9a129c09307e2146c12f825320c207b42458325046e104e6d084aa84a7094c20983f10126160401482c109aa0e6423344e58a9e154407644d58b020b0426a82f689bf1cf43dc808f0e1d094e209809307e2160401482c104a613561cd8467837e085a01dc3f300761cf2129c02904a6393482642538826024c1f8851b00520b0423383d904a612160558d25005a05a41ae86d70f2e1e44386801d1331119e04983f10a3600a416084670a06153c2a890ce88cf0fc423380288827104c2a7825f2179119e16082528827097c1d284a700521544076904c87e300a416083f10a9e154420990ce87e7119c01a83f288cf1b4c01c874a88a71b8c0e786e483fb1154096807503fa16cc19884410cc5104e2098348840f1bbc096820688a30e044418827107e20340e78aca8827024c292801900520b041f8829704d601f4209843f021911263d587930f2a1e442cb8f22887f0d6c0c0804a8827097c049852507e2153c0998297003200a4160826b00fa10fc27d8413015110fe00c8cc7219240b418f83570759104e0498525003200a416083f1052e09ac12f80d1013e085429f832502c2123a17dc2fb0dda1ba426a86f2881b0c340a88c688817276c00a8a068633038c18c43f38dda00ee821803b0db50fc6049825f0b0200a41608e75094e12a41d2905502d50f068218e8e875f1b6c00e870e87270724594431b88120c6a165c075037206ac3f740978032123c39d87b10a7e0a0c274809684bf024c2c0802905820e741d5816b041f07040cf41bf85820b7c0cf816b80ca3cda049c0291ffe136c0148093009e3cda049c093003206fc45c820f05b60b7c0148fff095e05ac3e7818303a300cc787416b812600640df88b9041e00a41608fff03a212bc118887502d6))))) (q (q (q (ReplayFast.packedGroup 6 0x24610a80c501ea05dc2e285d701220894052814d0cbe0fe4016845505ae0acc16081650ab2127c01d8a4d0bb511560478122889b12143c843f9811e0fe2179c02d0b7a124411d832281eb023c17980f507f30b6409143f3814a09b41cc8e750c4e40141fc43cb931a26544c9823b04aa1e52179c0c5011e175c2e287bb005a3a94179878b040602941e542f39d4a1b6c3df8395082e08941d781b505e607e40468dd7018e00ec2e5826d0d1a0e8c25d87cc85e71efc1d7802d014a137c3dc83cb047626444ca898f1bd214c44cd40f5818a023c2eb802d005203d40c18ce1014a0b5416d856f02ca15641f9836709de241c17943f3805237a428c85fb04da271429e40c5811e175c01685690b8a150438c871f0da21c1c062870f01ea1c5c110827b07e6060c67082db0ade1c6c0b2873305361c342c98675036a394a1f9c1a5038606ec0e3870d0afe1a4c39740f5851a060c16c8f690376071c08f900520520192062c71f0da20e54383802d0ad200d406282030e1a241c11180f4840708f42de81651ed23c7c27e8f06818b1b443838035036205dc38f8395005a15a4052871707e6241c38680c502ca0b5c16d8019023e393c398804f0e36165403885a91e45031616e81bd1c9e17e438d81cf14a9023e2eb802d0b8a031400c814f014a023c38c86d10e0e1c5c110827b040600d41f989070e1a0ed40b28169037a1cbc23c871305461822101c5d7018a053c052802d0405023e2eb80c5029e0294014802d0b8a023c101c2031d2615ac1fcc019005a14fc1e584a10dd50f2e01687bf0f720ebc4cc4203805209b400c85d70a320b042fd84e50a7a271426e8da10951053e014846b03f213ec27e8e931cb635da047c26d070600640168569011e1ffc3fd87430dc20f2c112803501eb247c1fc408f8032034c01680f5011e1d2401a86e8811f09b40bb803b07320e8c13c822b014a0e0c2b48651082e023c00e80350c6e191485b874d0eae080c10585191afe1d82047c27901a61b4c37e86ef011e165c32f845301ce1be4222845501f335cc07c40f584f208ac052802d029e19441f98021003a1b5c3698165011e069407a43f38c6e25b40f1896a829f09e411588170e921ba404781b101eb24a432f8a31040603d2062c0d30bae00b42e28541018a053c22685bd02d2072c16d823d08f2060c05285cd07e6217c38f88170e921ba43ff8035011e197c1ae8a3087e717142eb854101a603140a7844d005a16f411e816908f2072c16d81830b9a13b439887010eb20fcc40781b11c4d13b62e285d7005a150406980c5029e11342de821f047a05a423c81cb05b6060c2e68651014a15a42ca84150c92198436885770e2e06c4087871b01ce1cac709873709ca178c27687328cc3007436986e1011e197c1ae8c7d146205f457d465f946a2bf40be8b1a86bb0824105835c8ca31c6437187450ff6023c34246498c8a18dc20a85950ad218b43688707072a0fe2322cc7d137605f44b74637937e27940be89708c5b08241058fb28b9b029401687bb0f9e1efc26f87b90e1e0ebc4c78991132a0794104868e889b00b42b487af0f261e5c38686d70e761654119801d072a0fe4226878a87f309fc0d8803500ea25bc1fc8970889b128425187b10f3211341418675006e3c320a7c0c50bae00b40a589070922030c0a783f309021d243748037006a212425187be87e71c043ac8037006a21d425187ce829f175c016814b0922241c06180c50b8a27ac4e3817d029e1b8c3a287bb006e128c40c414f8bae00b40a58491120e05144ed40c58bae00b42e2848b0c4e167448382190c3e030c4ed89eb138e053c0be862d07e612ec062868b0e621c642d3820b1e4d0fce4ed85c5102e1efc81c814107e616042e687d88c5b276c2e288270f9a40e40a083f30b021fbc2e6c2c120a9031620b84bb0d22173400880c48b3b00b424581690f261e5c38686d71f421eac00e859d13b627dc34882090b9a2c2a313c02d091605a42539005095615bc0c18f69014a0c8c11d814d0b3209b230cce5d0152159c086460f87760f721f7c41908aa0fba305c1ad03721b72235c4fb003200a4749846b06cd175e13683a1074e11cc2eb82d9024a15962b284aa88d713f427d8319014d05360a6846b0e8517ee28c858e8baf00a42eb84028bc71ccc82587068bbf027c06645d982423cdc75c8e408baf00a413684731096171c2eac06502423cdc75c85d18aba173e21883fe8b8f0af40cf45c59bd60ae4796821b0b8a11cc136884b0752067c03245c580523cec10d851f045a0ae410b8239046a029428e826d07fe396c6f485998b320f7a2e0c26705120a1405245bd82ca05a40e5848a8797005c010801d0f220f2c37045ad90361f5425c882e889714ec26340918e8a1eec40b881f0dc60e54048844b003a17722bdc4331f1515de383870f006a1b42299c53307ad15a6096812b0da113462cb84d11cd21a343708f230dc9159e14b83188acb07140dd80648ac715b4868453b8942071c6f885588a670c4c297ca470412296a296c193032231f2235c14d08d61c5a295c4ef03df241c36b81ef0e1913be2488999101e1e443ff87fd0c3e12044f58255137112160a6823b0f5e1e7c36b873b09de00d451d4323892200c438687910f2e3e8436b801d205d00a6014826c829b418c84d87268187) (q (ReplayFast.packedGroup 6 0x122c0b4832303de187c10c8a1b1332030c4f58a17138e276c11787ff101e378c20b862c81373ff401682db1f6901ae03584a1038e40f46708f8505aa0b6c146855901ae42bc04d40d7897e415204dc5590ab601f4030809b025e39d425e837e813701f407480291d2a08541b380ab04da033c1d384e1005a05342de81ef079502461f187770dde01443ef406b84da4014253829503063da40e182df034a0b6403e8e8b012201840bb8029070601ac127810b0136035c1a4836f079a08a436a86dd0dfa1b84093829f0a5a165c1e9422980fa0f8c09683cf053e014439f87d30fde1f7c13d822908e6182423f87d8879f01f42a087830ed21ddc2cb847307e6043c676876a879b0f3c09683cd0f061d9c3b485970a5a0a741e9c22904e23c021e7c6d501aa1b4a1e6c0d520890dbe3b686e500a21f5a1a4c4a7052a042c16c824f01223a2c18c8349143e2a6c54c82550e8e1b9401b883286933da40e182df0692061c0a881ed091e0f34559836708e6215a1a4c97f12fa261c12a904e86332a1c4bb81511509035e3b186d70f1a1e643d587910f2a1cec028827101aa113c01b8e8e813701f4030802f08e60c84192812f099214fc04d87630dae1e6c3ca873b00a603547ad409b899204bc03e80610052026c2a7858f0a3e056c22889df0632035c18fc3e30a5a1f7a06bc4c9025e035c28983d31451035e25a8f5b01ae1cfa18cc4c900c20bcc1f18acb1eb605d65748adf158a180c551409b899201f403080290aba215c74a82f301560f8c5358f5b15d22b7c5698aa3013628aa035d005094e0a540c18f6903860b7c03e8e8b012201840bb80290a823f1c0c7844b050a11cc42b817500d63b741928f3505e6057e1f18ae502be2aca179c8030a2627f461a406b88e60c14030825f063e07b40358e3105e60f8c40185a313e90bce1b7898482eb215c3b186d70f6a1eac0ba8e9a850b0184017848f0a7e08b4737821904a614b43e987d90dba007c8174253830e260a116c48f005e08b410c8721186908b624780610ec61b5c3c68fa1079d01ae4e48c2d183a292c551806b0b61063e03e85510a9e03ba0a7c091094d01f603e81210052173c03e8f3700fa3ae42ae41078afe041a048c2951f69023e29184cb0916215c0a7407d811e016402d85c504da0ea41d283ab00fa01e403d825105ee04bc0488857031e006422a8407045a09ac159855916fe13ec27c80a50493053457b422d805215b42b185590aae0a142378436831f122c291814f82d2094c3da87930f5e3e84286850a8123023c136807900fa0242083c5f918f90246047802904da0b041ff904d0862024416d8fb501270eac678409184d637c42b380ec811f171401485d7011e09b40488093020e0ffc20185230b020b048268e5b029e143c032839907ea00bc06885df05be0b6c02484e5030612b20a7c39d05e5041e04880290b8a176479b8e8681270244014826d0bae122c0f6839d09ba06fc2ea40918052023c13683830bae171400c8b7f1e66005c0c7802f124a024c27d80910242048c7d2804f15f20b5416c82bd0aba0e641b9837502ce3a5423c80ab021600cc49080c5020e1bf422987050dba182c259895f09a1041e0378e690b6a216c44b88730c8619fa062c6e11cd22032048c029011e175c492809309f62dfc0178f33003208b40558cc702c237c42e8408f8052023c048828f020e031400c814f09f609b47238559058217ec764821104d5041e14780a3021207e427f8318818b0244047828f018a0b5c10a81f6818b023c062822d0245031683a85d705f200b4048810702d207bc014826d018a0ff42c083f907460e74124812f069221321fcc21908150926014826d0bae00b40b481ef0b8a0e8c1ce812f07fa20a42c089db0692083c2d140c585f200a4136824902d217143cb879f11b203141d1839d025e1e643cd82eb07fa28044ff858106c62812124c1690c3e27dc4f78796820f352c6d840c582d21c343c987af1f4208cc31689da8123023c2eb85c50052024414b80c5045a0b0408386191cb635dc136802d087e0fe4124835d89160ba2083c08f018a08b41608091052e175c2e2802904da041c2cc808d06ba00641b3435d805a0fe4245859d120e0864817835d101d0fe627184e1090a09aa1aec02d09161674483861f143640bc4ed835d0ff5041e2b5809081eb13541d640c5811e02442eb802913f603d4054826d02460b042ae856b0405024604785d7005a00a418c809104da0314281801901ea15641608ec90bf61464108853d02ca271207ac2b30b823d92062c02904da0c6406282030aae156c16085c0818b041c1ef90bb05ed024601680290152141c0848f6505ba0b6c2ac816506ce14aa047c08f16420122047c5d70052023c0488e47018a07e4783826d01ea156c101c3bb1d2a0f641a682f681eb023c04880c504da175c016820301ea171427d8291092207dc16b811f07f216744838219140e4294061817d138d0fe61ce84db05e7083c03240918bae171405283f9012211ac0a68215005a115424582f3090b05a4124445580321152235c0a50bae09b4062859888ab406429f40c581ea05dc7524091814a023c2eb8029012209b41ce83a3025e0bdc74a83df018a140c2b68e4f209a1572062c02904da0e8c1ce812f1d2a13e42ad8557056635b42fd84bf00c9) (ReplayFast.packedGroup 6 0x11cc245848f0ad638c400c83671b42005c1368399070613ec1b0847900d600cc0da9035034219a42ae804f08360314490818f002a31f45f9817f17d9063e6118c0b02fe2ff2098c15f0052022c25080d702b611cc245848f0ad638c400c836700d6060414c8da1002e09b41cc838309f614a40a584790abe00cc0bb807d026204e40c781b5206a068402780c51242076c0e781dd08a6182441f41b58fde1b743ee860b20b63784165418f830a14b4030813b958e063455a413180fa04ec7af855d056201841c040fd826203f209dc26d06c201f420d855305860614334813b002a332c64884951a6d04ee63e8c49092e04ec2f8833682bf00a404584a101ae056c239848b091e15ac718801906ce01ac136818109f60d8423c803300fa057c027811506e603144908185206a157420d818f13ea39440f281cf197a3574688418f985a300c608817f839e35720afc07d03420b0c2a9828c827307942f7813882b701f403181a10122022c250815b10ae2b3c5518ac501ae11e4035803302ee15ac2528e6115d201247b081e50bfa031454980ff03f1056e04584a104da056c25283ac82b700a4045854f1ebe09b42a8807d00c6068404880d7094201ac01983250742057c16b8ecd02b5057e0148da1091a40141b3415b864a0c1423c801903da0cec2288e6905e5035e04584a100d600cc03e854101ae070c0b48167046e005c16b801905d208f4252830508e6018c7308f25099202440ad85230aa2153c136838308a20bcc4ef860b1e1e057c25a81fd0ece036c3eb415f8eee20d406d820682b71324758858f10ad035e0458295094201ac019802902fe06d40ad82d70ad6129429f8d7901ae11cc017821902be0ac415b81a1057e157475e804f018a24841fe902f07760cb417d81cf1cd220fa0afc02f04be0b5c29f821900fa0184142809704fa154415d852d06de0cb43ea81cf0fa5035e03e806304f60684017802b031e215c0af80d682b706d40bf808b094201f482a829f04f600bc33381b520aa022c250817f053e01f413d826d00d6012482a808b09420a54017802b031e00a419083ff02b6027c80283de82b700bc1c1812f0092215c182802b002e01f403080330a82396c1338ead1e7e03241358217034a056c22881270b2e0bcc16585b30b521b0c74d882f10263c8c42342f38dc20f442298aca831f00a42a7818f04da0e84024810907fe027c1df429f80fa0184239802f04da097c1cc829f05e6061c29686dd003e1f62179c2f700c209f4179882910b50bce23f848310c909f613e8252853f01f4030854f051b3d7c1c041b582fe022c14a84a100d601f401481b504ee3c9426484c71dea11cc2a7818f1b4600bc1cc83fd00920efc0848539013e086404b81ef04fb00344ed42778f66018a0dac4af02fe022c250806b006601f4014854105320b5c2c284c7098a15ac25282b1056e11cc29f855d0a4600bc10c826d07fa0e0c1dd82fb0c7206d411686cb0b521a3403a84d7003e216a116ce9b0af21e14286876a82ff022c250806b006601f438a86d70f5606e411681bb0ad612940bf8799095e2abc787868d009e3c946c68f21056235e4224422d8f560e5c0dc807d0ec615043c6805100e216cc36186af045a15442a787950f4e116406d8c82845b39bc74d87b4840b2ac4572818d158505fe04584a10f561b5c03e876300d600cc0bf856b040a1e3482a81a105ae013c031853f1cd211cc7d042058f561b5c0288e691e1e12d43cd8473005e11547d0408b80d600cc03e854104da022c1d18f7b073a0e9c02480630526136c27081a1045a081416b82e904523b2c13d87150f621e643d787970f3609dc2c98415085509ee03181a104be0c7c0c3865c84ef1d8c36b878d0f621e643ca81ab00a209dc8344205811601ac13683a300920a4c116807d073a018c7bd84db034213841d38033005215040c0820502ce3b2c13d82b50b06156c1fe8431051a1d8c36b878d0f621e643c881ab00a209f4834428d80c60684146427b80d63dec0b38ecb030201f403181a1025e00a42ab85590a760abc74a852304f60a3612f831f030e0c644bf898912fa307c4bd427b80d60124149807d08c108b613683a309c20e740978029003214f429f8519042a23b474a85568117022c03542298aae21ec2ac40d7891a08b423982f281172c84253406b80fa01ac25184a50116035c1368e7500c613243b98f248117035c045806b205208a2045c06b094a41746bd808b0ab508a603e8063034201ac2528667094600a424780eb003214fc29e82150a3213f4045855681d7023c11640cb87320dfa047c02f091a018418f80970f1a1eac25a879a811700a4035808b011e3e1416c858f0a3e17ec03e82931f6a06ec030895901a6070c0d284a30a82158421986671d7e08b4017848d00c2081c22883e3096a1e3404bc21904a5023e03584a50aae15842ac408b811601ac252866701ae08a40178ced0946123c03e854104da0d5c73a834f00c6068413d8ce105b20b7c12780cb01a603ac0468555011e215c12f809684f701f4014855b01d23a5405580cc845301ac25284a30052090c82e81c30ab2060c0b382d50bf6122a06bccf500d5022e0358667014a022c67a802c811701ac2528667094600a404580d700323684247853f0a7a085428c8557038f0eec1ff40d79bd2))) (q (q (ReplayFast.packedGroup 6 0x2dc0bac06701fa3d846a0416380fa019c0b780430f6e1d9c3ef87d502c61fcc38984630b2a02b44a9817b14e505be54b8a9b026a41ec537415b849601f403380871f3a00947b0815b153204d4694415b81120064012808700fa019c021813b0f6e1d9c3ef87d502c61fcc84c827908c6165412189530e2504ee07e81e5016d022e03e806700861f4c40187690ff61ee44078135024e0a9423181a70b2a320c2f386af0c0a1884140817b102206542a884b910250226012808701a601f403380431eea37c40e481cd0112022c05b813503ca203440187fb0f521e4209ac15b154502de09d8ae881171edc3b387df0faa1f4c3c687ef024e0a94231822104f24214357811881132a6c07e90990fa500960438f9d00fa019c06b807d00d602440438067004a092c0e780e903fa07e47b4828f09ea07dc07f823d026a0212012c07d00d602440438067008600943b387df0fae0a94131816f02c6022c044821f04423dd40fe408b8f6e09e404580b703f9058e02187b7034a06bc0d98df10f1a1fbc46d81631e8905be3ef8f9d06d60da46ac8ca681171edc048806704fe09e439f81fd03f23da427a908b01fe04d2044c07d0ece118c09380290a8235f43fc8b130aa2155428c90910fea1fac3f987d90b26110c1c384150c55009603e806b010e3e74021852d0546022c01287770eca069c0448763028231d41b28c6a8113010c03e8765012215040e48df1043e0064121823d0f0a1c2c0fe85950256106413c86211bb21b0c2d3822d0f122c4c2a885091d521e1a012c52d00fa01ac048808700ce010c02b87c3004a220c0b78df1003205d40ea808902d20ea424541d58032221c013802302c62134391847b015a2e9a0bac79b091a05042898c8482df14b404881c91ed21e6c0fe8141026e2fda012c3ab11b607342738df10032058c248879b004a050439180ad16bd022e0b7876c810f01f40458087215e02420b7c0571069021e03e80670086021c54d80fd15721edc0be8a251cc2035a043c08700fa019c021816f02ea07543db87670fbe1f5423181dd18fa082453a41dd854a049c1398255150e2a14497811903fe05e470b41d583aa09540c68a8683ab01f401483e1158e2a6454481e503aa12dc7b08777085a04bc06d8adb15820d0455d83c70765075663e8a991a7e062633c81411d0905d63eb8835096e23e40c68ac71a822a62045c08700fa019c021808b02ea062412981dd040605be5498ac515462ba412a81e503aa1ef43eb8d3902de351a101c203040e1f0c3ef881b02da073c63e8803028208f43cd425380fa019c0218acf01fa2a2c101876701b61fac2a784a883bb021c045817500fa019c02181dd0406081c3e187df0eee206c0b681cf1512200c06a81f7051e1d32103c6d9040e1e0c45c87cd104e1fbc0938463054a089c13981a702da0b4c63e85e90412046a103c4b50f6e1d9c3f987d504e606cc0938463054a089c0e782d312a61f4c2f4871303f2046404e80d50e7d080e41f87d7096a20d20eec04315262b145518ae904aa07943fe84a90ade07da0c4c8570a462a4c5678ac515663c5c575417580fa019c014852900320d9c2ac88570abe2a4c5678ac515462ba412a82068117021c03e8029012242440ba808b00320d9c29f82c3091e0724135408b80fa010c0438091212205d404581c90916059c11e81fd02d2008c033826d074a02040978bdb01ae003c1fd408b891601ac04880670262022c0fe84f51ed200c48454175808605d414884a882eb0b6c014808700fa0244848806b008607f40ba836704da156442b855d04060a5c0ee417585b60b7424581670262022e045808f8a5a062465c408b8fae42640e78c0e810f01f4021808b02ea023c255806704a601340438091007628945168a1f144628743018a2684a70a24129408f811601f4014826d074a0e841d18857056a17ec1339061011e0b7416d816682eb04bc19f855513d2215a045c08b070a022c03e806701ae05d467a809083fb1f4c40180570ed105d60ba8a92811701f4033804303fa12ac13e804d010e022a13ec4ab04a7042c124d0af0095081e69e81e509e6181a0fec043051612b20eec0ab019e0922045c091007628aa021c08b2122010a0e2c20b041a2d7a035c76b1036015c3ea404380d6022c0218157810209b206bcacb01fa1f7a021c06b0116010c7a980d700f209b206bc0d70341010e035808b00860bdc0e2807d03ba236c044815703b6123c1cf84c903fa1f643f7878d138211fc17a840d04f907f6296825f0f36015c3b141dd80fa06d608a826c82af010c17b803f038a236c044839f06a2132475881b50fb21f7c7fa81db0f1a123c12981571051076e0b48da10032122a0dac13902be05fc1868aa9031f063455d417f9556063455e415f90b612d4426413992fa06344bd413184323e8206bcf250ee6161425084c4818b1f643f984810f19022e035817700fa022c2af84a101ae031413b8131030a3c9415f8ea1056215ac1b084730aba123c245841b1abe052c294817f031e00540da815f192204e465641b599f204e4665418f98fa057c63b8139189105fe0bf801518fa057c5f9417f98462ff40afc49d1a6d04c626484c71dea11cc6d18e2507324012062c07d02be04c406281850a5a01840adca99031a2a5a062c1310052022c25080d702b6) (ReplayFast.packedGroup 6 0x7f40128c7d04120d9c12c8547151201ac75384cb0ff214b45e64367824200946598ac9179e036c3bb835b86ca0a7a1a6c1fd004a0d3412a825916ed0d360fe80251666095c59f41c1867e0484103834d14ea0bec440877f00a61be40e080570fd507060d081c11d3e3dca0e0cd8d204207f401281fb03823b440ce86171fb637940fb4357804a2eb412b8b70869b081c012843b06990d3e7968f20869b0cfc090820703fa009409988810e561dfc05688251e5a3a9c79088b709961fac02b84b91eb60954562433f840e0484178c2ed004a10f40fd82f110761dbc19d833f084e10945cd433f867e108c571811117490cfe570811117410cee01281fb087a20ec1768f4b0f5a10840088b388673009417e8bcb179d0bf684080251b590bc6012843d03fa0bc417e8259196632dc5bb8ac9084604443bf42fd85e20bb4012843d03fa2f4c5e78b3317922a24210820911021dfc41280571e5a4142178c2ed03fa009412a82571e950bb6012843d03fa07ec5dd8c7d107609547eb42c5a14208241d888dc83fb07f40c2833f06760b1419c82ed19ea0192176c33b067e0b1419c81fd030a03f44f484c8858b07f419d826d04b70b1484a80fc83fb0cec0fe8207870a04ba0fec02503f6096c19f820708720eec41b890d18c211cc419883105d607f2103c02503f6096c3eb833b069200940fd825b107220d418182f1060a0cec0978341040e2f4464885490bfe18c4176834c85e3096c01281fb106a0cec0978839067e081c41882fd17a232442a485ff0c620bc41de843885e30d041e182f1069b330c1a6826c869319a413643298a1a314a0bcc48b09221304044817900590c7e3ee87e305d61f6212dc025040e0a7c18f825b06510c7e012831e867f3d7c19dc207004a07ec17d833b19960cfc41d842717a10cfe012829e86770bec103802503f60ca47cc8b1d20190ca600a8bb6864741f4629431f98720c6600a829e85f7009421d4207804a081c62a42e98abe129a165c39b1b45064e1b9826c83230b2c0c98191187d0b2e556818d157d0b261d58064858b04bc161c37104d90abe31a864a853f0a7c6488f91178d0a7e14f828f04b6335214fcbd104ae2f9214bc05b00590a461d08326851f096412a8cae84f30b8c13c428d85ce09e2145ce3f09b23a2a144cfe1167d03ee33a85eb01f50a160be885282bb10642d385c90cb60574063427d8022290a13cc02508ed098e1e38d2c84c310246cb42538f1e1e3400042499946141a114c2d9045108ee79c822d886a03ba114c1c91e9d081e0088b868007000c0088fe48007000c538800712e9080e0088fd883ff00445b441fd9c9631120fcc3411ad5058e0fc8163155107e65ca818b0322317a0f4c7111dc107760968d7e80fb0e6c03e413b827604d206bc38101ad075624c8f0883a7070c0b341cd888a40ea0d3c3c30fb506561538adc83130b1416440278752009c801410785ea10344e040878652279a021c00f195500a62968106804b010c7528029080600942c08086821b09b40c781890219063e1ba81d304ed06261589072810f021c136417b8f6e09e43e94175805e045c0a6c07b01bd0436263808b873a132a043c0250086136c26a84c4810b127c2ab407d873e0e64045402584da021c16f82d7033e009411c823702f600a4718804300fa0d140f68115010a024c08684ab074e0e740f7809104f625e43c8813b0f19043624f83a1073203aa042c07d010e0b7c16b819f022a00a40128e31046e07b411c834505b63b3c0bd8043045215640528df704ce021474b83dd029a2c1c11d844c810f00a40128ecf1e5a0094014818904d60abc2ae808704da0ffc0bd804300520eec2188f790156042c7b88cec810f0624012826b055e15642ae82b702f600a4718804300fa15040438109021a10cc0ba8249095505d6333849f00820d6c245806102ce0df407540879a4a38c4307814d02ea199c24f82f90916059c7fe808682eb34940a6826d09560134049839d074e02440ba418999de00920bdc0291ed208d47ef8c7f03ee147c148855882f301740d0417583f200ec17b8a33146a28ec51c8a2f146e125c5268d470f721b843ff8743100219dc13f817905d641a427b415b8a5a28840c68a22811306f40b282d7033d00960448025008609b41ce84aa820f300c0c58bf681eb025c01740b784da0e742474097873e09b2045c39d01e902268148025808601f401281a100c6024c136408784762bfc09881e90f210096021807d00ce021c06980250112022c3db87670fbe1f5436e8127054a118c1c581b10232179c35785a900e200d439f80b7012e1f4c13c82210c4224f449b81e5126102de3ea87670e2605bc056817d14e5022e01280871f3a01f402185410116092c033817b0269022e0338135027602dc07e80d301d2056c045828f03ee08f404b8107085205d410480ad18fa05b43b2408b8ffa200c3b4808b0f71025e14784f4811300940438f9d01a601f403380430a82022407780e90836035c04b81890269025e84887d50fae073c3e981f91ed20a3c0fb823d1a96027400c8edd0f1a3d1404b41899ec204ec0ad81891fea34bc55641899ec206220b1c18f15a5056e3b587bb10362054045c46304e605b4130408980fa019c0438f9d004a034c12582630112087c00c815b011613d40b7816302f7)) (q (ReplayFast.packedGroup 6 0x1ac090810b0e3a1dbc0658815015a014c0d087d7085214b40c88b1480a7014c16180828197014c04182c3021600940fd834f0fae014c0c684731062020c065833d05ee20cc21c83bb02c60bac41b419183162dc20c6c06b00a600940fd812108e6042c41c80a110620c047e7410b804a0a7c009834c8143028438e40afa1420ec4394408380a60bec03580af07360e7c01680831b1607bc085802503f631f44f189b7163a275a085c053010602bc1cd839f05f601ac0fe802503f60d3c085820906322052057c37b00a5020e029808306f5028641c80af0edd020e02982fb00d607f4012839f0736048404180a115de042c4929027058a0bb2085c02d004a07ec1a6909701b71c74418801d0dc902860358053073e0e6c016839d05f600940fd807d0916076c0f78131059a425a041c053073a131c1c0406b8242020c03580a118fa00545e3406b80d60d2402940a180d6020c02980a101b6003408540db804a07ec04b836e8143020c02981fd004a07ec54a8a8704ae1f5c0c682c3152501ae0418053004a07ec17d80a100d61dbc41d87d7024e1164154819101b62a3c54a8119150e24bc20e86af031a0dec2398a8d07060e7c1ce88310c521b9441f8311061e387a06dc0a1004a07ec03580db00a5064601281fb00a601ac05080831512036e06d836e80d7020c0858ff7004a020c03540a181060094050829f002a042e0fe80251fae31f2050c1a1095e014c260802505f607ec41d883f0142042c1a08441071e036c3728ee10d22191c1a5815b80663a2a085c02503f6042c02940a1804a07ec029876f0142042e419810987320dea050c02503f6014c06d80a10dc9036e1cf837a814300940fd81a100a6130441f82fb107611041a08fcb108e0ab422c84af1b1a020c19d83bf08e620c432981e906120c5420a854317c6210c4228e8d1e163032041c05303fa00940fd808304aa028417d837b10760e7c1cd839910620bdc419812101b21d1c06d836f2042042404f83bf12ce20da06dc02503f6020c0fe82550142014c17d883b06f60e7c1ce883f07360e6417b88330242036c257876f08b203643a384410dca06e42cb812d070608c43de82930212042c04f8033077e20dc6e48bbf078a2a4206dc6e5004a06843eb836f02c6061c1a1842720ce2ada050c12103fa020c12a802503f6014c050826d073620c47af8c6110660dc417b86690fae058c1758837077620e4204839d107e0e7c372876f06de117c06d815b08f239a41a386a282b704d40fe802503f63cd477c82051b0a1ff418581e314d1036e418883f1086122c23d8204810707f401281fb18fa020c06d82fb05fa20ec12c800d1591036e04180a184da009421c8ef28107014c0fe802503f609b41ce839b07320bdc050841b087619a41b880db107e20c441987d702b6058c1758837010600a454c408383c60794041819116460f5465e4191892612cc2a6415b80a60dc43348399073e00940fd86e510661ff43eb8f9b0e8e0d4401b815b14ad036e63e802506310286029826d004a07ec77983bf024203640c880a101b6166c73a40db8ffa1da406d880a832307f401281fb1fa230245ff8427107502861df81fd004a07ec0f181e50106096441d8747084e027c58f4083804a2c9c1ea8cc080d707f412b828880a7081c02981fd004a01ac041825504b232cc5648365051d020e0358025040e014c0fe808304ae2a541ad8be68107081c029802506f901ae01282070876014c0fe888100d6020c176833904ae3fc2041c025040e10ec035888100a607f41df813304da020c5d98bcf152a2f0c0c587df03423634050832b098a2fbc5f581530f3502860128207087604cc0298ea706ce0d32041c0250a8e151444688891d4e166c81281cf100501ae440805301b604843bb4053840e009421d802503f604843b7883500d620ec1bf80a104da014c3eb8057010616242c6851905ae0b640c38331106641841d183a50742059c075418783222b7a041c26d0992422430983a3074e1e5408b818705ee20c4414898280a71dbc41a80250342363425f8ec1057e12bc41f85191ee6020c42181ed00a61b92050c06b004a07ec41d883502421dbc231884703820ab40d090211b1a0cfc2578815070a1b1c6b282f1019e0efc0468de50142027c2b887fd0e8e14d40e64385804a07ec41d81fd0afa359c2a18509041614344228bbb108630341df437f824204cc17840538f2a014c0c3847d1c3d0cfe0d090211b1a3b4426241c1804a07ec41a87d70996305402b8a9315be2bb458e8ac480d7081c01281fb067e01ac38e81c1040710ec41d41c1804a07ec090876f106a07043eb805704062b245448427157d080e01281fb106a04843b781c10fae015c20d813304060e1440a80ad06fe2c7453c4385804a07ec41a81210ede1f5c02b81331d4e132c60a8f5b163a2b7a101c8350fae015c0128a83156e02b40c6881520662bb20e0c41b004a07ec090876f069e205405681c106fe080c7f48b6486ff2ce45368365166d080e01281fb163a080c5ac41c1804a2db4599842716ed01ae19f8121040e07f401281c1069a01ac1a7836718fa082440d876b01b60df65e4835b15110d9e0fe802504aa095c5f38a95178608241ad881a80d707f4012806b04aa095c5f38a951786062c1ad87de80d70d3420d81330242) (ReplayFast.packedGroup 6 0x20c010839f005e000a041c0210106090c136839d073202b4055848b07e102ae1218399073a033c02980ab020203fc7de84aa815702ac27d8e74815b014c5ef81c71f15020e136839d07320e7c01681db095501763ec8713003a1b72010c05d030a008410d8f2d0a3a0364041823702ba0592041c0210436147479680d900d709b42488031073a0e7c09881ef0815008601080f500ba061405f826d0042100c085805d030a014c012837507320e7c1ff8115005a0474067858d07e2148c1cc805302c214c4135810100d63adc255406b80a6009407683bb1bce39d2010c403021601748158083004214641368375073a0e641cf8413091e07bc205805b196a123c2058185028201ac3cb8e6f0616281202dc8170f2611fc41340218806042c02e81850a4616f4248802100b604c4205405b804a016425e84e705b23c72010c10b0b7a1244041805d030a40ac0f7811b00b6049c01087970ec602b40ac909e804300841af80ad0ee1049e248871f0e6215fc386848118ba0c34634411b93161c62089c99f1395042e201801905ae01740c280250a4603160ad858c817f0164136407d80fa31f401290b504ae2d9405f8b1880fb2d4c4e880bf16110176012805d0fb201f408580830e2603143ea811b02d2044c16b8019047a04643f9848b0fa61f5c78e81cf0ff2148c194411b8fb2094c010826d073a1fbc247847f13b5044e012816505b20b740e482690dba1f5c00e90b513a1031610d8f2d0a3a355c3ec82530922031401089da821701743ec804f00a6034c00b811b052e1c4c3b384170226042c3ea4113854a02b40898bd88237005c02e804f00a6034c093826d0fae042c1ce8399073e1f543f787dd0dba00bc2cb81b9042604b479885b50b5202346b28f2301ee1f4c04e873e80fb005403e405d80fa005402e807d0236020c06581ef1f19032e0b481bd02f2028600c8164810733b40c7407d8196046c04180cb014206441bb805d00fa063c4ea808903dd064620d8c7d06c200946238c711fe63192050c05f00a6028407740cb81061f64065807d0faa063c3898b5713aa02b400e876700b61b720c7c02516fe0344136840305ae0dd47e040cb810631f401280cb024e1f5c1778c468197020c63e8025052e3a443898767188e2d5c6388bf114a202b40be85aa8107032c041811b0fae049c0aec297036904660128118824f013c02980d3004a09b40da839d07320e7c08e80e701c21fbc01786dd04d21fac39f83ed04863adc13783c08237014c02f805d005a00bc79881bd04da09dc0cf839d07320ac428a8e8a8197020c012807d04da0dd41ce8399073e100c17b811b1f9602242918b7f019607bc035411b804a1f5c3ec87d50dba42cc0358b7f003a1c4a08cc2d705b609a2050c02500be40c203ec21b19da1474136839d073e01f424581db03de0282085cf2d0436147406c809700590366676823904da01ec1ce8dc3005d020e0088082819700b43ea88170e321b8c044801d0f26123c4148a06814304c45034083804a2dec5b58257173101ae4f882091351019e3d587b509621e6a029c10b00a501661ce82c880a701ac029815b014200940fd806b0106130c41a80591072116c0338815095e014c027876f054a02e408d85e70c9a3b7c41890a904d9016601281fb00d6020c2618835097e20fc1c4859700b2019c40a8509095e014c02785191086089c050876f00c6049c23182a5212220c479384150d3e1aa430086af0ce60db408c832f083e080a050d04d010700940fd806b00a6063c3eb819b02460362033c0590a1201ac257805303fa00940fd80a1058e0b3c041884300ce3a9c79d88470ede063c23287d71ace066c36485a7042e1a7411c82350f2a1c743fe815d03ce3b4a033c0a100b201ac01281fb0a5214840338fcb097a1f5c0d6883e80cf016403585290a42161c0508053004a07ec065821700ce08dc25f8795036e20fa050c02503f60644423904d004a07ec02c8191108e01ac2c38217004a07ec3b780590322211c28d88430b2a3a9c41c850900d612bc029804f03fa087c11c8235046e1c7405087fd0f2a070415487d7098612fc41a883f0712119a0e0c45f024e046c2f286af0b9218840ef868283230164284806b095e014c0fe802503f616440c787d70336020c4218f3b0ede049c23282ad1ace1b2436185a7042e087c11c82350c421c743fe81e11da5020e0358053004a07ec0c787d70336020a0c7c06b00a606140ad405980d60164029815b84a209b202cc15b00a6017c02c8af8831b04cc28883ea82b700940fd815b108e3b0401281fb02b6211c02981151b45056e2b980d980d6014c0c7826c8197086c82682b90a42020e00c821680d700940fd806b0fae014c7a8884704da020c41a80cb07560ea403d883f011212c43ca848f04bd032e0418af900a5020e1368383004a07ec03587d71ea2211c2c88053009e064c239839f073a0e64278843b10621b9441f88330ede20ec09681b908820ab423280830e36056c6e4859f082a16cc42186af0032046406c8747081e2f7c41b4083825a105c00e84711b72084a035c06b00a6061479d81b480d706140298083036a048c13682c100d5020e01281fb028e2052035c02503f6211c0c2805300d610ec41d8bbd182a12cc41a839d107d01ae84a8373074a0192029c02503f6)))) (q (q (ReplayFast.packedGroup 6 0xb640b28fbf02cd008e001812f04da0eb403d802300ae131426482bf02e9015e24780030172058c02b8883109a1e6c23f808f0409015e05c848f012e027c3cb87630616015c05a409f8342000c05f877102be015c5598153013d02fe185847f016a015c3c140b98342123c00187df0fde1f643c6847f012f2b5404b8d0f06ca340a04bc36b06d233da01cc00300c60bdc13d8039012e058a05bc003030e02d409c816306c60c3442640b582fe2b5a01bc0030122018c13d8253214e05fc01b40ab8042000c15885c7077100860128020813f000c5518135153e2a741b187de813b191485a87bc812f1e7c3cb82eb0f3102560128c1880fb000c2d687bb145605f4562406b9c722aca02ec4c7062e0c3468181071cdd0146263848f0f2e13ac12f403b9bc201d201bc16304be00dc4c283170f2d00e617c87d904a60c7c17a403784be285467983e51a05008616c82dd04d100760fa8c7c800711cc02980d30042000c00e805d04860e4c035803700fa4174814803b10aa1bd4455886d0f920e4401c809501ce03943bd87532106113c0c4804f00a2043405a409584860e4c37a886d007216441c8812d113e115c2208fa3111e35c4067809f002e02342ee8752807741742938243072600ec417887910ca1c143e8838d081200e404a81330a65025602980d301ce03943c4876108be02e44958dd28077417429382430726014c04a8511031a039401d852f14a5025622e859100a6034c40b86e310321eec204838d025a00e46e98fa3016d01f6814800300ba090c03e8052806f000c02e824300a640a401b807d965e03fc0674037803a0084035852700060174121839305ee01f401b83c3077a0f5c04a80ab012e1ba437182eb0a220272055c3d7105e219418982eb199208245c640978a4e0f0c1de83d7034e025c0558830812f04b40d38391088e164422e86730d9a149c1e183bd07ae02ac40b8511032a025c12b820916e902ae22e85911daa18d41c8852705d602ac10e809c81572dfc862801708f20c7204ec0111719025600e802100d6149c1e183bd07ae069c001805d04860e4c012884910321bb44198879072a144409686ad10de09b421a81930cd21f741fb820904b500de03e801d004201ac2938003006e2064419886b10f214443088801039e0c8a01bc07d000601741218393003a014c06980370dd21c1437286f308120e342c8845d0c22033c04f86e1011a1b4c1388129089e03e201bc06b00060174121801d00a6034c096809d105e22744238611019e027c14d826d102602343b0839d039e08841388037089e22fc4968094813b01f400e802100d6149c001805d04860094055844f016e033c04e87470eba1d4404b859b039e1d0a04ec09d013e20dc40381cf012d02de40f8bdf0e8902ae03e845d0b2201ac001805d0486014c06980ab102e207c3d080cf013e359404680f70e8902ae03e845d072204b400e802100d6149c001805d0486014c28882a7019e09b41ce80ab106220fc41b840904c2027c6ba84af01d213c43eb40ab8486033c04b81cf0156027404f88068157090c067808d01a2005c1c880ab0c2235ec3e385dd0ea102ae22e859107221ffc3a1840904ea1ae204bc511064501f600e802100d6149c001805d04860e4c02980d30dea2084455886d107204b42c882a700fa223c30880cf04da2024046809f073a088413887531146113c04ac1b9208d01f637a8855072a21b417b805301a6069c22382eb00fa1f240e18d7b03063e1414a88090ea60254454407d8b2204b40128039036209cc52e8a4f14be15d4100406b80060174121801d0042009410d8f2d042e14840b382d5076a3c2c13685711ce90176001805d047201aa02ec05d000603d45bf405d803a00842938491043a09b41ce81310a1500760108003003a017416b806b84da2174068405d804a163402e8ec31cc501765bf817504d900766d1801d0006090c029839d0732033c02e82d9058203a428a8f85095501760018243019e00740128fcb0042014c10b8e630b1a094409280ab013e03a200ec0030486009415a8eb71e3a40041344003812e01f403580030042014c012802d0196059416c82dd1e5a09a400e8527016e16341288371024a08b200ec07d000600b40b282d9004a0b741348f2d039606940b484790b7a3684065806b0042162c02e801d09f612a202ec02d017e044c02e80db005a044c2b481cf04e203041d7816d18fa325464d88cd16cd0306432885510b612cc35940bf8ad21f5440b8719102a20bc3718827072a08ac14e82710966358a00ec02d0ff61ffc38b86e1003a044a03ec00304da006405f406b800601f4035826d017f0e741cf835c80d701f4010813300a610bc00185bd1ffa00b4245839f00d501f60018019076a09b41cc839f005a104a035c4d906f1000e03e8003017e01ac00c826d042e0adc08a40bf80fa000c029811d042e0064035407d812e01f205bcda30a4d01f605b81ef0006013c018802100a6009406080bf00c2047403e80c50a4d01f60f78569006200940898f390f261f5440b882f0e32187c0d4822f082e0e542c882ab00e616dc2dd85c905a6031c137808d04d220544e7824d194a01f205fc003006200840128fcb00be3ad429380af0226016c4d640ad8a4e3cdc0574021804209b2001c0310005020e0c5908e8043) (q (ReplayFast.packedGroup 6 0xe8c26483a500361b743f7801d002e0094092858d0122215c70f4021803a006c1368003004a00e401183a1074a00b4017824302ce0b6401081bd0fae019426481250b1a024442b8acf15da095c5624023804600cc00d8e8b0fb9008e019801b000600941a0812f004601ac2538e8b052a019426480d703060b640108f2d024a16343eb87d50122215c1ab82091565008e1a084aa803f068474f819c803b09b400f84db003e12bc13683830006014c01284c9098a3b04284801d02d2362c0de847900ae013c0b2801920c2122c1d490a90ad2008c019804901c600dc02184cf1e1e1a2c3688faf0e01010e36c826d0706000c397888311720fbc456403790e63c3c376402384da4184745401d8006007c26284c9057e09b400e83a508d2037a00ec01d00ae007c5bf80d1023208fc11c80cd011a000c2648d8d009e008c1af8037004a1314760852505be0b6c0218059000a030a02cc26d00a6009430e891b1cf23662021c0250066060c0028011013900de196861e80471b64136838300a6034c3d586d70f261e543c8812d03720a6c13881cf0c46043c79181eb0c3616a412e8071124e350c7bb401d8006007c26284c9057e09b400e8f57069e3c9401b80230e1a145c05e40378006132413684c5057e3c9428b81ee8047000c00f84c509920afc00e8f2504da145c01b401d84da000c011801d025e0e840f78036803b008c001826d003e084426484c5057e00740f783a1008600141af401d804609b401b83a100b20b4400e849d0c3e0d7c00e801b004a016c10490b51a51016e00d8025002242d4306405984da007c10880030992131415f8043891a00641358f59051500de001801f098a123c1af840b004a086401b892515de1cbc41380b3114500de012821908fe2494577871f102e02cc42a402384da007c0278003099212bc1c187ab0dae06e401180730b761a4426940238dae1eac13681ef07420744745401f84da000c029801f004600dc24783a90742010c0d08063023a014682a84aa8087000c136801f004600dc24783a903da015c00d80250f1a01944d8808710ae00a42c4892515de02440568974806f008c00f805708f209b404480370752020a01bc01b0fde000c02980d3004a023c36e8065024a16343b3809110ae37143fc4023803e1384136401f803609b4001816900460e9c1d583a305ee04bc01b87df0dba1e343ec8065003e20a404b403784da0eac00180530342083c08e8062804705a400d826d0006014c0128023006e097c12986d70f361eac0d080ab1ea2013c031811d0f2a1ed42e3905505420b7c796878b01a21e4c11882730e1a1e6411283a103ba07bc0e289f8806f05a400d8003004a00dc1298f5100cd00de011816904da000c012827b06be00a42e380ab1ea20b7c79680d1006e0e840f7840b0c3e04c402d853d0a7e082423689bb216a38a48638918806f000c01481a10aca171a014c00302d6215a011c169003609b400183a9074a04bc01180b8803709b4001818500360164032802380f2027a00dc18504da000c01280230c2603f4021805700ba021c01b802900fa0ea400d809102a23ae463e8c8d04ae014203ec057000601f40418091011e0492041c26d07560724050848a80fb09b424783ab03dd006e136800307520e84048812f024a023c00d4037806e0176011804300ae000c0c2826d0c260094296842900ba215c79b85890b1a0b5c16c82bb02ca02bc28c81ec80bb14b40218003030a09b40118613074e0e8c09782f7016d015e13680d116fe090c0f6404384da008c27080230182008c13683250916000c0c28613004a00b402188570a5a05fc2c4858d124a14c416a84f50276325a021c003030a09b4011861301fa00dc0488eb900a2010c1ab4051800620d402a86e48087002c01bc003030a09b4011861300a1008e0c28003006e00e42648022807309b41d383ab022e00b41218bee804703f401b818504da000c029802500460e841d2802d005e090c0b380cf05b23cb40e181250b1a38640488857026a10a4559820900f9008e01b826d008600e401183a90102026c04940438006061479b8857008601467dd84288087010c0c58fe2807702fc1364023806e09b401c83a905ee008a01cc003030a02442148013016900de0c2826d000605a404180c5006e00e41d4803b012209ec21487ab0f3612d47dd403b84da00e41d083a9030a020c01b80c50006049479b82d710ae034401d84aa807306140418037018a05a4136800300720e940f780d116fe0b5c09280ea8073000c0c28083006e03140b4812f05ee015c0b18f3700ba014201bc0c502d209b40298025074e0eac1d181ef05ee03445bf82d7023208e4092858d01de148c01b840100710316136800309b61322041c18504da000c062808709920e9c1d18082810f277400889ae81070bdc043808313aa003c4bd40c58a5a04e200dc01b0dad030613683a9091e122c0e4801902ca02fe040809f812601ae13683a5029d006e001801b0fbe1e344d88a0906ca283a00dc00300aa1c8c3cd801b13ba062c4f6403b8342000c01d802d02d2097c0f786d70f36094c02a898480770684001803b02d2097c36b879b04a60154035403b800609b41d0812f060a0e0c00b8345011e0b840e1816705b6046411b818308a20bcc01981b90076134a047c26d05ae) (ReplayFast.packedGroup 6 0x3be5b68c93193e02ec65840ed84aa310a075c3c3042a2c3a072c405161e0f5c44840df81be00e406f8011002a403a06fcc7d093a036e00d80c281b3004c63240bd817a31c206bc28d18cd034662a8c390a922eda048c091011d033e5da8b51017630ea066c00b01973d0455540c79c6a232c005c00f001503161bc839b003101ee062819f037601ec4a482911bf9031615b82bf1b26149a04fc2df037a027a061cfad18c9026634085c303c60f247b180990c5d030623a863105fd02fe636821518e1002e0058b56817b004c5b240358d0217cc6da862f06820c1401a40878022021c52140b983ae0ad477840b786ca0da467440b58b0e08ea059c0ff1b023662039c07306f502be1ac8f54812b079424d80948143126c050409584ae0252056c1f31d4502ae0f88de88143095c703409f80ee3e1a04ec2550846357202ec05d1c19026e0c98206812b05f471740919c0a051c733405985be067a003c011000e26d2006cf4d001a016203dc1bd045101d611e81d280d70e7c866405980162d0201cc011002a2d1c010c00300223b1401b808f013601ac01081530072016424e8011002a001c7b18a41165602444ff405983fe00e600a806b0136023c02b849d00f611d434081e50c7e00ec03a808f093a1a0401d817708ea18fc318807b03ca07640038039012201645054091893a1a0401d817700a601dc0488e19012900e624e803907f501d60bb849d14c200e601c80748043005400880211725026e00a806b010e015a04bce191f0d0256211801e81231274699868106823e0c01d407182fa0d0c6d54021802a008472b406f800e01ba010c06b012201c404380150042014c13e8b21011703fc7e1408987862472038c01500e101ee24e808280e301ac02b849d20260224739406b803600540384021802a00841468dec807717cc2d28942804309e400a8095011e007c03d802100d600ec3018cea8077127412a8423007634ec68684d91dd624fc77a406b893a136410a856b00d6129a010c255084600840458d3119d1022e01d8d311a0d008624e82551a6234ec68480830ad6008203dc095011e007c03d808b193a108c65681e5078e355426c869906820ba2045c423193a136410a856b011501ee03d8c9d084632ac24a8d5b195901ee2748423195612546a683c300f5025600a801b19ce023c00d801f01762e3a049c01b00e1024600a8056811f0054809408b87861682041c681010634fa044c1e31ec6051469f408782fa127434085ed0b4a050c4aa40838be6051409e407d923638dc6cc407b842a32b203acef11c5a408a039c58101163bd2038c011171d01be00889a280d70f0c0fc406787b202a202ec0151c35014e00a805280b7305c05d8b4680b315ac124405780222daa029c00d1e790146082804680870c0c7324039849600e201dc1e5078e353a01cc2150786348c6da8d270682251c0b940038006390a01bc0031bbd00060018000806b0d546fe402183b23b9a00fc021003d00a60ea8dfb1e91009624c83e90cf9008e1a18db4804300540088b36803f2ee40098b30803b05b40a4401b8006382200ccf890059000e001826d0706007400b801907420e8c1d2802d005e090c00d804f00ca018c0de81bf02ce12bc2628f6f08f200d200dc01d04da00641d083a5005e0e8c00f801b0006008416c81bd024a1fbc26486dd00520244787402184da00645908021003a0e841d2802d005e090c1d1801b0006059c135818308f2418414c8ea10952068427d87ef00521f4c0bd805680430074136801907420e94016802f04860b5416e902102ce11e402140198032000c01080230992131415f801d029a09b200cc0030042008c26484c5057e12bc097801f003a09b40298025075a0c141928321007205dc792804f00c63a2c0c0803700920064071803b00a2398c1ff8059077e0f0c02d81cf00ba1bbc37e87010df20cc46628cd71b66292202ec0530006008401184c9098a0afc01c8f2500c63a2c02480e3095e007c0278037003a005c136838300de3c3c2d98883115a180482c405b804a008401c8003004613242538053098a0afc79280631d16012407181810032014473183ff077e166c02784af003e203478786e080b3000c0108023099200e474584c5057e06040288f25009e12bc00f88271e1e1b8a028c01d04da08e434e83448077000c01080230992131415f8039094e0254792804f095e007c41f8f0f0dc9008e010801d04da000c01181a100f6018c15e80508047008400f801d002e006c13683830fde008c36e860b00ea16ec34884d30053006c3f7860b0dba000c3ef801f04da0e0c02980d3004a215c01490b10ece02443eb84631cf500e601084aa8047008401d801c8043007413684e10071007e1368021003e1384011401f803a09b40108325060e11e400b838300060e8c1d29061003e013c03280630b8e12bc2628035924a016470f86e90dde00d437a4059803a09b41928479002e0e0c001885b1106228c01acedf055e0c6a00fc26d0746007401083070006007c00e826d00420c941d2802d20c20e8c18384790066006c00180250fde1b74264804305320b540c187b7006a1cfc68087d302f6015c42b80290b122bbc0488f0b050a05ba02bc01b0dba04b4305801d002e09b41c180031c3e358c04882211bd61f52021c00304da))) (q (q (ReplayFast.packedGroup 6 0x13c030811d005e009410b803108da1604085403185ce10141eb86f7104606ac03682a3032e16ca012c2e705c60f6c012402f801e00ac030811d1c3206040648101215500ae172802b01fe0424024402b801e003417382e5005600bc15a8585016900be172802d807e131a015c00f001a0b9c1718031005600d41ed802d07360b2c789900a805b00bc121802c806b0e642518da3098d00ae172802a80630604590804a803300c401a80411b3200643d9800c804b0404012805b01c9010601a80d3001e0b9c17280330082018421a80e30a821d040238049094a03ec3fb4041806a003c00882e705c60b942f0804901fe0f6c21a80eb0fc900d6172802680630b94013800f001a00c403080350096010426382b5059600bc01682431d6d0106172803f873a0dea01ac2e500c20422018c0d305ca00cc03582b301ce038436f804700921fb43a0828707321114134837b009e00c426387f10aa23a3c14187f680633b64042400f86c200340c284c10062003c01a804f00ee066c01f9029011500fe00684af00220b9c17182e50066007c01f80450082093c0288266808b0b9c1728c73189202ec09f404185ce01046208c4b04aa1b9c78788408083037c17282e305ce00fc6c4863d0caa18cc02080cf18710106744809d18aa31ec628403f98b6316461d809d188900d600880cc80630b9415e806b00be3c94015d06506f5003e172800f004f02042dc400f801e00666c38018801f09dc006c00f001a0b941c080770189003e008800d05ca009c00780ca804f01dc6958063057a027c0cf400d8022009c03b802b001a0d8403182bd033e06ec70c8122801b004409f82e5001a00c406c400d80220034013802b00ee013c0648033002e018c37882bd033e085c0d281bd00a62074036879d08f2088c2fb85b680630b9c008802705ca00c4814808b086d00c606f800d00220b9c09f80270056424c0c280c905c6358400f8031066e1e0431e86410ba6169401a80f1020a0374125803f0aba0afc72f82cb1db2377403d403f81da034201acf930eaa03540c082b1107900c6211801318cd00ae03b82e705ca34ac030837907fe0e6404580f9209a3e9421b83d70aba2eec450402785ca032c1c0800f834200d43f0800f034631aa006c01105ca005c02c802b00fe01dc06580270062052c0b38479001a00d601a8c6506d231aa01ac36b06ca31d2006c00d006a0b941c080cb011a213c392803f06820e34175887d00822014115800f11a901060468033014601346bc84e909fe01d201fc869008236f4052403583420b941c080cb05c631640b180b70fc1009e172802b00ee0e0400882e70196003403f808100b202341718033002e0c14013832708f200fc01a83410082029405381d907860f6427480ad09fa13fc135848d0532133402280671b7606bc03a8cd101521cd4461875f025608bc2ca827f0c4902a60d082e70502152c3a0875b0e12055435286151f9901d63a7854b1115019e03380ca808b0b941c080cb001a0b8c3e280f71b5202da01fc177007e029405381d90786040a01ac02b00ee004473f82e705c6031a015c05905c600b4015803502ce0a44711403580b200b40158487006a023400882e705c60b940198017091201d4024804b01fe060425383d90ad610f402240758cce00b2022c2e705ca02e45dd88af11661cb437d81b9072e08cc6fa4035805600b4046801105ce0b8c1728033002e3df40538f79015200d4244850101de01142b5843d177622bc459872d112a1f2c37d81b3072e01d2077c2e705ca00cc802843d177621c445788b30e5a225437d838f037201d611984111bad00d603a803480cf31640b18c5f016e0cca02cc05901de019c08340ef85ae01dc08080612156048a033c2e705c609040778066820f0b5c00882e705c60b94083823d215602a421b83d9003e02240558bba820f055c01541039b4e3922077c2e3048a091c29b8f9681cb0b9c171850501c90226065813f023e3f5203ec3d70ef9016616b805880a70b8c03f81bb005e00d6148804a802300d4008805300b70b9c01281071a15009612282471f290046008907d05ce086c76280df05ce10140128b7b168e082c010882301e634fc5cc8d47049609640ec81e30caa007c03e8af2804b0fa401288230042385201ac0ef20fa037c029805b05ce03bc01c821b080a0b8c1728011020600945bd8b99168e2e245c7820b203600d44118af3011234fa012c2e507d2208c1058b7d004a2e1a081c2e71d8903be17382e501de040c086800d00ee34ac030811d042e11b4085858106f206047b8410d820603bc173802100a601dc6958061023a085c236810b8b1a0dd46d1410381de014c07cc2e700ee3dfc03080f9209a11b204bc2e705ca040c04b40ef821a03d404b801f01de023c12a810a812f0684087819d1e4a01fc0de8096821f0b9c15b858708d9043617382e500b600e4081c103021a043c08e822c821f01dc0cf81811c32027a086c2b107ce09a2081c2e705ca06640cd843504d6040c8298f9280b70b9c171801f011e03bc12a810b0042005402d8c2482170b94173843d03f6199441e40ef85ca007c17382e3007203bc7f781fb05ca0b9c21e8423107a03f414f4107847208dc7ca4101847e08f47ca40fd81be3ec207cc2b70572018207bcbf31b52316207ac0210019) (ReplayFast.packedGroup 5 0x1e0028007002202f407e801a8023108405085ff0c7e195c0218d52800f00ec01b8c44800b001401a800717e230f40be801118ae00541a18e01004e16bc6938018802b001c06d40118006001c0088c3d09d22fc46338015161a01046e04015800600440038279017a319c68d802906a6030a008c00717e209e405e8005006a30f400880951b81001e70d809300ae021c002c005002a00b4002802101220004003402d805a001201ac27d14a100b6000806e804700d4007401b8016007a00ac0011c2100364b7800d132100160028b568017002c01c801b188d002e00a8dcd002a006c011800b042a0f0c016828d1c66006a005c01b001600960018e328047006c13c8dca8037008c5f8401986c200f400c806900aa061400d402381ae036c61e827918ae150401280bf00820f0c586800d00462942012c27918ae07941e3807114a200345868001007e275200dc06501950036006804b04d9003600d800d05aa01341328515058200dc66c82d705aa000c0fb8046801b03fc022800d050e09a42bd80ff008a000c0bb800d04960a1c13480f500920d04061802508363e2a024c049008a03fc0008dfe8093011400180ff001a0a1c13480f5049605dc7c5841b0aa610cc0618025068201241d584a6804b009469a863b18723bbc620404d800610d405940458006013407f804504da02bc03c83d9009207c41cc867b00c9013600080ff2156013c7978b7f05b602ac134809b0099013e01b891b00060f62026c003086a3662025ce19074a39fa023c3d9123501160008df88017002c008404196ae078c00880410496095c63880bf1de20f0c20d83b70c9e19642df80b08083078c6a28a51000b001400089d4807f037c04c403b81be0302011c0df004500d606f803a8067037c041403181be4072017c0df1a5100b606f8d2c8057037c6a3402781be348a012c0df0669006606f8170802f037c07940119f3e31b2007c0df0d01002e06f82628003002c000400d824a03a2005c00d0022002a006c011019600340078d2b033601dc031801705ce016c10b846d0b02025c826401780220b9c09f840504360f5c4118013188e0834637400f804a006400f800f001a004400b80f90056364c013402b85ca085c15d802c804f0b9c1728d690a4e10f45dd85870111005e00c801f001e0034257801105ce00cc00b840504360f5c3f48027009e01dc018402785ce0f5c202813f01960444090877c804b006400f800f001a004417382d705b6099c09f8f7f0196047c0888025080a01f2012c2e705ca0094039843c804b0b9c1728fab0111006617280270032003c00684af00220b9c01980170056)) (q (ReplayFast.packedGroup 2 0x2602e8001000a000c0198147039e00ba003c00100ba008c0014005811e0006000805c8007405c00240018002001c00580bd01b600ac32a8be91cca0c0c002400180060002003c003000e00060008c40800f036c00f80fd0009000606d8005004a00140038009002603f400f8a3f006e0004006803113a5) (ReplayFast.packedGroup 0 0x17400280010006003c2fa80070066002409b801d002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27215 : (runProg 6 (evenMask 217) (s27215,get4 s27215 0) p27215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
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
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h69 h73 h75 h82 h83 h85 h89 h99 h108 h110 h111 h114 h115 h117 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s27215 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4434,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1369,Z6840,Z1369,Z1369⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R Z7506 u82 82) u85 85),(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,Z3525⟩,⟨⟨Z392,Z4630,Z392,Z392⟩,⟨(R u32 Z1534 32),(R Z7066 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2648,(R Z7616 u83 83),Z2648,Z2648⟩,Z3774⟩,⟨⟨Z703,Z5312,Z703,Z703⟩,⟨(R u3 Z1774 3),(R (R Z7206 u82 82) u99 99),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7781 u99 99),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4038⟩,⟨⟨(R u118 Z1141 118),(R Z6739 u99 99),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z2029 u99 99) u111 111),(R (R Z7349 u75 75) u89 89),(R (R Z2029 u99 99) u111 111),(R (R Z2029 u99 99) u111 111)⟩,Z3248,Z4236⟩⟩,⟨⟨⟨Z161,Z4490,Z161,Z161⟩,⟨(R u32 Z1414 32),(R Z6888 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2312,(R Z7529 u82 82),Z2312,Z2312⟩,Z3614⟩,⟨⟨Z501,Z4676,Z501,Z501⟩,⟨(R u32 Z1576 32),(R Z7089 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u118 Z2775 118),(R Z7645 u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3859⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R Z5973 u82 82),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨Z1857,(R Z7231 u85 85),Z1857,Z1857⟩,(R (R Z3046 u115 115) u121 121),Z4086⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z6766 u75 75) u83 83),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2067 112),(R Z7376 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3318,Z4288⟩⟩,⟨⟨⟨Z288,Z4540,Z288,Z288⟩,⟨(R u96 Z1452 96),(R Z6922 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2350 48),(R (R Z7571 u83 83) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3670⟩,⟨⟨Z586,Z4722,Z586,Z586⟩,⟨(R u96 Z1608 96),(R Z7111 u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2823,(R Z7686 u85 85),Z2823,Z2823⟩,Z3879⟩,⟨⟨Z941,(R (R Z6243 u75 75) u83 83),Z941,Z941⟩,⟨Z1924,(R (R (R Z7307 u75 75) u82 82) u83 83),Z1924,Z1924⟩,Z3105,Z4136⟩,⟨⟨(R u96 Z1236 96),(R Z6796 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7421 u83 83),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3418,Z4334⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4582,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1490,(R Z7006 u99 99),Z1490,Z1490⟩,⟨(R u48 Z2409 48),(R Z7594 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3719⟩,⟨⟨Z647,Z5066,Z647,Z647⟩,⟨(R u96 Z1658 96),Z7151,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2878 118),(R Z7720 u89 89),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3998⟩,⟨⟨Z1034,(R Z6525 u89 89),Z1034,Z1034⟩,⟨Z1977,(R (R Z7329 u75 75) u83 83),Z1977,Z1977⟩,(R Z3179 u54 54),Z4186⟩,⟨⟨Z1314,(R Z6816 u83 83),Z1314,Z1314⟩,⟨Z2189,(R Z7454 u99 99),Z2189,Z2189⟩,Z3460,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4446,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1374,(R Z6852 u99 99),Z1374,Z1374⟩,⟨(R u48 Z2247 48),(R (R Z7511 u82 82) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3555⟩,⟨⟨Z404,Z4642,Z404,Z404⟩,⟨(R u96 Z1548 96),(R Z7070 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2674,(R Z7627 u83 83),Z2674,Z2674⟩,Z3827⟩,⟨⟨(R Z720 u110 110),Z5530,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1820,(R (R Z7216 u83 83) u89 89),Z1820,Z1820⟩,⟨Z2999,(R Z7792 u99 99),Z2999,Z2999⟩,Z4052⟩,⟨⟨Z1151,Z6746,Z1151,Z1151⟩,⟨(R u48 Z2038 48),(R (R Z7353 u75 75) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3258 u111 111),Z4250⟩⟩,⟨⟨⟨Z187,Z4500,Z187,Z187⟩,⟨(R u32 Z1424 32),Z6895,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2318,(R (R Z7536 u82 82) u99 99),Z2318,Z2318⟩,Z3618⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4686,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1580 32),(R Z7097 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z7653 u85 85) u99 99),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3863⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6035,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z7242 u89 89),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,Z3052,Z4098⟩,⟨⟨(R u32 Z1206 32),(R (R Z6770 u75 75) u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),(R Z7386 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3335,Z4296⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4554,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1463,(R (R Z6948 u82 82) u89 89),Z1463,Z1463⟩,⟨(R u48 Z2360 48),(R (R Z7580 u83 83) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3680⟩,⟨⟨Z605,Z4734,Z605,Z605⟩,⟨(R u32 Z1633 32),(R Z7117 u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7695 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3883⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6260 u75 75) u99 99),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1948 u54 54),(R (R Z7313 u75 75) u82 82),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z3128 u57 57),Z4150⟩,⟨⟨(R u96 Z1244 96),(R Z6802 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2145,(R Z7426 u85 85),Z2145,Z2145⟩,Z3434,Z4346⟩⟩,⟨⟨⟨Z353,Z4592,Z353,Z353⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7044 u99 99),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2457 48),(R (R Z7599 u83 83) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3756⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5131,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1712,Z7167,Z1712,Z1712⟩,⟨Z2946,(R Z7737 u99 99),Z2946,Z2946⟩,Z4010⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z6665,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1993,(R (R Z7333 u75 75) u85 85),Z1993,Z1993⟩,(R Z3184 u54 54),Z4202⟩,⟨⟨Z1327,(R (R Z6820 u85 85) u99 99),Z1327,Z1327⟩,⟨Z2203,Z7473,Z2203,Z2203⟩,Z3465,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4462,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1380,Z6860,Z1380,Z1380⟩,⟨(R u48 Z2254 48),(R (R Z7518 u82 82) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3561⟩,⟨⟨Z472,Z4652,Z472,Z472⟩,⟨(R u96 Z1558 96),Z7075,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R (R Z7634 u85 85) u89 89) u99 99),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3831⟩,⟨⟨Z735,Z5685,Z735,Z735⟩,⟨Z1827,(R Z7221 u83 83),Z1827,Z1827⟩,⟨Z3018,Z7812,Z3018,Z3018⟩,Z4064⟩,⟨⟨Z1164,(R Z6751 u83 83),Z1164,Z1164⟩,⟨(R u48 Z2045 48),(R (R Z7363 u75 75) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4262⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4514,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),(R Z6904 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2340,(R Z7549 u82 82),Z2340,Z2340⟩,Z3639⟩,⟨⟨(R u3 Z520 3),Z4698,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1600 96),(R Z7101 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2795,(R Z7660 u85 85),Z2795,Z2795⟩,Z3869⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6115 u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1873,(R (R Z7294 u75 75) u83 83),Z1873,Z1873⟩,Z3080,Z4110⟩,⟨⟨(R u32 Z1215 32),(R Z6776 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,(R Z7409 u82 82),Z2084,Z2084⟩,Z3380,Z4306⟩⟩,⟨⟨⟨Z308,Z4562,Z308,Z308⟩,⟨Z1477,(R (R Z6962 u83 83) u99 99),Z1477,Z1477⟩,⟨(R u48 Z2364 48),(R (R Z7585 u83 83) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3699⟩,⟨⟨(R (R Z616 u75 75) u108 108),Z4782,(R (R Z616 u75 75) u108 108),(R (R Z616 u75 75) u108 108)⟩,⟨(R u32 Z1639 32),(R Z7126 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2862 u54 54),(R (R Z7701 u89 89) u99 99),(R Z2862 u54 54),(R Z2862 u54 54)⟩,Z3974⟩,⟨⟨Z992,(R (R Z6405 u83 83) u89 89),Z992,Z992⟩,⟨Z1954,(R (R (R Z7320 u75 75) u83 83) u85 85),Z1954,Z1954⟩,Z3135,Z4162⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z6807 u83 83) u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2162,(R (R Z7435 u89 89) u99 99),Z2162,Z2162⟩,Z3445,Z4366⟩⟩,⟨⟨⟨Z377,Z4604,Z377,Z377⟩,⟨(R u32 Z1520 32),(R (R Z7055 u75 75) u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2471 48),(R (R Z7604 u83 83) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3761⟩,⟨⟨Z671,Z5233,Z671,Z671⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7176 u75 75) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2965,Z7753,Z2965,Z2965⟩,Z4020⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6720 u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2006,(R (R Z7339 u75 75) u85 85),Z2006,Z2006⟩,(R Z3207 u110 110),Z4214⟩,⟨⟨Z1349,(R (R Z6830 u89 89) u99 99),Z1349,Z1349⟩,⟨Z2207,(R (R (R Z7492 u82 82) u83 83) u99 99),Z2207,Z2207⟩,Z3495,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z4478,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R (R Z1408 u83 83) u89 89),Z6872,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2261 48),(R Z7524 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3575⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4660,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1572,(R (R Z7083 u82 82) u85 85),Z1572,Z1572⟩,⟨(R u49 Z2698 49),(R (R Z7640 u85 85) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3848⟩,⟨⟨Z748,Z5709,Z748,Z748⟩,⟨Z1840,(R Z7226 u83 83),Z1840,Z1840⟩,⟨Z3031,Z7838,Z3031,Z3031⟩,Z4074⟩,⟨⟨Z1184,Z6761,Z1184,Z1184⟩,⟨(R u112 Z2058 112),(R (R Z7369 u75 75) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u112 (R u96 Z3300 96) 112),Z4278⟩⟩,⟨⟨⟨Z263,Z4530,Z263,Z263⟩,⟨(R u96 Z1445 96),Z6913,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R (R Z7567 u83 83) u85 85) u89 89),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3660⟩,⟨⟨Z531,Z4710,Z531,Z531⟩,⟨(R u96 Z1604 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2807,(R Z7674 u85 85),Z2807,Z2807⟩,Z3875⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6153,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1899,(R Z7299 u75 75),Z1899,Z1899⟩,(R Z3099 u108 108),Z4122⟩,⟨⟨(R u32 Z1221 32),Z6787,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7414 u83 83) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3395,Z4318⟩⟩,⟨⟨⟨Z334,Z4570,Z334,Z334⟩,⟨Z1485,(R Z6989 u89 89),Z1485,Z1485⟩,⟨(R u48 Z2405 48),(R Z7589 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3706⟩,⟨⟨Z628,Z4945,Z628,Z628⟩,⟨(R u96 Z1645 96),(R Z7143 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u118 Z2867 118),(R Z7708 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3988⟩,⟨⟨Z1001,(R (R Z6416 u83 83) u99 99),Z1001,Z1001⟩,⟨Z1963,(R (R Z7324 u75 75) u83 83),Z1963,Z1963⟩,(R (R Z3153 u117 117) u121 121),Z4178⟩,⟨⟨Z1307,(R Z6811 u83 83),Z1307,Z1307⟩,⟨(R (R Z2183 u108 108) u110 110),Z7445,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3451,Z4382⟩⟩,⟨⟨⟨Z383,Z4618,Z383,Z383⟩,⟨(R u32 Z1530 32),(R Z7060 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2628,(R Z7610 u83 83),Z2628,Z2628⟩,Z3765⟩,⟨⟨Z694,Z5271,Z694,Z694⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7186 u75 75),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2984,(R Z7773 u99 99),Z2984,Z2984⟩,Z4030⟩,⟨⟨Z1096,(R Z6734 u82 82),Z1096,Z1096⟩,⟨(R (R Z2024 u99 99) u111 111),(R (R Z7343 u75 75) u89 89),(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,Z3233,Z4226⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R Z6835 u89 89),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2212,(R (R Z7499 u82 82) u83 83),Z2212,Z2212⟩,Z3515,Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4438,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1371,Z6842,Z1371,Z1371⟩,⟨(R (R (R (R Z2240 u75 75) u99 99) u108 108) u111 111),(R (R Z7508 u82 82) u85 85),(R (R (R (R Z2240 u75 75) u99 99) u108 108) u111 111),(R (R (R (R Z2240 u75 75) u99 99) u108 108) u111 111)⟩,Z3536⟩,⟨⟨Z398,Z4634,Z398,Z398⟩,⟨(R u32 Z1535 32),(R Z7067 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2671,(R Z7617 u83 83),Z2671,Z2671⟩,Z3823⟩,⟨⟨Z705,Z5361,Z705,Z705⟩,⟨(R u3 Z1783 3),(R Z7208 u82 82),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7783 u99 99),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4042⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6742,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2030,(R (R Z7350 u75 75) u89 89),Z2030,Z2030⟩,Z3250,Z4238⟩⟩,⟨⟨⟨Z184,Z4492,Z184,Z184⟩,⟨(R u32 Z1418 32),(R Z6889 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2313,(R (R Z7531 u82 82) u99 99),Z2313,Z2313⟩,Z3615⟩,⟨⟨Z504,Z4678,Z504,Z504⟩,⟨(R u32 Z1577 32),(R Z7091 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u118 Z2776 118),(R Z7648 u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3860⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R Z5977 u83 83),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨Z1860,(R Z7234 u85 85),Z1860,Z1860⟩,(R (R Z3047 u115 115) u121 121),Z4090⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z6767 u75 75) u85 85),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2070 112),(R Z7381 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3322,Z4290⟩⟩,⟨⟨⟨Z289,Z4542,Z289,Z289⟩,⟨(R u96 Z1456 96),(R (R Z6923 u75 75) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),(R (R Z7577 u83 83) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3672⟩,⟨⟨Z588,Z4724,Z588,Z588⟩,⟨Z1624,(R Z7112 u85 85),Z1624,Z1624⟩,⟨Z2833,(R (R Z7688 u89 89) u99 99),Z2833,Z2833⟩,Z3880⟩,⟨⟨(R u3 Z942 3),(R (R Z6244 u75 75) u83 83),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1931,(R (R (R Z7308 u75 75) u82 82) u85 85),Z1931,Z1931⟩,Z3108,Z4138⟩,⟨⟨(R u96 Z1238 96),(R (R Z6797 u82 82) u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R Z7422 u83 83),Z2136,Z2136⟩,Z3420,Z4338⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4584,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1502,Z7020,Z1502,Z1502⟩,⟨(R u48 Z2410 48),(R Z7595 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3733⟩,⟨⟨Z648,Z5071,Z648,Z648⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7157,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 Z2882 118),(R Z7721 u89 89),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z4002⟩,⟨⟨Z1035,(R Z6577 u99 99),Z1035,Z1035⟩,⟨Z1989,(R (R Z7330 u75 75) u83 83),Z1989,Z1989⟩,(R Z3180 u54 54),Z4190⟩,⟨⟨Z1315,(R Z6817 u83 83),Z1315,Z1315⟩,⟨Z2197,(R Z7455 u99 99),Z2197,Z2197⟩,Z3462,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4450,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1375,(R Z6853 u99 99),Z1375,Z1375⟩,⟨(R u48 Z2248 48),(R (R (R Z7513 u82 82) u89 89) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3557⟩,⟨⟨Z405,Z4644,Z405,Z405⟩,⟨(R u96 Z1549 96),(R Z7071 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7628 u83 83),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3828⟩,⟨⟨(R Z721 u110 110),Z5571,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1821,(R Z7217 u83 83),Z1821,Z1821⟩,⟨Z3005,(R Z7793 u99 99),Z3005,Z3005⟩,Z4054⟩,⟨⟨Z1160,(R Z6748 u75 75),Z1160,Z1160⟩,⟨(R u48 Z2039 48),(R Z7356 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3260 u111 111),Z4254⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4502,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),Z6897,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2319,(R (R Z7537 u82 82) u99 99),Z2319,Z2319⟩,Z3619⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4690,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1581 32),(R (R Z7098 u83 83) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7656 u85 85) u99 99),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3864⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6039 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z7248 u99 99),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z3075,Z4102⟩,⟨⟨(R u32 Z1209 32),(R Z6771 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),(R Z7392 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3337,Z4298⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4556,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1466,(R Z6955 u82 82),Z1466,Z1466⟩,⟨(R u48 Z2361 48),(R (R Z7581 u83 83) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3683⟩,⟨⟨(R Z612 u75 75),Z4737,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1634 32),(R (R Z7119 u89 89) u99 99),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7697 u89 89) u99 99),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3884⟩,⟨⟨Z989,(R Z6269 u75 75),Z989,Z989⟩,⟨(R Z1950 u54 54),(R (R Z7314 u75 75) u82 82),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z3130 u57 57),Z4154⟩,⟨⟨(R u96 Z1245 96),(R Z6803 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2146,(R Z7427 u85 85),Z2146,Z2146⟩,Z3436,Z4352⟩⟩,⟨⟨⟨Z354,Z4594,Z354,Z354⟩,⟨(R (R Z1517 u85 85) u89 89),Z7049,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2458 48),(R (R Z7601 u83 83) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3758⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5136,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1723,Z7168,Z1723,Z1723⟩,⟨Z2958,(R Z7738 u99 99),Z2958,Z2958⟩,Z4012⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z6714,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1996,(R (R (R Z7334 u75 75) u85 85) u99 99),Z1996,Z1996⟩,(R u118 Z3189 118),Z4206⟩,⟨⟨Z1328,(R Z6823 u85 85),Z1328,Z1328⟩,⟨Z2204,Z7478,Z2204,Z2204⟩,Z3467,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4466,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1383,Z6863,Z1383,Z1383⟩,⟨(R u48 Z2255 48),(R (R Z7520 u82 82) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3564⟩,⟨⟨Z475,Z4654,Z475,Z475⟩,⟨(R u96 Z1559 96),Z7078,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u49 Z2692 49),(R (R Z7635 u85 85) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3832⟩,⟨⟨Z745,Z5691,Z745,Z745⟩,⟨Z1828,(R Z7223 u83 83),Z1828,Z1828⟩,⟨(R (R Z3020 u51 51) u57 57),Z7813,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4066⟩,⟨⟨Z1167,(R Z6752 u85 85),Z1167,Z1167⟩,⟨(R u48 Z2047 48),(R (R Z7364 u75 75) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4266⟩⟩,⟨⟨⟨Z247,Z4518,Z247,Z247⟩,⟨(R u32 Z1432 32),(R Z6905 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2341,(R Z7550 u82 82),Z2341,Z2341⟩,Z3641⟩,⟨⟨Z522,Z4700,Z522,Z522⟩,⟨(R u96 Z1601 96),(R Z7103 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2796,(R Z7666 u85 85),Z2796,Z2796⟩,Z3872⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6119 u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7295 u75 75) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3082,Z4114⟩,⟨⟨(R u32 Z1216 32),(R Z6777 u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7410 u82 82),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3392,Z4308⟩⟩,⟨⟨⟨Z309,Z4564,Z309,Z309⟩,⟨Z1478,(R Z6969 u83 83),Z1478,Z1478⟩,⟨(R u48 Z2402 48),(R (R Z7586 u83 83) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3701⟩,⟨⟨Z618,Z4847,Z618,Z618⟩,⟨(R u32 Z1642 32),Z7133,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2864 u54 54),(R (R Z7703 u89 89) u99 99),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3978⟩,⟨⟨Z993,(R (R Z6413 u83 83) u99 99),Z993,Z993⟩,⟨(R u118 Z1956 118),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3141,Z4166⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6808 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2170,(R Z7437 u89 89),Z2170,Z2170⟩,Z3446,Z4370⟩⟩,⟨⟨⟨Z378,Z4606,Z378,Z378⟩,⟨(R u32 Z1521 32),(R (R Z7056 u75 75) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R (R (R Z2487 u108 108) u110 110) u111 111) 112),(R Z7605 u83 83),(R u112 (R (R (R Z2487 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2487 u108 108) u110 110) u111 111) 112)⟩,Z3762⟩,⟨⟨Z676,Z5248,Z676,Z676⟩,⟨Z1749,(R (R Z7179 u75 75) u99 99),Z1749,Z1749⟩,⟨(R (R Z2968 u50 50) u57 57),Z7755,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4022⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6725,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2007,(R (R Z7340 u75 75) u85 85),Z2007,Z2007⟩,Z3211,Z4216⟩,⟨⟨Z1352,(R Z6831 u89 89),Z1352,Z1352⟩,⟨Z2208,(R (R Z7493 u82 82) u83 83),Z2208,Z2208⟩,Z3496,Z4410⟩⟩⟩,⟨⟨⟨⟨Z158,Z4482,Z158,Z158⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z6878,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2295,(R Z7525 u82 82),Z2295,Z2295⟩,Z3591⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4666,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),(R (R Z7084 u82 82) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u49 Z2699 49),(R (R Z7641 u85 85) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3852⟩,⟨⟨Z749,Z5713,Z749,Z749⟩,⟨Z1843,(R (R Z7227 u85 85) u89 89),Z1843,Z1843⟩,Z3032,Z4078⟩,⟨⟨Z1194,Z6762,Z1194,Z1194⟩,⟨(R u112 Z2061 112),(R Z7370 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u112 (R u96 Z3306 96) 112),Z4282⟩⟩,⟨⟨⟨Z267,Z4534,Z267,Z267⟩,⟨(R u96 Z1446 96),Z6914,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7568 u83 83) u85 85),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3665⟩,⟨⟨(R u3 Z532 3),Z4714,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1605 96),(R Z7108 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2810 u51 51),(R Z7676 u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3876⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6155,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7303 u75 75),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R Z3101 u108 108),Z4126⟩,⟨⟨(R u96 Z1229 96),(R (R Z6793 u82 82) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,(R Z7415 u83 83),Z2110,Z2110⟩,Z3397,Z4322⟩⟩,⟨⟨⟨Z335,Z4574,Z335,Z335⟩,⟨Z1486,(R Z6990 u89 89),Z1486,Z1486⟩,⟨(R u48 Z2406 48),(R Z7590 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3708⟩,⟨⟨Z634,Z4971,Z634,Z634⟩,⟨(R u96 Z1648 96),Z7145,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u118 Z2869 118),(R Z7710 u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3990⟩,⟨⟨Z1005,(R Z6425 u83 83),Z1005,Z1005⟩,⟨(R u118 Z1966 118),(R (R Z7325 u75 75) u83 83),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R (R Z3156 u117 117) u121 121),Z4180⟩,⟨⟨Z1309,(R Z6812 u83 83),Z1309,Z1309⟩,⟨(R (R Z2184 u108 108) u110 110),Z7446,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3452,Z4384⟩⟩,⟨⟨⟨Z386,Z4622,Z386,Z386⟩,⟨(R u32 Z1531 32),(R Z7061 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2645,(R Z7611 u83 83),Z2645,Z2645⟩,Z3769⟩,⟨⟨Z695,Z5275,Z695,Z695⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7202 u82 82) u83 83),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2985,(R Z7775 u99 99),Z2985,Z2985⟩,Z4032⟩,⟨⟨Z1100,(R Z6735 u83 83),Z1100,Z1100⟩,⟨(R (R Z2025 u99 99) u111 111),(R (R (R Z7344 u75 75) u89 89) u99 99),(R (R Z2025 u99 99) u111 111),(R (R Z2025 u99 99) u111 111)⟩,Z3234,Z4230⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R Z6836 u89 89),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2214,(R (R (R Z7501 u82 82) u85 85) u89 89),Z2214,Z2214⟩,Z3521,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4440,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1372,Z6844,Z1372,Z1372⟩,⟨(R (R (R Z2241 u75 75) u99 99) u111 111),(R (R Z7509 u82 82) u85 85),(R (R (R Z2241 u75 75) u99 99) u111 111),(R (R (R Z2241 u75 75) u99 99) u111 111)⟩,Z3540⟩,⟨⟨Z400,Z4636,Z400,Z400⟩,⟨(R u96 Z1546 96),(R Z7068 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2672,(R Z7619 u83 83),Z2672,Z2672⟩,Z3824⟩,⟨⟨Z714,Z5402,Z714,Z714⟩,⟨Z1818,(R Z7209 u82 82),Z1818,Z1818⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7785 u99 99),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4046⟩,⟨⟨Z1148,Z6744,Z1148,Z1148⟩,⟨(R u48 Z2032 48),(R (R Z7351 u75 75) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3252,Z4242⟩⟩,⟨⟨⟨Z185,Z4494,Z185,Z185⟩,⟨(R u32 Z1419 32),(R Z6890 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2314,(R (R Z7532 u82 82) u99 99),Z2314,Z2314⟩,Z3616⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4680,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1578 32),(R Z7093 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u118 Z2780 118),(R Z7649 u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3861⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R Z5979 u83 83),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨Z1863,(R Z7235 u85 85),Z1863,Z1863⟩,(R (R Z3049 u115 115) u121 121),Z4092⟩,⟨⟨Z1201,(R (R Z6768 u75 75) u89 89),Z1201,Z1201⟩,⟨(R u112 Z2071 112),(R Z7382 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3328,Z4292⟩⟩,⟨⟨⟨Z293,Z4546,Z293,Z293⟩,⟨(R u96 Z1457 96),(R Z6925 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2352 48),(R (R Z7578 u83 83) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3675⟩,⟨⟨Z590,Z4726,Z590,Z590⟩,⟨(R u32 Z1627 32),(R Z7114 u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7689 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3881⟩,⟨⟨(R u3 Z944 3),(R (R Z6245 u75 75) u85 85),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1933,(R (R (R Z7309 u75 75) u82 82) u89 89),Z1933,Z1933⟩,Z3115,Z4142⟩,⟨⟨(R u96 Z1241 96),(R Z6798 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2138,(R (R Z7423 u85 85) u89 89),Z2138,Z2138⟩,Z3432,Z4340⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4586,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1508,Z7023,Z1508,Z1508⟩,⟨(R u48 Z2411 48),(R (R Z7597 u83 83) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3735⟩,⟨⟨Z654,Z5072,Z654,Z654⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7159,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2885,(R Z7730 u89 89),Z2885,Z2885⟩,Z4006⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z6585 u99 99),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1990,(R (R Z7331 u75 75) u83 83),Z1990,Z1990⟩,Z3181,Z4194⟩,⟨⟨Z1316,(R (R Z6818 u85 85) u89 89),Z1316,Z1316⟩,⟨Z2198,(R Z7460 u99 99),Z2198,Z2198⟩,Z3463,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4454,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1376,Z6857,Z1376,Z1376⟩,⟨(R u48 Z2249 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3559⟩,⟨⟨Z459,Z4646,Z459,Z459⟩,⟨(R u96 Z1556 96),(R Z7073 u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7629 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3829⟩,⟨⟨(R Z723 u110 110),Z5666,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1822,(R (R Z7218 u83 83) u99 99),Z1822,Z1822⟩,⟨Z3006,(R Z7794 u99 99),Z3006,Z3006⟩,Z4058⟩,⟨⟨Z1161,Z6749,Z1161,Z1161⟩,⟨(R u48 Z2041 48),(R Z7360 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3261 u111 111),Z4258⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4506,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),Z6898,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,(R Z7542 u82 82),Z2338,Z2338⟩,Z3620⟩,⟨⟨Z518,Z4694,Z518,Z518⟩,⟨(R u32 Z1582 32),(R Z7099 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7657 u85 85) u99 99),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3866⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6059 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1870 u108 108),(R Z7262 u99 99),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3077,Z4104⟩,⟨⟨(R u32 Z1210 32),(R Z6773 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2079,(R Z7394 u75 75),Z2079,Z2079⟩,Z3339,Z4300⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4558,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1471,(R Z6956 u82 82),Z1471,Z1471⟩,⟨(R u48 Z2362 48),(R (R Z7582 u83 83) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3684⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z4743,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,⟨(R u32 Z1635 32),(R Z7120 u89 89),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2840,(R (R Z7698 u89 89) u99 99),Z2840,Z2840⟩,Z3885⟩,⟨⟨Z990,(R Z6285 u75 75),Z990,Z990⟩,⟨Z1951,(R (R Z7316 u75 75) u82 82),Z1951,Z1951⟩,(R Z3131 u57 57),Z4158⟩,⟨⟨(R u96 Z1247 96),(R Z6804 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2156,(R Z7430 u85 85),Z2156,Z2156⟩,Z3437,Z4354⟩⟩,⟨⟨⟨Z374,Z4598,Z374,Z374⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7053 u75 75),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2459 48),(R (R Z7602 u83 83) u99 99),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3759⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5170,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7169,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2959,Z7741,Z2959,Z2959⟩,Z4014⟩,⟨⟨Z1044,(R Z6717 u82 82),Z1044,Z1044⟩,⟨Z2001,(R (R Z7335 u75 75) u85 85),Z2001,Z2001⟩,Z3191,Z4210⟩,⟨⟨Z1330,(R Z6825 u85 85),Z1330,Z1330⟩,⟨Z2205,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2205,Z2205⟩,Z3488,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4470,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1385,Z6870,Z1385,Z1385⟩,⟨(R u48 Z2259 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3566⟩,⟨⟨Z478,Z4656,Z478,Z478⟩,⟨(R u96 Z1560 96),Z7081,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u49 Z2693 49),(R (R Z7636 u85 85) u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3842⟩,⟨⟨Z746,Z5703,Z746,Z746⟩,⟨Z1832,(R Z7224 u83 83),Z1832,Z1832⟩,⟨(R (R Z3023 u51 51) u57 57),Z7820,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4068⟩,⟨⟨Z1172,(R Z6753 u89 89),Z1172,Z1172⟩,⟨(R u48 Z2048 48),(R (R Z7367 u75 75) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4270⟩⟩,⟨⟨⟨Z261,Z4522,Z261,Z261⟩,⟨(R u96 Z1440 96),(R Z6906 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7553 u82 82),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3654⟩,⟨⟨(R u3 Z529 3),Z4702,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1602 96),(R Z7104 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2797,(R Z7670 u85 85),Z2797,Z2797⟩,Z3873⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6123 u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7296 u75 75) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3087,Z4116⟩,⟨⟨(R u32 Z1218 32),(R Z6778 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7411 u83 83) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3393,Z4310⟩⟩,⟨⟨⟨Z310,Z4566,Z310,Z310⟩,⟨Z1483,(R (R Z6971 u85 85) u89 89),Z1483,Z1483⟩,⟨(R u48 Z2403 48),(R (R Z7587 u83 83) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3703⟩,⟨⟨Z621,Z4923,Z621,Z621⟩,⟨(R u96 Z1643 96),(R Z7139 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2865,(R (R Z7704 u89 89) u99 99),Z2865,Z2865⟩,Z3982⟩,⟨⟨Z996,(R (R Z6414 u83 83) u99 99),Z996,Z996⟩,⟨(R u118 Z1960 118),(R (R Z7322 u75 75) u83 83),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3147,Z4172⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6809 u83 83) u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2172,(R Z7441 u89 89),Z2172,Z2172⟩,Z3447,Z4374⟩⟩,⟨⟨⟨Z379,Z4610,Z379,Z379⟩,⟨(R u32 Z1522 32),(R (R Z7057 u75 75) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7608 u83 83),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3763⟩,⟨⟨Z692,Z5250,Z692,Z692⟩,⟨(R Z1759 u114 114),(R Z7181 u75 75),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7769 u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4026⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6732 u75 75),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2013,(R (R Z7341 u75 75) u85 85),Z2013,Z2013⟩,Z3223,Z4218⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z6832 u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2209,(R (R Z7495 u82 82) u83 83),Z2209,Z2209⟩,Z3506,Z4414⟩⟩⟩,⟨⟨⟨⟨Z159,Z4484,Z159,Z159⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z6886,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2303,(R Z7527 u82 82),Z2303,Z2303⟩,Z3595⟩,⟨⟨Z497,Z4670,Z497,Z497⟩,⟨(R u32 Z1574 32),(R (R Z7086 u82 82) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u49 Z2700 49),(R (R Z7643 u85 85) u99 99),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3854⟩,⟨⟨Z764,Z5716,Z764,Z764⟩,⟨Z1844,(R Z7228 u85 85),Z1844,Z1844⟩,Z3035,Z4080⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6764 u75 75),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),(R Z7373 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u112 (R u96 Z3309 96) 112),Z4284⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4536,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),Z6915,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2347 u111 111),(R (R (R Z7569 u83 83) u85 85) u99 99),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3666⟩,⟨⟨Z565,Z4716,Z565,Z565⟩,⟨(R u96 Z1606 96),(R (R Z7109 u85 85) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2821,(R Z7682 u85 85),Z2821,Z2821⟩,Z3877⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6159,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7305 u75 75),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R Z3103 u108 108),Z4130⟩,⟨⟨(R u96 Z1232 96),(R (R Z6794 u82 82) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7416 u83 83),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3399,Z4326⟩⟩,⟨⟨⟨Z336,Z4576,Z336,Z336⟩,⟨Z1487,Z6999,Z1487,Z1487⟩,⟨(R u48 Z2407 48),(R Z7591 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3710⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4996,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),Z7146,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2872,(R Z7716 u89 89),Z2872,Z2872⟩,Z3994⟩,⟨⟨Z1008,(R Z6433 u83 83),Z1008,Z1008⟩,⟨(R u118 Z1969 118),(R (R Z7326 u75 75) u83 83),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R (R Z3157 u117 117) u121 121),Z4182⟩,⟨⟨Z1312,(R Z6814 u83 83),Z1312,Z1312⟩,⟨(R (R Z2185 u108 108) u110 110),Z7452,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3455,Z4386⟩⟩,⟨⟨⟨Z389,Z4624,Z389,Z389⟩,⟨(R u32 Z1532 32),(R Z7062 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2646,(R Z7614 u83 83),Z2646,Z2646⟩,Z3771⟩,⟨⟨Z697,Z5290,Z697,Z697⟩,⟨Z1770,(R (R Z7204 u82 82) u89 89),Z1770,Z1770⟩,⟨Z2988,(R Z7776 u99 99),Z2988,Z2988⟩,Z4034⟩,⟨⟨Z1101,(R Z6736 u85 85),Z1101,Z1101⟩,⟨(R Z2027 u111 111),(R (R Z7345 u75 75) u89 89),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3235,Z4232⟩,⟨⟨Z1360,(R Z6837 u89 89),Z1360,Z1360⟩,⟨(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R (R Z7503 u82 82) u85 85) u99 99),(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R (R Z2236 u99 99) u108 108) u111 111)⟩,Z3522,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4442,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1373,(R Z6850 u99 99),Z1373,Z1373⟩,⟨(R u48 Z2243 48),(R (R Z7510 u82 82) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3553⟩,⟨⟨Z403,Z4638,Z403,Z403⟩,⟨(R u96 Z1547 96),(R Z7069 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2673,(R Z7621 u83 83),Z2673,Z2673⟩,Z3826⟩,⟨⟨(R Z719 u110 110),Z5432,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1819,(R Z7212 u82 82),Z1819,Z1819⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7791 u99 99),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4050⟩,⟨⟨Z1149,Z6745,Z1149,Z1149⟩,⟨(R u48 Z2035 48),(R (R Z7352 u75 75) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3255,Z4246⟩⟩,⟨⟨⟨Z186,Z4498,Z186,Z186⟩,⟨(R u32 Z1420 32),Z6893,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2315,(R (R Z7533 u82 82) u99 99),Z2315,Z2315⟩,Z3617⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4682,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1579 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7652 u85 85) u99 99),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3862⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6005,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z7237 u85 85),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R (R Z3051 u115 115) u121 121),Z4094⟩,⟨⟨(R u32 Z1203 32),(R Z6769 u75 75),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),(R Z7384 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3333,Z4294⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4550,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1458 96),(R Z6930 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z7579 u83 83) u89 89) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3677⟩,⟨⟨Z591,Z4730,Z591,Z591⟩,⟨(R u32 Z1629 32),(R Z7115 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7691 u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3882⟩,⟨⟨(R u3 Z953 3),(R (R Z6258 u75 75) u99 99),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1942,(R (R (R Z7311 u75 75) u82 82) u99 99),Z1942,Z1942⟩,Z3121,Z4146⟩,⟨⟨(R u96 Z1242 96),(R Z6800 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,(R (R Z7425 u85 85) u99 99),Z2144,Z2144⟩,Z3433,Z4342⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4590,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1513 u85 85) u89 89),Z7034,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2456 48),(R (R Z7598 u83 83) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3739⟩,⟨⟨Z660,Z5113,Z660,Z660⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7161,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2891,(R Z7733 u99 99),Z2891,Z2891⟩,Z4008⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z6629,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1992,(R (R (R Z7332 u75 75) u85 85) u89 89),Z1992,Z1992⟩,(R Z3182 u54 54),Z4198⟩,⟨⟨Z1317,(R Z6819 u85 85),Z1317,Z1317⟩,⟨Z2199,Z7467,Z2199,Z2199⟩,Z3464,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4458,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1378,Z6859,Z1378,Z1378⟩,⟨(R u48 Z2253 48),(R (R Z7516 u82 82) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3560⟩,⟨⟨Z471,Z4650,Z471,Z471⟩,⟨(R u96 Z1557 96),Z7074,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7630 u83 83),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3830⟩,⟨⟨Z724,Z5670,Z724,Z724⟩,⟨Z1826,(R Z7220 u83 83),Z1826,Z1826⟩,⟨Z3009,Z7804,Z3009,Z3009⟩,Z4062⟩,⟨⟨Z1163,(R Z6750 u82 82),Z1163,Z1163⟩,⟨(R u48 Z2044 48),(R (R Z7362 u75 75) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3262 u111 111),Z4260⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4510,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),(R Z6903 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2339,(R Z7544 u82 82),Z2339,Z2339⟩,Z3632⟩,⟨⟨Z519,Z4696,Z519,Z519⟩,⟨(R u96 Z1599 96),(R Z7100 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2787,(R (R Z7659 u85 85) u99 99),Z2787,Z2787⟩,Z3868⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6111,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1871,Z7280,Z1871,Z1871⟩,Z3078,Z4106⟩,⟨⟨(R u32 Z1212 32),(R Z6775 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2083,(R Z7395 u75 75),Z2083,Z2083⟩,Z3375,Z4302⟩⟩,⟨⟨⟨Z300,Z4560,Z300,Z300⟩,⟨Z1472,(R Z6961 u83 83),Z1472,Z1472⟩,⟨(R u48 Z2363 48),(R (R Z7584 u83 83) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3697⟩,⟨⟨(R (R Z614 u75 75) u108 108),Z4768,(R (R Z614 u75 75) u108 108),(R (R Z614 u75 75) u108 108)⟩,⟨(R u32 Z1636 32),(R Z7124 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2861 u54 54),(R (R Z7699 u89 89) u99 99),(R Z2861 u54 54),(R Z2861 u54 54)⟩,Z3886⟩,⟨⟨Z991,(R Z6287 u75 75),Z991,Z991⟩,⟨(R u118 Z1953 118),(R (R Z7318 u75 75) u82 82),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3134,Z4160⟩,⟨⟨Z1255,(R Z6805 u82 82),Z1255,Z1255⟩,⟨Z2159,(R Z7433 u85 85),Z2159,Z2159⟩,Z3439,Z4358⟩⟩,⟨⟨⟨Z375,Z4602,Z375,Z375⟩,⟨Z1519,(R (R Z7054 u75 75) u82 82),Z1519,Z1519⟩,⟨(R u48 Z2460 48),(R (R Z7603 u83 83) u99 99),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3760⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5192,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7175 u75 75) u83 83),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2962,Z7747,Z2962,Z2962⟩,Z4018⟩,⟨⟨Z1046,(R Z6718 u83 83),Z1046,Z1046⟩,⟨Z2002,(R (R Z7336 u75 75) u85 85),Z2002,Z2002⟩,(R u118 Z3193 118),Z4212⟩,⟨⟨Z1333,(R Z6829 u89 89),Z1333,Z1333⟩,⟨Z2206,(R (R Z7491 u82 82) u83 83),Z2206,Z2206⟩,Z3493,Z4406⟩⟩⟩,⟨⟨⟨⟨Z141,Z4474,Z141,Z141⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z6871,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z7522 u82 82) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3572⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4658,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z7082 u82 82) u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u49 Z2694 49),(R (R Z7639 u85 85) u89 89),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3847⟩,⟨⟨Z747,Z5707,Z747,Z747⟩,⟨Z1834,(R Z7225 u83 83),Z1834,Z1834⟩,⟨(R (R Z3025 u51 51) u57 57),Z7837,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4070⟩,⟨⟨Z1173,Z6758,Z1173,Z1173⟩,⟨(R u48 Z2050 48),(R (R Z7368 u75 75) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3284 32) 48),Z4274⟩⟩,⟨⟨⟨Z262,Z4526,Z262,Z262⟩,⟨(R u96 Z1444 96),Z6907,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7555 u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3656⟩,⟨⟨(R u3 Z530 3),Z4706,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1603 96),(R Z7106 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2803,(R Z7672 u85 85),Z2803,Z2803⟩,Z3874⟩,⟨⟨Z894,(R Z6127 u89 89),Z894,Z894⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7298 u75 75) u99 99),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3093,Z4118⟩,⟨⟨(R u32 Z1219 32),(R Z6780 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7412 u83 83) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3394,Z4314⟩⟩,⟨⟨⟨Z320,Z4568,Z320,Z320⟩,⟨Z1484,(R Z6978 u85 85),Z1484,Z1484⟩,⟨(R u48 Z2404 48),(R (R Z7588 u83 83) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3704⟩,⟨⟨Z622,Z4929,Z622,Z622⟩,⟨(R u96 Z1644 96),(R Z7141 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2866 u54 54),(R Z7706 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3986⟩,⟨⟨Z999,(R (R Z6415 u83 83) u99 99),Z999,Z999⟩,⟨(R u118 Z1962 118),(R (R (R Z7323 u75 75) u83 83) u99 99),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R (R Z3152 u117 117) u121 121),Z4174⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6810 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2182,(R Z7442 u89 89),Z2182,Z2182⟩,Z3449,Z4378⟩⟩,⟨⟨⟨Z380,Z4614,Z380,Z380⟩,⟨(R u32 Z1523 32),(R (R Z7059 u75 75) u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R Z7609 u83 83),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121)⟩,Z3764⟩,⟨⟨Z693,Z5256,Z693,Z693⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7184 u75 75),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7770 u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4028⟩,⟨⟨Z1095,Z6733,Z1095,Z1095⟩,⟨Z2019,(R (R Z7342 u75 75) u85 85),Z2019,Z2019⟩,Z3232,Z4222⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z6833 u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2211,(R (R Z7497 u82 82) u83 83),Z2211,Z2211⟩,Z3510,Z4416⟩⟩⟩,⟨⟨⟨⟨Z160,Z4486,Z160,Z160⟩,⟨Z1413,(R Z6887 u82 82),Z1413,Z1413⟩,⟨Z2304,(R Z7528 u82 82),Z2304,Z2304⟩,Z3613⟩,⟨⟨Z498,Z4674,Z498,Z498⟩,⟨(R u32 Z1575 32),(R Z7087 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u118 Z2774 118),(R Z7644 u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3858⟩,⟨⟨(R Z771 u75 75),Z5955,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1856,(R Z7230 u85 85),Z1856,Z1856⟩,Z3044,Z4082⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6765 u75 75) u82 82),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2065 112),(R Z7375 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u112 (R u96 Z3310 96) 112),Z4286⟩⟩,⟨⟨⟨Z287,Z4538,Z287,Z287⟩,⟨(R u96 Z1451 96),(R (R Z6919 u75 75) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2349 48),(R (R Z7570 u83 83) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3668⟩,⟨⟨Z567,Z4718,Z567,Z567⟩,⟨(R u96 Z1607 96),(R Z7110 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2822,(R Z7683 u85 85),Z2822,Z2822⟩,Z3878⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6242 u75 75) u83 83),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7306 u75 75),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R Z3104 u108 108),Z4134⟩,⟨⟨(R u96 Z1235 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7419 u83 83),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3412,Z4330⟩⟩,⟨⟨⟨Z346,Z4578,Z346,Z346⟩,⟨Z1489,Z7000,Z1489,Z1489⟩,⟨(R u48 Z2408 48),(R Z7593 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3716⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5061,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1652 96),Z7148,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2876,(R Z7719 u89 89),Z2876,Z2876⟩,Z3996⟩,⟨⟨Z1014,(R Z6517 u89 89),Z1014,Z1014⟩,⟨(R Z1972 u110 110),(R (R Z7328 u75 75) u83 83),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3158,Z4184⟩,⟨⟨Z1313,(R Z6815 u83 83),Z1313,Z1313⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7453 u99 99),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3456,Z4390⟩⟩,⟨⟨⟨Z391,Z4626,Z391,Z391⟩,⟨(R u32 Z1533 32),(R Z7064 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2647,(R Z7615 u83 83),Z2647,Z2647⟩,Z3773⟩,⟨⟨Z702,Z5296,Z702,Z702⟩,⟨(R u3 Z1772 3),(R Z7205 u82 82),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2991,(R Z7780 u99 99),Z2991,Z2991⟩,Z4036⟩,⟨⟨(R u118 Z1137 118),(R Z6737 u89 89),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z2028 u99 99) u111 111),(R (R Z7346 u75 75) u89 89),(R (R Z2028 u99 99) u111 111),(R (R Z2028 u99 99) u111 111)⟩,Z3236,Z4234⟩,⟨⟨Z1362,(R Z6839 u99 99),Z1362,Z1362⟩,⟨(R (R (R (R Z2237 u75 75) u99 99) u108 108) u111 111),(R (R Z7504 u82 82) u85 85),(R (R (R (R Z2237 u75 75) u99 99) u108 108) u111 111),(R (R (R (R Z2237 u75 75) u99 99) u108 108) u111 111)⟩,Z3524,Z4430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27215 ok27215)
