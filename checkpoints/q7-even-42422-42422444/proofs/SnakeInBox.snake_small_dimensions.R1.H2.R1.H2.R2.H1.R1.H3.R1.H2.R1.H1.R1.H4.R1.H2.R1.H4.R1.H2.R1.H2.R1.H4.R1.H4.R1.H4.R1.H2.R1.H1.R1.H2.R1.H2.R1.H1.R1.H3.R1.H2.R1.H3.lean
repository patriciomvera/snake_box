import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s28026 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 7379400270195359711248) (lf 2113542) (lf 2113542)) (node (lf 168228903354419) (lf 1157559254585868308) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448465) (lf 801731996492808206) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513076) (lf 9076897070334237114436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 114359947894920) (lf 6862999529118679597084) (lf 114359947894920) (lf 114359947894920)) (node (lf 9076626847213796245654) (lf 1107994370789785670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 801722102498869268) (lf 135804653068487) (lf 135804653068487)) (lf 115457138711704186634616894)) (node (node (lf 6107389983) (lf 9371927861033094037534) (lf 6107389983) (lf 6107389983)) (node (lf 12819325111) (lf 6567779555349635563528) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 9002902903167637831702) (lf 16980353229) (lf 16980353229)) (lf 3440925)) (node (node (lf 26940786663461) (lf 10805583884) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 945847186716147724) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868396) (lf 1107976775717699622) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3342675))) (node (node (node (lf 40134925950983) (lf 8043699229632225706000) (lf 40134925950983) (lf 40134925950983)) (node (lf 64324987412501) (lf 945846092506480676) (lf 64324987412501) (lf 64324987412501)) (node (lf 133055538430163) (lf 1107993268392067086) (lf 133055538430163) (lf 133055538430163)) (node (lf 1144050661371822294) (lf 137452242026566) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 116558702772373) (lf 9371783744745506291740) (lf 116558702772373) (lf 116558702772373)) (node (lf 16711622837) (lf 1108000967859552338) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 9224263830953043476500) (lf 8120901705) (lf 8120901705)) (lf 2105593)) (node (node (lf 990895282853224596) (lf 9371765740242601426990) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1056825) (lf 9076680864566774104072) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 137449020801046) (lf 14967038159) (lf 14967038159)) (lf 3506477)) (node (node (lf 828759099802173576) (lf 1107974028146950152) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 972891882211803272) (lf 108856617779212) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 17114734799) (lf 7748515314347014651954) (lf 17114734799) (lf 17114734799)) (lf 3309933))) (node (node (node (lf 900812294652559497) (lf 9371765728147973521432) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103915996881045) (lf 17248337958) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 1062964968028782606) (lf 121510330785941) (lf 121510330785941)) (node (lf 1702428837122097210) (lf 1126029657402867786) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10256777044238889312262) (lf 6862963501421172195358) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16845889723) (lf 675614712372756488) (lf 16845889723) (lf 16845889723)) (node (lf 8255152219) (lf 7231862349700968775702) (lf 8255152219) (lf 8255152219)) (lf 3178761)) (node (node (lf 270365) (lf 9372026953419035902006) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 129751499767816) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 9002902910864219226148) (lf 1827037) (lf 1827037)) (lf 3408193)) (node (node (lf 15906349229) (lf 141303619682316) (lf 15906349229) (lf 15906349229)) (node (lf 59929625468941) (lf 15838576652) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846332147) (lf 8707809056576439468082) (lf 16846332147) (lf 16846332147)) (lf 3473785))) (node (node (node (lf 9961593097067841052678) (lf 8855148809891132719132) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 135802102669491) (lf 1157554859760517188) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 82473304375316) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658419804) (lf 135256305746036) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252200188107210760) (lf 7896044219945569435678) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 1107960283042791432) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 801723202010497046) (lf 6241869901) (lf 6241869901)) (lf 3293461)) (node (node (lf 98967590600869) (lf 9371900864724097204300) (lf 98967590600869) (lf 98967590600869)) (node (lf 125358017413317) (lf 945837291111350284) (lf 125358017413317) (lf 125358017413317)) (node (lf 1982692) (lf 9003074047650059616292) (lf 1982692) (lf 1982692)) (lf 3539273)) (node (node (lf 7583703085) (lf 1318926) (lf 7583703085) (lf 7583703085)) (node (lf 14027448519) (lf 1107966880112607246) (lf 14027448519) (lf 14027448519)) (node (lf 1675407239156768820) (lf 9224263857341322543172) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3359103)))) (node (node (node (node (lf 4764803079) (lf 6198817656675055681552) (lf 4764803079) (lf 4764803079)) (node (lf 133602945179827) (lf 801729254424723478) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948497) (lf 1062940778772611086) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040562678857908) (lf 1062958370958950470) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 29139004497941) (lf 6863008536317934354460) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639543) (lf 1318986) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 9002812830075578630164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114816735)) (node (node (lf 155037179789342) (lf 9371765736944066543656) (lf 155037179789342) (lf 155037179789342)) (node (lf 12819292335) (lf 91268592222216) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 1062931982679883798) (lf 6376087639) (lf 6376087639)) (lf 3490079)) (node (node (lf 10920724719606218129416) (lf 137449759055994) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12101460473106039095304) (lf 882803388063301644) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132507057823917) (lf 9002956955159259398182) (lf 132507057823917) (lf 132507057823917)) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 9372080975723843518480) (lf 40134926082057) (lf 40134926082057)) (node (lf 93091568025198314593222676) (lf 1157554857613033508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995625029) (lf 13288128526) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050111280234678) (lf 9076897071433748742214) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1237015) (lf 8043708243428550230044) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 16375513121) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1098959680724090900) (lf 14564384969) (lf 14564384969)) (lf 3195139)) (node (node (lf 6375596055) (lf 9371765743541136310324) (lf 6375596055) (lf 6375596055)) (node (lf 1564857) (lf 108860778528776) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 7748380198661611896868) (lf 14966972575) (lf 14966972575)) (lf 3227955)) (node (node (lf 1532077) (lf 141299189956620) (lf 1532077) (lf 1532077)) (node (lf 181424653697099) (lf 1098987168514752524) (lf 181424653697099) (lf 181424653697099)) (node (lf 17047617742) (lf 9076680887656518287410) (lf 17047617742) (lf 17047617742)) (lf 3457393))) (node (node (node (lf 42334217805837) (lf 8043744270026546003992) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 1125991177113255974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 15838576654) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204578660539) (lf 129756465823826) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 118209782161559) (lf 7527055295275178770462) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 945830694041518088) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 90170020102166) (lf 67626072694859) (lf 67626072694859)) (lf 3293453)) (node (node (lf 1319069) (lf 8043699252721969889338) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 81365202747404) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 11006459940) (lf 1826977) (lf 1826977)) (lf 3522881)) (node (node (lf 1433647) (lf 141304022384652) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1099008059235991564) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 129754318340146) (lf 16577880275) (lf 16577880275)) (lf 3219847))) (node (node (node (lf 9346855575561) (lf 6715371533333206204444) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642841255) (lf 108856617779233) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 7748371182666264117268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792886373586534460) (lf 9224480056511715786868) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 119307280507029) (lf 9297996769550045495326) (lf 119307280507029) (lf 119307280507029)) (node (lf 12684992669) (lf 6567707497755597504520) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 9224173760060007530518) (lf 8389369941) (lf 8389369941)) (lf 3375385)) (node (node (lf 1368103) (lf 9372062994310682837068) (lf 1368103) (lf 1368103)) (node (lf 5839069255) (lf 1125981278890524684) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 8707664934791293583398) (lf 16443547845) (lf 16443547845)) (lf 3260747)) (node (node (lf 11879702701) (lf 141303619682318) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 891795194289242126) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576181) (lf 1107993268392116292) (lf 139104664576181) (lf 139104664576181)) (lf 3506559)))) (node (node (node (node (lf 2617434119) (lf 8043492064049366286352) (lf 2617434119) (lf 2617434119)) (node (lf 133053122248883) (lf 1062938032812687382) (lf 133053122248883) (lf 133053122248883)) (node (lf 185823237144659) (lf 97861501337614) (lf 185823237144659) (lf 185823237144659)) (node (lf 7986667575) (lf 115462009143366) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243022086335823893) (lf 7527109337371195686940) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8120639529) (lf 141303619682378) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 8707745989688981749780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099733975230)) (node (node (lf 6241361941) (lf 9372080988917983051816) (lf 6241361941) (lf 6241361941)) (node (lf 17114325151) (lf 7748434226463977652232) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 115458787917846) (lf 8523604055) (lf 8523604055)) (lf 3309861)) (node (node (lf 97318121824393) (lf 1157506477221642248) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 11945787404) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590605) (lf 134151559610406) (lf 139104127590605) (lf 139104127590605)) (lf 3375457))) (node (node (node (lf 9740205152083657170950) (lf 6862891440528599253016) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915996995749) (lf 801732003941990438) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 1126008766681628686) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812229816) (lf 1062964968028782666) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47830433718279) (lf 8855419025868775440412) (lf 47830433718279) (lf 47830433718279)) (node (lf 8254906427) (lf 16510099574) (lf 8254906427) (lf 8254906427)) (node (lf 16711885013) (lf 9002956945263654748180) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 86441664369572614550765582) (lf 9372026952319524274228) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 945830694042025992) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 9076599815166644076580) (lf 778321) (lf 778321)) (lf 3391797)) (node (node (lf 33538124849165) (lf 10805133324) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 606220) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657395039200706640) (lf 9002902918560800620594) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3178869))) (node (node (node (lf 1207006484530167821) (lf 6420178592157042720796) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1499191) (lf 11946696754) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 1108015258624950286) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144052860663316666) (lf 9003074072938827055186) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 117659959230615) (lf 8043591150937750011934) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094074909) (lf 666607512983814152) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 7231871356900223533078) (lf 138003542139091) (lf 138003542139091)) (lf 3375377)) (node (node (lf 29140078370853) (lf 8043744288718243676218) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521434181) (lf 4966170636) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810593) (lf 1125990074983989284) (lf 1810593) (lf 1810593)) (lf 3260741)) (node (node (lf 11879702695) (lf 141298384551950) (lf 11879702695) (lf 11879702695)) (node (lf 129757137731789) (lf 1126035154961088524) (lf 129757137731789) (lf 129757137731789)) (node (lf 16309182643) (lf 9003074055346641010738) (lf 16309182643) (lf 16309182643)) (lf 3342715))) (node (node (node (lf 44531361898505) (lf 6862963500321660567580) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418967) (lf 945864784204152902) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 7231871355800711905300) (lf 135804250415303) (lf 135804250415303)) (lf 139105067180253)) (node (node (lf 119307280490633) (lf 8043699237328807100446) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341807) (lf 81372987424776) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 107762206408726) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 3691372583) (lf 9372026971011221946454) (lf 3691372583) (lf 3691372583)) (node (lf 5302181895) (lf 945838390622994444) (lf 5302181895) (lf 5302181895)) (node (lf 974919) (lf 9076680881059448520742) (lf 974919) (lf 974919)) (lf 3457357)) (node (node (lf 11879686313) (lf 747686058761961492) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 1107967979624251406) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028021) (lf 9076743947946906239044) (lf 139104933028021) (lf 139104933028021)) (lf 6198790635077291409424)))) (node (node (node (node (lf 13745036271623) (lf 8043564121643404345360) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339638579237) (lf 1157560354231730198) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605092925651) (lf 107757106135054) (lf 133605092925651) (lf 133605092925651)) (node (lf 140204444672183) (lf 9224317901636362715206) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117108525703317) (lf 8043618171436002656284) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 17248698450) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 7748524305053594992660) (lf 5973401625) (lf 5973401625)) (lf 1056889)) (node (node (lf 121508719730837) (lf 8043699245025388494892) (lf 121508719730837) (lf 121508719730837)) (node (lf 1056831) (lf 7748515291257270468616) (lf 1056831) (lf 1056831)) (node (lf 14967070935) (lf 9224317875248083648534) (lf 14967070935) (lf 14967070935)) (lf 3457321)) (node (node (lf 6789194545579406164104) (lf 10805641224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502109321) (lf 107757106135052) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135039063399366828) (lf 9076897053841562697766) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3490145))) (node (node (node (lf 92369178460297) (lf 7526983234382605828120) (lf 92369178460297) (lf 92369178460297)) (node (lf 134702322573477) (lf 891803994342080550) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 134148203823118) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979483) (lf 16375513162) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47832447049751) (lf 9372026939125384740892) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393267) (lf 1157559260491448428) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711884953) (lf 134150351650836) (lf 16711884953) (lf 16711884953)) (lf 3449251)) (node (node (lf 122058542678175) (lf 9371864823832450269238) (lf 122058542678175) (lf 122058542678175)) (node (lf 1515697) (lf 115457848393736) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 9002893903664964468772) (lf 1056857) (lf 1056857)) (lf 3359035)) (node (node (lf 11879686309) (lf 1318924) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710733) (lf 1062964968028782604) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177937) (lf 1098976173398507570) (lf 16175177937) (lf 16175177937)) (lf 3252619))) (node (node (node (lf 43433863553039) (lf 7600770212876601507868) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 107762944655428) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1126035154961088526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727732084845) (lf 9224480037820018114642) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13745439023113) (lf 7379535385880762466334) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 74771756859400) (lf 8389107741) (lf 8389107741)) (node (lf 137453853442267) (lf 8707610882799672016918) (lf 137453853442267) (lf 137453853442267)) (lf 3490065)) (node (node (lf 99517413531813) (lf 9371927876426256826426) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 134148203331596) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105553) (lf 129753378816036) (lf 2105553) (lf 2105553)) (lf 3408201)) (node (node (lf 12819226791) (lf 10805133326) (lf 12819226791) (lf 12819226791)) (node (lf 44535523139599) (lf 945837291111350286) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727597867061) (lf 108864805060676) (lf 68727597867061) (lf 68727597867061)) (lf 3441021))) (node (node (node (lf 82209907429036952849072140) (lf 6862972507520915324956) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135801968320663) (lf 1157554859894734918) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 9002758786880050085908) (lf 122609976631447) (lf 122609976631447)) (lf 9445872513899808129212)) (node (node (lf 7969822190145161560200) (lf 8043744273325080887326) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341879) (lf 7305586267904576503816) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 891795194558070806) (lf 14832853149) (lf 14832853149)) (lf 3277083)) (node (node (lf 11678318759) (lf 9298276025712291807322) (lf 11678318759) (lf 11678318759)) (node (lf 117661570236615) (lf 1125982378402168844) (lf 117661570236615) (lf 117661570236615)) (node (lf 68727060930637) (lf 945847186716442662) (lf 68727060930637) (lf 68727060930637)) (lf 3195219)) (node (node (lf 16174686353) (lf 945844442366623764) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 945846087204503566) (lf 7583965201) (lf 7583965201)) (node (lf 139104664461525) (lf 135253084520516) (lf 139104664461525) (lf 139104664461525)) (lf 6198808649475800924176))))) (node (node (node (node (node (lf 1006706695) (lf 7600761199080276983824) (lf 1006706695) (lf 1006706695)) (node (lf 168229171789875) (lf 1107974028952256532) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432137) (lf 882796790993436686) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618382004) (lf 9224480030123436720196) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 114361021759633) (lf 7527082315773431414812) (lf 114361021759633) (lf 114361021759633)) (node (lf 9076653869361651826838) (lf 1126008769299300422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 7748434233061047418900) (lf 122609976533143) (lf 122609976533143)) (lf 14093889002893577273406)) (node (node (lf 155035032076316) (lf 9372026940224896368670) (lf 155035032076316) (lf 155035032076316)) (node (lf 12819325103) (lf 90169080578056) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 9076689879462610255894) (lf 14832738461) (lf 14832738461)) (lf 3473693)) (node (node (lf 31338833174565) (lf 10805583886) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 11140382732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329504812) (lf 1125991174495617062) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 8043708236831480463376) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661720085) (lf 11007172644) (lf 33538661720085) (lf 33538661720085)) (node (lf 133055538446547) (lf 1126007667169984526) (lf 133055538446547) (lf 133055538446547)) (node (lf 1144050661371822262) (lf 9003074066341757288518) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 116560313385109) (lf 8043681221830785957916) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416524441) (lf 1126015366369067090) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 945837291111792660) (lf 5973286937) (lf 5973286937)) (lf 2105585)) (node (node (lf 1302559) (lf 8043618181331607306286) (lf 1302559) (lf 1302559)) (node (lf 1056817) (lf 9224254817156718952456) (lf 1056817) (lf 1056817)) (node (lf 17114587351) (lf 9224480004834669281302) (lf 17114587351) (lf 17114587351)) (lf 3522861)) (node (node (lf 828759099802157192) (lf 10804641804) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 50033081294923) (lf 945864778902454284) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114734767) (lf 107764085456946) (lf 17114734767) (lf 17114734767)) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 8043618169236979400728) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460773) (lf 1157554857747251238) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 1098993765584617486) (lf 134704470319301) (lf 134704470319301)) (node (lf 1702429936633724986) (lf 1108019656671526986) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10256777044239291965446) (lf 7527046288075924013086) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16845856947) (lf 801715503818178568) (lf 16845856947) (lf 16845856947)) (node (lf 6376087635) (lf 7305649325995941199894) (lf 6376087635) (lf 6376087635)) (lf 3211529)) (node (node (lf 270361) (lf 9372062982216054931510) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 134149546344456) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 9076689887159191650340) (lf 1827033) (lf 1827033)) (lf 3440961)) (node (node (lf 130304007577765) (lf 135247849332748) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 16375513100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662547) (lf 9002956961756329164850) (lf 16443662547) (lf 16443662547)) (lf 3506553))) (node (node (node (lf 9961593105863934074886) (lf 9150296715071022415900) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 101717107859607) (lf 1098986072023400516) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 9002686729286012026900) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658419772) (lf 137455329034356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107194376) (lf 8043618172535514284062) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 1125974681820708872) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 7748434234160559046678) (lf 8389369947) (lf 8389369947)) (lf 3326229)) (node (node (lf 125355869667493) (lf 8855419052257054507084) (lf 125355869667493) (lf 125355869667493)) (node (lf 125358554284229) (lf 9932275724) (lf 125358554284229) (lf 125358554284229)) (node (lf 16443613413) (lf 9076897052742051069988) (lf 16443613413) (lf 16443613413)) (lf 3162443)) (node (node (lf 3288670225) (lf 2105358) (lf 3288670225) (lf 3288670225)) (node (lf 14966972615) (lf 747680004065902606) (lf 14966972615) (lf 14966972615)) (node (lf 1675405039931916340) (lf 945863679390859332) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3383707)))) (node (node (node (node (lf 1543626759) (lf 6346391609265000529936) (lf 1543626759) (lf 1543626759)) (node (lf 133603213615283) (lf 882794047717539862) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728595) (lf 1107976775717404686) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1098987168514785350) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 8043600157037493141532) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 2105418) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 7305793440084505690132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114816703)) (node (node (lf 1286173) (lf 8043618178033072422952) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 9076545756577952743432) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 1098960780235718678) (lf 6376087631) (lf 6376087631)) (lf 3178789)) (node (node (lf 97318121824421) (lf 141296371073032) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039078920) (lf 891810587452260364) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139104396091597) (lf 9076743931454231822374) (lf 139104396091597) (lf 139104396091597)) (lf 3424599))) (node (node (node (lf 9740061028098951421958) (lf 5829873772398985314328) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 101716973740197) (lf 1107975679092113444) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 1062958370958917646) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 9224471024023693590598) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 17044108140551) (lf 7896161312436369653788) (lf 17044108140551) (lf 17044108140551)) (node (lf 4094124083) (lf 16375881844) (lf 4094124083) (lf 4094124083)) (node (lf 16711885015) (lf 1107966880113049620) (lf 16711885015) (lf 16711885015)) (lf 3227907)) (node (node (lf 4228112399) (lf 7822257255745224917044) (lf 4228112399) (lf 4228112399)) (node (lf 1564849) (lf 8707754990291166740488) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 91270471270436) (lf 17114587295) (lf 17114587295)) (lf 3277107)) (node (node (lf 1532079) (lf 107762944606220) (lf 1532079) (lf 1532079)) (node (lf 181425459003467) (lf 1107994367903711244) (lf 181425459003467) (lf 181425459003467)) (node (lf 17047617710) (lf 891810587720859698) (lf 17047617710) (lf 17047617710)) (lf 3482023))) (node (node (node (lf 1206988891270283277) (lf 9372026936926361485336) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 9002857885867424759972) (lf 891810593559330866) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 16375513102) (lf 121510330671253) (lf 121510330671253)) (node (lf 138005018534075) (lf 134154512400466) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 118209782210711) (lf 8043564129339985739806) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 9126903816) (lf 4094124061) (lf 4094124061)) (node (lf 6107586635) (lf 9002749780780306956310) (lf 6107586635) (lf 6107586635)) (lf 3326221)) (node (node (lf 1319065) (lf 8043708259921224646714) (lf 1319065) (lf 1319065)) (node (lf 1459212463857270853) (lf 82464848592908) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 1062939679261278244) (lf 1810649) (lf 1810649)) (lf 3547567)) (node (node (lf 11142112670088899641358) (lf 88520618311694) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1062970472298815684) (lf 1108015258624950284) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16577880243) (lf 134152364916786) (lf 16577880243) (lf 16577880243)) (lf 3244411))) (node (node (node (lf 26939175854093) (lf 6862945485923151052828) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642841239) (lf 108862456283206) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215052822) (lf 90169885884436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067245805)) (node (node (lf 101715094462601) (lf 9371783745845017919518) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091053) (lf 7231790284410349322248) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 7305793441184017317910) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 30239321546759) (lf 9372081008709192351820) (lf 30239321546759) (lf 30239321546759)) (node (lf 47833655336967) (lf 738672804676943884) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443547813) (lf 882796791396335654) (lf 16443547813) (lf 16443547813)) (lf 3293515)) (node (node (lf 11879702697) (lf 135250735710222) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 82468338319374) (lf 7583965263) (lf 7583965263)) (node (lf 134706483601589) (lf 1126007667170033732) (lf 134706483601589) (lf 134706483601589)) (lf 3539327)))) (node (node (node (node (lf 4764917767) (lf 6420241635954756255760) (lf 4764917767) (lf 4764917767)) (node (lf 133053390684339) (lf 1098966829831716886) (lf 133053390684339) (lf 133053390684339)) (node (lf 185823505580115) (lf 945853783786012686) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672243) (lf 8707809067571555745862) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1243039680132481045) (lf 7600896313666168111132) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8120639513) (lf 135250735710282) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 9002893894868871446548) (lf 5973401685) (lf 5973401685)) (lf 2105473)) (node (node (lf 4093878285) (lf 7527055302971760164908) (lf 4093878285) (lf 4093878285)) (node (lf 516157) (lf 97865662087176) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 8707809041183276679190) (lf 6376054815) (lf 6376054815)) (lf 3326245)) (node (node (lf 101716168335497) (lf 747686057956655112) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 1107983372787269644) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590573) (lf 135251071254566) (lf 139104127590573) (lf 139104127590573)) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 8043483061248158040088) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915996995733) (lf 882796797234806822) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327135043605) (lf 115454224449550) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315055288) (lf 1098993765584617546) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 47832447000599) (lf 9150566931048665137180) (lf 47832447000599) (lf 47832447000599)) (node (lf 8254873651) (lf 17248993398) (lf 8254873651) (lf 8254873651)) (node (lf 14564368537) (lf 9076743921558627172372) (lf 14564368537) (lf 14564368537)) (lf 3326211)) (node (node (lf 104464343359638) (lf 8043618185729653817398) (lf 104464343359638) (lf 104464343359638)) (node (lf 1548465) (lf 9127411720) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 7305793448880598712356) (lf 761945) (lf 761945)) (lf 3424565)) (node (node (lf 59926403915789) (lf 17247584268) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458688581) (lf 134148203823116) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132188794928) (lf 945853783786209330) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3277173))) (node (node (node (lf 43431850270727) (lf 6641539521041959993372) (lf 43431850270727) (lf 43431850270727)) (node (lf 30239992635415) (lf 1157554858552557618) (lf 30239992635415) (lf 30239992635415)) (node (lf 8117540287063797563540) (lf 1126029657402867726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135045111048782010) (lf 9076861049233799479378) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 963870386419859607) (lf 6863008537417445982238) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107765) (lf 801715503818194952) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 747680006481952790) (lf 138003676356819) (lf 138003676356819)) (lf 3408145)) (node (node (lf 160531650773029) (lf 8855419042361449857082) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 115454223958028) (lf 178126521466949) (lf 178126521466949)) (node (lf 1777873) (lf 115459727441956) (lf 1777873) (lf 1777873)) (lf 3293509)) (node (node (lf 12819226791) (lf 97867339808782) (lf 12819226791) (lf 12819226791)) (node (lf 129757137707204) (lf 675621309442588686) (lf 129757137707204) (lf 129757137707204)) (node (lf 9224480056519836713138) (lf 9076861031641613434930) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375485))) (node (node (node (lf 26939175837705) (lf 7527046286976412385308) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015642742935) (lf 945864782056669254) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 747678906970325012) (lf 119311441649815) (lf 119311441649815)) (lf 139105067180221)) (node (node (lf 7969714099905612644488) (lf 8043708244528061857822) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228341791) (lf 9002677715489687502856) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 9002893895968383074326) (lf 14832853205) (lf 14832853205)) (lf 3522841)) (node (node (lf 3691307015) (lf 9372081014206750490710) (lf 3691307015) (lf 3691307015)) (node (lf 5839052807) (lf 10066509836) (lf 5839052807) (lf 5839052807)) (node (lf 974887) (lf 9224254833649393369126) (lf 974887) (lf 974887)) (lf 3490125)) (node (node (lf 16174686381) (lf 81368826781716) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 1125982378402168846) (lf 5436448785) (lf 5436448785)) (node (lf 136905641205973) (lf 9224317900536851087428) (lf 136905641205973) (lf 136905641205973)) (lf 6862873421732043227152)))) (node (node (node (node (lf 22541129293831) (lf 9371765723749927010320) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538661834789) (lf 1125988427595989014) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089990970954121427) (lf 945863679390810126) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775308983) (lf 129755660517446) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117110136316053) (lf 8855274910680699322396) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622839) (lf 1157554860700041298) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 108861583835156) (lf 5973385289) (lf 5973385289)) (lf 1056881)) (node (node (lf 103364831715476) (lf 9371864818334892130348) (lf 103364831715476) (lf 103364831715476)) (node (lf 499769) (lf 107761266884616) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 129752439291926) (lf 14967070927) (lf 14967070927)) (lf 3522857)) (node (node (lf 828759099802173604) (lf 17248092168) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 972891882211819716) (lf 13153894412) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1080994217999302828) (lf 9224480013630762303526) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3514795))) (node (node (node (lf 109961364504713) (lf 8043492068447412797464) (lf 109961364504713) (lf 109961364504713)) (node (lf 134702322573461) (lf 91270270238758) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 135247849668622) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827377979451) (lf 16509747274) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832446984199) (lf 6715371534432717832222) (lf 47832446984199) (lf 47832446984199)) (node (lf 16845873339) (lf 1157560360003092588) (lf 16845873339) (lf 16845873339)) (node (lf 1794139) (lf 135249863294996) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 999903581619609750) (lf 9371900852629469298742) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1515681) (lf 8707809033486695284744) (lf 1515681) (lf 1515681)) (node (lf 1056849) (lf 891802891139465252) (lf 1056849) (lf 1056849)) (lf 3440955)) (node (node (lf 15906250925) (lf 2105356) (lf 15906250925) (lf 15906250925)) (node (lf 44535388872717) (lf 1098993765584617484) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177905) (lf 1107983372787466290) (lf 16175177905) (lf 16175177905)) (lf 3408249))) (node (node (node (lf 43432789794823) (lf 7822131141761518780444) (lf 43432789794823) (lf 43432789794823)) (node (lf 93694038668630720082395158) (lf 13154656324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834291348) (lf 7231799298206673846292) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727732084829) (lf 134156257230956) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 31337759285257) (lf 7527109338470707314718) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107381) (lf 945830694041534472) (lf 12685107381) (lf 12685107381)) (node (lf 137453719216338) (lf 9002758787979561713686) (lf 137453719216338) (lf 137453719216338)) (lf 3522833)) (node (node (lf 125905692598437) (lf 9372026955618059157562) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 135247849177100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1712289) (lf 134151425392676) (lf 1712289) (lf 1712289)) (lf 3424585)) (node (node (lf 3288719377) (lf 115454224113678) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 9932275726) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528305913909) (lf 8707755023276515573828) (lf 66528305913909) (lf 66528305913909)) (lf 3473789))) (node (node (node (lf 82209907429036952849072136) (lf 7527055294175667142684) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7010591510958326464662) (lf 1098987168514752545) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 9224119715764967358484) (lf 135804116164807) (lf 135804116164807)) (lf 9445872510601273245884)) (node (node (lf 3959676957) (lf 8855419026968287068190) (lf 3959676957) (lf 3959676957)) (node (lf 4228243487) (lf 675614715862499336) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 7748524306153106620438) (lf 14832804045) (lf 14832804045)) (lf 3293467)) (node (node (lf 12215189671) (lf 9372063014101892137072) (lf 12215189671) (lf 12215189671)) (node (lf 13826064583) (lf 11006148620) (lf 13826064583) (lf 13826064583)) (node (lf 68727060930605) (lf 11140677670) (lf 68727060930605) (lf 68727060930605)) (lf 3227987)) (node (node (lf 1466419) (lf 10805739540) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 11006148622) (lf 14027448525) (lf 14027448525)) (node (lf 139104664461493) (lf 137452107808836) (lf 139104664461493) (lf 139104664461493)) (lf 6420169578360718196752))))) (node (node (node (node (node (lf 1543577607) (lf 8043483056850111528976) (lf 1543577607) (lf 1543577607)) (node (lf 168229171806259) (lf 1125988427461771284) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948553) (lf 945847186716147726) (lf 16174948553) (lf 16174948553)) (node (lf 9150688575524852891828) (lf 945864778902487110) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 936845490254913672) (lf 7822230220953321111580) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 9076653868811560468630) (lf 115459526115402) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 97866467393556) (lf 135804116066455) (lf 135804116066455)) (lf 14093889002893308837950)) (node (node (lf 155037179559964) (lf 6715425583125804515368) (lf 155037179559964) (lf 155037179559964)) (node (lf 12819325087) (lf 9002749773083725561864) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 9224263832052555104278) (lf 16980353181) (lf 16980353181)) (lf 3490077)) (node (node (lf 22542605918217) (lf 88520619204628) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039095364) (lf 1062940778772611084) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1639378441399271468) (lf 115459861659686) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3424597))) (node (node (node (lf 40133852274697) (lf 9372026932528314974224) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987297813) (lf 17248321572) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 108856617779214) (lf 1744981) (lf 1744981)) (node (lf 1117028513516011702) (lf 9076861042636729712710) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 116560313417877) (lf 8043699236229295472668) (lf 116560313417877) (lf 116560313417877)) (node (lf 16711622825) (lf 15839010924) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 9932718100) (lf 8120901657) (lf 8120901657)) (lf 3162371)) (node (node (lf 2080563215) (lf 8043708253324154880046) (lf 2080563215) (lf 2080563215)) (node (lf 96718788214909369626001440) (lf 891787497976676360) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 7231871364596804927524) (lf 14967038111) (lf 14967038111)) (lf 3457327)) (node (node (lf 12550791341) (lf 141297310679052) (lf 12550791341) (lf 12550791341)) (node (lf 1486237360290627659) (lf 13288128524) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16174932143) (lf 8707746006181656166450) (lf 16174932143) (lf 16174932143)) (lf 3408241))) (node (node (node (lf 42333143965709) (lf 8043699234030272217112) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460757) (lf 1107976778603741222) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 1108000964973576206) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204713140467) (lf 1126034055449444426) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100615985504407) (lf 8043555122140730982430) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004373065261234) (lf 891787497707765768) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6376087627) (lf 738672807227195414) (lf 6376087627) (lf 6376087627)) (lf 3178765)) (node (node (lf 270353) (lf 9372080996614564446262) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 135249057988616) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 9224263839749136498724) (lf 1827025) (lf 1827025)) (lf 3473729)) (node (node (lf 130304812884133) (lf 135250735710220) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 16509747212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 9076743938051301589042) (lf 16443662515) (lf 16443662515)) (lf 3539321))) (node (node (node (lf 9961593105864873598982) (lf 9297870667660967264284) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 135802102669479) (lf 1157559257807093828) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 7231862348601457147924) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658288700) (lf 137455463252086) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84122774184073) (lf 8855274911780210950174) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 5534689829625983565832) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 97866601611286) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 125356406538405) (lf 9298140910026889052236) (lf 125356406538405) (lf 125356406538405)) (node (lf 125358554316997) (lf 1062930883167813644) (lf 125358554316997) (lf 125358554316997)) (node (lf 15906676933) (lf 7231925408891845099558) (lf 15906676933) (lf 15906676933)) (lf 3195211)) (node (node (lf 7583703081) (lf 129753177489422) (lf 7583703081) (lf 7583703081)) (node (lf 122059751022790) (lf 801723200399654926) (lf 122059751022790) (lf 122059751022790)) (node (lf 1675407238955171892) (lf 13153943620) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3408255)))) (node (node (node (node (lf 2617368583) (lf 6862900443329807499280) (lf 2617368583) (lf 2617368583)) (node (lf 102266796671155) (lf 10805755926) (lf 102266796671155) (lf 102266796671155)) (node (lf 50033618231379) (lf 1125991174495322126) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523817079) (lf 1107994367903744070) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801155093) (lf 9371765730346996776988) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 129753177489482) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 882786895791685652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783967)) (node (node (lf 1946329101) (lf 8855419032465845207080) (lf 1946329101) (lf 1946329101)) (node (lf 17114325175) (lf 7231925392399170682888) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 1107967979624677398) (lf 8523604059) (lf 8523604059)) (lf 3227941)) (node (node (lf 101716168335525) (lf 88519812956168) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 97861501337612) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091565) (lf 9224317884044176670758) (lf 139104396091565) (lf 139104396091565)) (lf 3539287))) (node (node (node (lf 9740205143287027277830) (lf 6198808653873847435288) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101716973740181) (lf 1125990077601628196) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 1098987168514752526) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259286072) (lf 9224480031222948347974) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 30238650343447) (lf 8043735265026314502172) (lf 30238650343447) (lf 30238650343447)) (node (lf 8254890043) (lf 16375619700) (lf 8254890043) (lf 8254890043)) (node (lf 14564384921) (lf 115458653700116) (lf 14564384921) (lf 14564384921)) (lf 3260675)) (node (node (lf 6375596047) (lf 8043618184630142189620) (lf 6375596047) (lf 6375596047)) (node (lf 1564833) (lf 9002902895471056437256) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 7305712384087305895972) (lf 778333) (lf 778333)) (lf 3309875)) (node (node (lf 12483674284) (lf 141300398063628) (lf 12483674284) (lf 12483674284)) (node (lf 181425459019851) (lf 1126008766681628684) (lf 181425459019851) (lf 181425459019851)) (node (lf 16107815086) (lf 7748524321546269409330) (lf 16107815086) (lf 16107815086)) (lf 3506545))) (node (node (node (lf 1207006483456327693) (lf 9372080980121890029592) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 9002857885867424759956) (lf 97867340005426) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 16509747214) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144052860663513306) (lf 135254024044626) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 100066162573463) (lf 6862999530218191224862) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107771) (lf 1098953083653816328) (lf 8389107771) (lf 8389107771)) (node (lf 8255135827) (lf 9224110709665224228886) (lf 8255135827) (lf 8255135827)) (lf 3211535)) (node (node (lf 1319057) (lf 7896161328929044070458) (lf 1319057) (lf 1319057)) (node (lf 1459212463857270853) (lf 97859890429964) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810641) (lf 1098968476817113124) (lf 1810641) (lf 1810641)) (lf 3178821)) (node (node (lf 11879702695) (lf 90170758299662) (lf 11879702695) (lf 11879702695)) (node (lf 120960239378628) (lf 1108019656671526924) (lf 120960239378628) (lf 120960239378628)) (node (lf 16846315731) (lf 135251876560946) (lf 16846315731) (lf 16846315731)) (lf 3277179))) (node (node (node (lf 44531361898509) (lf 8043537106642709839900) (lf 44531361898509) (lf 44531361898509)) (node (lf 100617327796375) (lf 108860308799558) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 8707601874500905631764) (lf 119311441748167) (lf 119311441748167)) (lf 139105067245789)) (node (node (lf 119307280507017) (lf 8043681222930297585694) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091037) (lf 7305577260705321746440) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 882787995303313430) (lf 8389369933) (lf 8389369933)) (lf 3424537)) (node (node (lf 3691323431) (lf 9372026966613175435342) (lf 3691323431) (lf 3691323431)) (node (lf 5839118407) (lf 891795194289242124) (lf 5839118407) (lf 5839118407)) (node (lf 15369543845) (lf 7748515307749944885286) (lf 15369543845) (lf 15369543845)) (lf 3342667)) (node (node (lf 11879702673) (lf 137449758998542) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 945838390622994446) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028069) (lf 115461874925636) (lf 139104933028069) (lf 139104933028069)) (lf 5756068777307456864272)))) (node (node (node (node (lf 4765048839) (lf 7600833256674315042832) (lf 4765048839) (lf 4765048839)) (node (lf 133053390700723) (lf 1157559254720086038) (lf 133053390700723) (lf 133053390700723)) (node (lf 185823505596499) (lf 11945787406) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775538359) (lf 9002956972751445442630) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1243039680132513813) (lf 7822257242551085383708) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639157) (lf 137449758998602) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 9076680871163843870740) (lf 5973401673) (lf 5973401673)) (lf 1056895)) (node (node (lf 6241361933) (lf 9371765739143089799212) (lf 6241361933) (lf 6241361933)) (node (lf 516153) (lf 9002812823478508863496) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 9002956946363166375958) (lf 6375989279) (lf 6375989279)) (lf 3309863)) (node (node (lf 97318121808009) (lf 88519813447688) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125705) (lf 1125997771565187084) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127393965) (lf 137450094542886) (lf 139104127393965) (lf 139104127393965)) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 6198817661073102192664) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702859460787) (lf 891803990382395425) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632852) (lf 606222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410180837560) (lf 1108000964973576266) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 30238650327047) (lf 9298140883638609985564) (lf 30238650327047) (lf 30238650327047)) (node (lf 11585104751533025091634) (lf 16778535034) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885001) (lf 9224317874148572020756) (lf 16711885001) (lf 16711885001)) (lf 3350935)) (node (node (lf 122056529404054) (lf 9371783759039157452854) (lf 122056529404054) (lf 122056529404054)) (node (lf 1548449) (lf 1107960283043282952) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 7748515306650433257508) (lf 761937) (lf 761937)) (lf 3359031)) (node (node (lf 11068532865974057410572) (lf 115459526115340) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551710789) (lf 137447141359628) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200477232) (lf 11945984050) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3309941))) (node (node (node (lf 25840603766799) (lf 6862900449926877265948) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 1107983375673507890) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406036) (lf 1108019656671526926) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144052310303523002) (lf 9224435001823744327762) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 117659959279767) (lf 8043600158137004769310) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094009373) (lf 882780298318823432) (lf 4094009373) (lf 4094009373)) (node (lf 122060556427474) (lf 7748380190965030502422) (lf 122060556427474) (lf 122060556427474)) (lf 3440913)) (node (node (lf 160532187643941) (lf 9150566947541339553850) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 114700) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 9076743930354720194596) (lf 2105561) (lf 2105561)) (lf 3342661)) (node (node (lf 1433767) (lf 107762944606222) (lf 1433767) (lf 1433767)) (node (lf 1062970472298815684) (lf 891794094777597966) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 2007157) (lf 891820483325509700) (lf 2007157) (lf 2007157)) (lf 3391869))) (node (node (node (lf 44533509398537) (lf 8043555121041219354652) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505322663) (lf 13288874054) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 91269397528596) (lf 135804250415255) (lf 135804250415255)) (lf 9445872513900345131196)) (node (node (lf 7969822190145161576596) (lf 7896161313535881281566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 6051207670890045292552) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 9076680872263355498518) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 10846928735012546469894) (lf 9298239996915272777818) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12027664488512367419398) (lf 1098960780235292684) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 581671) (lf 108862791794726) (lf 581671) (lf 581671)) (lf 3359055)) (node (node (lf 11879653521) (lf 88520618754068) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 882795691481792526) (lf 7583965257) (lf 7583965257)) (node (lf 136905641205941) (lf 129755526299716) (lf 136905641205941) (lf 136905641205941)) (lf 8043465042451602014224)))) (node (node (node (node (lf 40133315338247) (lf 8043618164838932889616) (lf 40133315338247) (lf 40133315338247)) (node (lf 29140480991253) (lf 891802896977936420) (lf 29140480991253) (lf 29140480991253)) (node (lf 119861130461395) (lf 13153894414) (lf 119861130461395) (lf 119861130461395)) (node (lf 135805995245751) (lf 134153707094086) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117110136348821) (lf 9150422815860589019164) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 1098993766457311314) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 8707754996888236507156) (lf 8120901717) (lf 8120901717)) (lf 2105599)) (node (node (lf 120957017759892) (lf 9372026947921477763116) (lf 120957017759892) (lf 120957017759892)) (node (lf 499761) (lf 8707745983091911983112) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 134150485868566) (lf 17114587355) (lf 17114587355)) (lf 3391789)) (node (node (lf 792726454291169416) (lf 1062938031873163272) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7969930299079227113608) (lf 1107993268392067084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1135039063399170220) (lf 7305793456577180106802) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3539297))) (node (node (node (lf 109962438246537) (lf 6715371531134182948888) (lf 109962438246537) (lf 109962438246537)) (node (lf 101716973625493) (lf 945847192018108454) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 137447141359630) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727731871803) (lf 16778215498) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10256632915856673923078) (lf 7895963155152276619294) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325107) (lf 1157562559026380908) (lf 12819325107) (lf 12819325107)) (node (lf 6241869907) (lf 137448886583316) (lf 6241869907) (lf 6241869907)) (lf 3514795)) (node (node (lf 1318945) (lf 9371909859828724056118) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 9002956938666584981512) (lf 2105529) (lf 2105529)) (node (lf 663585) (lf 7748524313849688014884) (lf 663585) (lf 663585)) (lf 3350935)) (node (node (lf 12684992677) (lf 141303082745868) (lf 12684992677) (lf 12684992677)) (node (lf 51132458639373) (lf 1108000964973576204) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011597390000) (lf 1125997771565383730) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3424633))) (node (node (node (lf 43433863667727) (lf 7895918118056491204636) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 17248583748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 675621312932266004) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 135255768875116) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 48929945329673) (lf 7600896314765679738910) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 9126920200) (lf 12685107373) (lf 12685107373)) (node (lf 137453853434066) (lf 9224119716864478986262) (lf 137453853434066) (lf 137453853434066)) (lf 3178773)) (node (node (lf 125906229469349) (lf 9372026963314640552008) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964864197) (lf 891794094777597964) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9445732885817342951584) (lf 135250937036836) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457353)) (node (node (lf 3288703017) (lf 115459526115342) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534031) (lf 1062930883167813646) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727329169461) (lf 9002902928456405270596) (lf 68727329169461) (lf 68727329169461)) (lf 3506557))) (node (node (node (lf 82209907429036952849055752) (lf 7600842270470639566876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651925158) (lf 1098987171535028294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 7231925398996240449556) (lf 118211661586583) (lf 118211661586583)) (lf 2089087)) (node (node (lf 6107160605) (lf 9150566932148176764958) (lf 6107160605) (lf 6107160605)) (node (lf 8523341871) (lf 7748308125674411048968) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 108861718052886) (lf 16980353237) (lf 16980353237)) (lf 3326235)) (node (node (lf 12215238823) (lf 9372081028500401651824) (lf 12215238823) (lf 12215238823)) (node (lf 14362935495) (lf 1062939679260966924) (lf 14362935495) (lf 14362935495)) (node (lf 62129722466349) (lf 1062940778772906022) (lf 62129722466349) (lf 62129722466349)) (lf 3277139)) (node (node (lf 32439284441139) (lf 17248190484) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 1098968476816801806) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 9003074065242245660740) (lf 139104664330421) (lf 139104664330421)) (lf 6641530507245635469328))))) (node (node (node (node (node (lf 2617319431) (lf 9371648630159615164432) (lf 2617319431) (lf 2617319431)) (node (lf 102816619602099) (lf 1157516373765963798) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027399313) (lf 11140382734) (lf 14027399313) (lf 14027399313)) (node (lf 9298262528114529304756) (lf 13288161350) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1220629) (lf 8043591149838238384156) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 141301337702474) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 8707664924895688933396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114816759)) (node (node (lf 155037179789340) (lf 7896026211044618059816) (lf 155037179789340) (lf 155037179789340)) (node (lf 17114325179) (lf 747672309900558344) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 10066935830) (lf 1826911) (lf 1826911)) (lf 3408159)) (node (node (lf 10920724719606218145800) (lf 10805583946) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12101424440460528091144) (lf 1098969576328445964) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 139104396091621) (lf 8707809049979369701414) (lf 139104396091621) (lf 139104396091621)) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 9298275985030361579536) (lf 40134926016521) (lf 40134926016521)) (node (lf 93091568025198314593337364) (lf 1062939682818326564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 945864778902454286) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144050661371592886) (lf 9224434995226674561094) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 954862087519273109) (lf 9371864809538799108124) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622809) (lf 17248911468) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 1062930883168256020) (lf 14564384981) (lf 14564384981)) (lf 3187075)) (node (node (lf 4228112407) (lf 9372026949020989390894) (lf 4228112407) (lf 4228112407)) (node (lf 1564861) (lf 7748524298456525225992) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 747687703063347236) (lf 17114587343) (lf 17114587343)) (lf 3162419)) (node (node (lf 1433773) (lf 91270269943820) (lf 1433773) (lf 1433773)) (node (lf 1486237360290627659) (lf 1062958370958917644) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 17114456239) (lf 9002893911361545863218) (lf 17114456239) (lf 17114456239)) (lf 3441009))) (node (node (node (lf 42334217707533) (lf 9371864807339775852568) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322458773) (lf 1157560355305472038) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319253) (lf 1126015363751493646) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204578857147) (lf 1126035154961088586) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 118208171548823) (lf 6862972508620426952734) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124085) (lf 74771756843016) (lf 4094124085) (lf 4094124085)) (node (lf 8255168603) (lf 7748371183765775745046) (lf 8255168603) (lf 8255168603)) (lf 3244301)) (node (node (lf 1319071) (lf 8043681238323460374586) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 137448081276936) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 945846087204814884) (lf 2105567) (lf 2105567)) (lf 3506497)) (node (node (lf 1062952877965025444) (lf 137449758998540) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323589) (lf 16778215436) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846348531) (lf 9224317890641246437426) (lf 16846348531) (lf 16846348531)) (lf 3187075))) (node (node (node (lf 1187857) (lf 9371657643955939688476) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 1126007669787672644) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 7305649324896429572116) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672121417788) (lf 9224480052113669275756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094462613) (lf 9150422816960100646942) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091061) (lf 6051198663690790535176) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 8707664925995200561174) (lf 6241820749) (lf 6241820749)) (lf 3277079)) (node (node (lf 125356406571173) (lf 9372026965513663807564) (lf 125356406571173) (lf 125356406571173)) (node (lf 1630279) (lf 1098959680723648524) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 97867675353126) (lf 15906676901) (lf 15906676901)) (lf 3244363)) (node (node (lf 7583703057) (lf 134151224066062) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 882787994900283406) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 1098986069003157572) (lf 139104664576213) (lf 139104664576213)) (lf 3473791)))) (node (node (node (node (lf 4764852231) (lf 7526983229984559317008) (lf 4764852231) (lf 4764852231)) (node (lf 1089973376620331187) (lf 17248206870) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1522266157846528083) (lf 882803388063301646) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440148023) (lf 1126008766681661510) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46732801187861) (lf 7379535384781250838556) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 134151224066122) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 107762072190996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114783935)) (node (node (lf 4093878293) (lf 9372026945722454507560) (lf 4093878293) (lf 4093878293)) (node (lf 12819226783) (lf 801715505429102600) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 1125982378402594838) (lf 6376087583) (lf 6376087583)) (lf 3260709)) (node (node (lf 92919941079177) (lf 725160912994074632) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 945853783786012684) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057627309) (lf 129753513033766) (lf 132507057627309) (lf 132507057627309)) (lf 3318163))) (node (node (node (lf 9740205152083120300038) (lf 6641530511643681980440) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 134702591025331) (lf 1157562554194542628) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158293) (lf 1107994367903711246) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125068344) (lf 14093533258) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 47830836387863) (lf 8043744272225569259548) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341811) (lf 17248977012) (lf 4228341811) (lf 4228341811)) (node (lf 14564368585) (lf 8707809040083765051412) (lf 14564368585) (lf 14564368585)) (lf 3293443)) (node (node (lf 6375858207) (lf 9371864822732938641460) (lf 6375858207) (lf 6375858207)) (node (lf 2105535) (lf 9224263824355973709832) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 97867541135396) (lf 778329) (lf 778329)) (lf 3326259)) (node (node (lf 1417261) (lf 108862456250380) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 115454224449548) (lf 1679437) (lf 1679437)) (node (lf 17047339182) (lf 108863597101106) (lf 17047339182) (lf 17047339182)) (lf 3539313))) (node (node (node (lf 1207006484530069517) (lf 6346391615862070296604) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 9002857885867424645268) (lf 945853789087875122) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 16778215438) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144052860663513274) (lf 137453047332946) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 117658348617879) (lf 7822230222052832739358) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094074925) (lf 1125974681820692488) (lf 4094074925) (lf 4094074925)) (node (lf 8255135819) (lf 6567788570245471715350) (lf 8255135819) (lf 8255135819)) (lf 3244303)) (node (node (lf 1351717) (lf 8043735281518988918842) (lf 1351717) (lf 1351717)) (node (lf 178125984563269) (lf 108856348885004) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105565) (lf 1107975676206071844) (lf 2105565) (lf 2105565)) (lf 3227973)) (node (node (lf 1450159) (lf 91270269943822) (lf 1450159) (lf 1450159)) (node (lf 129756332400836) (lf 1126034055449444364) (lf 129756332400836) (lf 129756332400836)) (node (lf 16846315699) (lf 137450899849266) (lf 16846315699) (lf 16846315699)) (lf 3309947))) (node (node (node (lf 26939175854089) (lf 9297915703657241051164) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 945864778902454305) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 9002749779680795328532) (lf 119311441748119) (lf 119311441748119)) (lf 139105067245757)) (node (node (lf 101715094446217) (lf 7600977379558972555294) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341815) (lf 666607516607741960) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 7748515298953851863062) (lf 6241755165) (lf 6241755165)) (lf 3473689)) (node (node (lf 2751782919) (lf 9372026969911710318676) (lf 2751782919) (lf 2751782919)) (node (lf 47834057990151) (lf 82468338319372) (lf 47834057990151) (lf 47834057990151)) (node (lf 1099008066820014244) (lf 107763280150566) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391821)) (node (node (lf 16174686383) (lf 738678859507204116) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 10066509838) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028053) (lf 8707809066472044118084) (lf 139104933028053) (lf 139104933028053)) (lf 5829855753602429288464)))) (node (node (node (node (lf 1122313) (lf 7527055287578597376016) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1107967980363235350) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 891820483057057806) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672215) (lf 9076743949046417866822) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99516339658901) (lf 7896044218846057807900) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639145) (lf 14094180434) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 891794095046443028) (lf 8120901719) (lf 8120901719)) (lf 1056893)) (node (node (lf 85837127663781805736230924) (lf 8043618180232095678508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516145) (lf 882780298721918984) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 9076743922658138800150) (lf 8523603999) (lf 8523603999)) (lf 3424553)) (node (node (lf 101716168319113) (lf 945844441561317384) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 891820483057057804) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063399366860) (lf 9076861025044543668262) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3473761))) (node (node (node (lf 110512261243017) (lf 6862900447727854010392) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517816152213) (lf 891803996489564198) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 129749620441102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056315) (lf 15838576714) (lf 2056315) (lf 2056315))) (node (node (lf 47830836371463) (lf 9371927859933582409756) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685107379) (lf 17249026170) (lf 12685107379) (lf 12685107379)) (node (lf 14564270233) (lf 129752305074196) (lf 14564270233) (lf 14564270233)) (lf 3416479)) (node (node (lf 999903581619609750) (lf 9371846809433940754486) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 2105533) (lf 1125974681821200392) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 107763145932836) (lf 729169) (lf 729169)) (lf 3506487)) (node (node (lf 90673421238059478307602444) (lf 141301337702412) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 14093533196) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132188794928) (lf 1062947375842672690) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3342709))) (node (node (node (lf 43432789811215) (lf 7526983236581629083676) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258007) (lf 1157560356110778418) (lf 65424633258007) (lf 65424633258007)) (node (lf 9002984002601856041108) (lf 1126034055449444366) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072701) (lf 9224471030620763357266) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 9371765731446508404766) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 891787497707782152) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 91269531746326) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3457297)) (node (node (lf 160532187676709) (lf 9298140900131284402234) (lf 160532187676709) (lf 160532187676709)) (node (lf 125907840344261) (lf 129749619949580) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777825) (lf 9224317882944665042980) (lf 1777825) (lf 1777825)) (lf 3342663)) (node (node (lf 1564847) (lf 108862456250382) (lf 1564847) (lf 1564847)) (node (lf 1695823) (lf 81368826675214) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 7748524331441874059332) (lf 68727597867093) (lf 68727597867093)) (lf 3416479))) (node (node (node (lf 82208726765350394861289480) (lf 9297933718055750565916) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802505322647) (lf 17248600134) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 8707610881700160389140) (lf 122609976631495) (lf 122609976631495)) (lf 9445872513900345000124)) (node (node (lf 7969822190145161576584) (lf 8043735266125826129950) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309023) (lf 6567716504954852261896) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 9224254824853300346902) (lf 16980353243) (lf 16980353243)) (lf 3244315)) (node (node (lf 100617059377319) (lf 9372026973210245202010) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 1107967979624251404) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 9002902911963730853926) (lf 1941613) (lf 1941613)) (lf 3162451)) (node (node (lf 16174686377) (lf 945837291111456788) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 90164919828494) (lf 5436416017) (lf 5436416017)) (node (lf 136905641074869) (lf 134153572876356) (lf 136905641074869) (lf 136905641074869)) (lf 5829873768000938803216)))) (node (node (node (node (lf 40133852209159) (lf 7600977371862391160848) (lf 40133852209159) (lf 40133852209159)) (node (lf 64324987412517) (lf 90170758610980) (lf 64324987412517) (lf 64324987412517)) (node (lf 133055269994707) (lf 1098986069003108366) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204310192311) (lf 135253218738246) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 98966516727957) (lf 9297996768450533867548) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416622745) (lf 1157559258746617938) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 9002902902068126203924) (lf 5973385241) (lf 5973385241)) (lf 2105597)) (node (node (lf 120958896832669) (lf 9372080991117006307372) (lf 120958896832669) (lf 120958896832669)) (node (lf 466993) (lf 9002893888271801679880) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 135249997512726) (lf 14967070879) (lf 14967070879)) (lf 3457325)) (node (node (lf 828755251310133384) (lf 1098966828892192776) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 972891882211819656) (lf 1126007667169984524) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1135037413527748780) (lf 882803388466102322) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3244397))) (node (node (node (lf 109962438312073) (lf 7895963151853741735960) (lf 109962438312073) (lf 109962438312073)) (node (lf 134702591025301) (lf 11141390374) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206611) (lf 14093533198) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827243499579) (lf 1099008059235991626) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10256777031044749778950) (lf 8043537107742221467678) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 138001528610995) (lf 74767730311176) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241869899) (lf 9003074038853966594068) (lf 6241869899) (lf 6241869899)) (lf 3547567)) (node (node (lf 270367) (lf 9371927874227233570870) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 9224317867551502254088) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 108862657576996) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375425)) (node (node (lf 15906218149) (lf 134151224066060) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 1126015363751493644) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 115460666966066) (lf 16577896691) (lf 16577896691)) (lf 3449251))) (node (node (node (lf 9961448981879765196806) (lf 8043492070646436053020) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 101717107957927) (lf 1062957275004371012) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641470487) (lf 7748308132271480815636) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727732019261) (lf 137454792163436) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 84628054252200188107210772) (lf 7822257243650597011486) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 1098953083653832712) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 7231925400095752077334) (lf 6241869909) (lf 6241869909)) (lf 3277077)) (node (node (lf 125906229502117) (lf 9372081006510169096264) (lf 125906229502117) (lf 125906229502117)) (node (lf 116561924391109) (lf 81368826675212) (lf 116561924391109) (lf 116561924391109)) (node (lf 1990885) (lf 137449960325156) (lf 1990885) (lf 1990885)) (lf 3490121)) (node (node (lf 3288702993) (lf 115457378631694) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720590862) (lf 1098959680723648526) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1675407239156768852) (lf 9076689904751377694788) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3539325))) (node (node (node (lf 96767761850504) (lf 8043564128240474112028) (lf 96767761850504) (lf 96767761850504)) (node (lf 9076653869361651925142) (lf 1098987169387544646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 7305712375291212873748) (lf 135804116164759) (lf 135804116164759)) (lf 14093889002893577470014)) (node (node (lf 6107389981) (lf 9298140884738121613342) (lf 6107389981) (lf 6107389981)) (node (lf 8523341855) (lf 9224047651573859532808) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 8707754997987748134934) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 1384489) (lf 9372081032898448162936) (lf 1384489) (lf 1384489)) (node (lf 14362984647) (lf 91264431472652) (lf 14362984647) (lf 14362984647)) (node (lf 68726792233005) (lf 1098969576328740902) (lf 68726792233005) (lf 68726792233005)) (lf 3293523)) (node (node (lf 1378133375436881971) (lf 1062938032678469652) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948559) (lf 1125990074983677966) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618513108) (lf 9224434994127162933316) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 6862891436130552741904))))))
set_option maxRecDepth 524288 in
private def p28026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2104446893709e20b643ac86b70faa199c26a893f099a133c54347598d3a1a8c4a083f50d42250c14981430d2615542a386eb0eb21eec06f83850c5a02a4233860b091624f204bc5770d3a1a844a186a312821a7c4a286930ab20d0c1a08097111a13c416c8f4d0cd20c7c14882930faa242442086b70f4a16dc1fa83f9126e206c01b8084812f24d404386a30aee1a74350894312821a4c7a8862f0f761ef43e186b70d721af43ea87a70de2025c420814301c6005c7a9881b1eaf079c1fc85b6812f1a7c34e89450d26026404b893b125213a47aac2d30cd13d46149828d1082025c494493588321a742a78343066e3d3c49a85770d3a1a844a186a312821a7c4a286930aaa0d0c19e84f105b219a47a687d5063e0a4414986b7121221043d280f90b6e00dc1fa89369e9f1a7435089430d3e25142aa854f0baa175c22a893a9e9b0b64278862f0cd2235e3dd853d8fae1f5220cc6a30d3e15dc34e86a1128625044a286930a9e0d0c19b88d712120a440f28419010e14f47a6862f0f761ef435b86b90faa1e9c2db85350cd20b6449a4f4d8832021c351869f0b2e1a7435089430ab215541a1833d092e127425084a5127a24ec49b884106aa03d423e839a8a7b1064043869f0d3a1a844a18945067a0cdc2ea85d91252280412644198d3a1a844a188d712120a44205869f128a1a4c2aa8343067a3d3c49d8f4d1ea2106431785d9125214f44cd8f531036008c420809b01f13d4e2ac83430682021229ec69d0d4625040f286a112860a442bb8693002e062438b87190d721aec3d386ef0b6e14f41fa83f901c624dc40d803310811066349869f0d3a251435089430816235c48482911e9e24ec24b893d083215827a8c69d0d4625040f286a112860a442bb86930ab20d0c1a087bd0f821ae435d87a70e3216dc0c483f9002e021440d4f4f8bae1274274862f086a3c443dd4f4d8d461a7c2cb83af0b3206bc34e86a11286251449d89fd088e11145578a5d0bb23d2e1a98f498eaa3d1e35a81569e8b1c447a1c78f0ea528062e8856091af1a8c34f85990d3a1a844a18945067a28042b085d11de224a42ec88d69403170c2b049e98f7e1f62379c6bf0de524d6090888c92431a7419b854f0686048444689c1021a280246bc9c10d3a15642a7834306820cdc08f888d13d23ccc04188d7103603ec0218055126a24540d289209d0315ac2e28e809e8310543bec0010efa1e8c3564f3f81b2000401886a50d831f1c3604f3d88fa0dfa79dc22502ad3ce626484129e6f1a8c34f85969e6b13e408f4877860a04e216bc2d7059a0b2443b42d790e20b5c44f4f2788063c9a789cf13022d3cce197854702713cc639882289e5f07ac0bb81a09e433c8426a4f2d8ada0592795c5c10ac13c9e1aa839c9e3f146c7938f1e9dfb1a8c77e49ad935626b41a24f2986aa13ec1e645bd8d4616f2793c4f309ea0d92792c6a1096a18d2791c74106493c7e1fe8f1f0ab93c8620e841f0b9a1362783cf07064904d60a381349e3f0e3c1f24f1d98e215cc64a4f1b8b96084a78cc6bf0f393c5e0bb827a9e2b1ae43de4f138a7e1bfc3eb87928e3b1f5c38e45038292140c08f4f118fae1e0a3ccc6bd0f3214fa787c2d71e113c362a183e49e1707c477a4f0989da15fc0db83c50e421dce3cd87729e0f1cfc3f0c7e30fc11b963e486e49e0b355c2658d509e071f5c398430386020c0c0be4f0182123bfe3bd86f78f721bda77ec4050b793bee227824a9df30afc1348a2f8b9e0852516ca2d145e0d1277bc14b1dba15541a24ef582b2068a399c7bf0e653bce2e385609de30564777c2e304953bb617181f1068904ce0a381329dd70d541d04ee9828e052c41a4ee78d1616aa772c23d031a05923b3c4150ece1b92771c4b31db93b8611b809e9dbf15942b040f7829612dc07b4edd829603da76dc147060a04ca76cc3ab1daf1c4c3bd4ed585b23b12769c7b90d9d3b462e58eca9d9f15b4766c5cf0ac11ce63f187389d9715b42b04ec98d0e18a2763c6870b511a1634a86849d8b1a5c2788325022e1d04761c7d70dfd3b0634d85b5064a1ea43d587449d7f1a5c34d85809d7b11142104ebb8ef61f2e3dc87ca9d7317142e58bcc9d6f15ac2b04eb58b9615823c4c7e30f111dd63f187748eff104c3bf85e50d621ed2759c24702cd1b9e3d186e69d331a7c34e8e991d63173c161864e9d0b3a141d646ab8d560002757ce830ded1abe00086b10d5d3a660b4869f0d3a153c2a38eaf0b8e193474c84d49d5f15cc55946f5824a042403286f50d9b1f243664ead8ab2151c1f28eab88fa03523b3c7c90ef11c4e3dc87668d6b1ad43894ea99cf61dda74fc6a30d3e3a7a739c0011ce6055a36ec7c70db93a9e08681069d4b080c74d84129d471e3c3bf4ea18f461df274fc1bf0b313a7620a82051d371dfc3c7872c9d331a8434e833d065e1884311847f04f53a5e0d481669d2b043404a4a1984a62862749c25504093a463938e8f8f8e1c2a746c21f04051b163e386c49d1711140524e898d421a7c22385fe8e571e8c3954e8787563a1600087671d071ee43554e818d421a7c11c86009cfb39f41a7476b8f1e1daa73fc3b5075539f63b18e7b8f8e1d3273cc6a10d3a11ec3104e7782aa39d60008e738e161f1c3524e7183660ee4737c10d00a139b623e84229cd71a8c34e81d50b55) (q (ReplayFast.packedGroup 6 0xe2c09041e59cd607921b5c4111d3608020f2c12103ca3a0430183f483cb0dac2238419073a0484351869f0a9e0d0c19b86a7006a07942af85bf0bd6165c3ae857d01ca21022bec5550a8e122c2be87a683cb0dac35386b103ca1822358c6a10d3e091c2b586008c130484351869f0c120e2c3ae46a78d421a7419e832f04f609f42df84850c410dae20c85590aaa0e6c1b5457981ca03421b5c44708320e7409086a10d3e15542a3833d065e180c1b585790ad63a044268601031e16fc13e84870eba00d4559857d8d461a8434e88288af3180c09083f5954e0e2e1c5876086d7111c2128247013600fc0bf821707ea1d845308a79153628a40aa870b0e221a9c35886a50eee1d4c000841106d60d421cec1210afa29743d486030aaa15641ce8579154d1ea63e0899a8af31a8c34f869d12be15e44ae47618d461a7c34e8761103625f23aeca5315760cf4197875c8afb04842ac85550742180c3d48847154e15f4123888d0af21f5a2bec69f0d3a213444685790afa0e2c48f488d8d461a7c34e897d07161d82426c56b02c9211e1a0832f066e0cf477b81a30342091c2b5816706fa03240d3817c8f53153c1a18341067a0cdc3d481a3048e210608f809e8f5315642aa83a10d3e1a743de8aa70af2257c42687a9122120a6414857912f6183c4b848298d421a7c34e897f0c1e25ca40dc57d123d1f5e34f869d0d4625f42ac834306820cdc04281c71052247c023857d13791d86351869d0ec11f061c18a768f7b1a8c34e884b121e25743d4c02913351e9e52b8a19148d1d862bc857f1239106622784188eb30cf419b8efb04911b6e7a281548d7f1afc36d412182421d641a08337038e1d823d2c18514811d863ac869d0d3e25ac35189670f7a246a3aeca4304fa095401a41218eb21a8434e89690d3e25ac3518967154e15ec48d81210ad6057c55785d9125d04863ac869d0d3e25ac5538121155e196455b85610b8e1d3655985731cd62902090c5610baa1a7434f896b0eb22a9c0a786a112d215542a78343067a0cdc2e085c3156e1d7432f892f012e1d34227812113fa05941b088a70112211c01b80f88e9b10941468a990d2615542a7845314ba021c1a982290e9a1cc435386b70eee1eec20884970c5d1d762e18a990d3a091c4fe85eb083225842168a5c8eb31a8c34f86090eb2085c34f86a30b3a06bc34e86a112d225ac55785d70eba3cdc2b28a251e9629723aec69f0eb21a8c2ce815f1e6d1d6634f869d0d4225a44b5892f0c061764557471b869e3d140a946098ac6165a301c5631e6d16de37f87d70dd514de35d87a887eb15641a1834107160564041803c87170d0419b81c683cb1a8434e862283c31f0404cc7ab0eb9025e304855f0c0500d635186a10d3e1a7434985550a9e25144a08943006a24dc1fa84a10eb21e94446884102860a4c04b891503c215ec2db87a70d721bb43ad881b01c614dc1c540978d3a1a8c4a080970d3e25140f280988a6f0d1c043845a83cb206c34e86a112861a7c4a285370bb224a4446884105261a8c4a08035126e12841fa80970ab2153c1a0833707aa071c1a3814f02b20e2c484876103ca062435f871a8a6f1a743508943111a210414987a50d46250401a893709420fd404b869f128a1a4c2ac854f157218bc2bc87c112721aec3ae881b0a6e0e2a40dc69d111a210401a8937002e00947a9881a911b1d6434e86a1128600d449b84a1012e1a7c4a2869306820cdc44689351242021c04d892905a60a3431787bb038e1adc0a78f3092431e944908935911a1e943ac869d0d42250c34f8945067a0cdc2ec892901363d3c12685d103520852446c69d0d46250404b869f126a25123d2c69d0d46250404b869f128a15642a78aa70af224e41ea8759089e1a744fe854f06860cdc4dd8121021a22323acc69d0d42250c01a869f128a24ec2eb87a50eb124d648a87bd8af62a9a3d2c3630ad22aba3acc69d1276153c2ac80970d3a1a7c4a286a3128200d449b875907aa24e23acc5790692298220cc56906c900d604b869d0d46250434f8945013200d400b85590aaa3bac34e86a1128610644848291006a005c04b869f128a1a4c2ac85550a9e0d0c19e893b0bae1274274862f0f761adc3c18f531036008c42080f9010e10dc29bc3470795106601a801706820cf41abc1a1013b07540be4035812e1a7435189410d3e25142ac854f083215e449c8357006a02741e543578d3a1a8c4a0869f128a15ec48a80970d42250c1a0833705220a34484892902b2071a01ac99b0d3a1a844a1893b093a1a7c4a285d70d2618bc3e086bb0e321a8c4a084190af224e42bd8915012e15642a78341066e00d41ea81c706ae053c55781890c1205644844419812e2a9a01ac1e503ce242401a881a813b025c34e86a312821a7c4a28355013324e42bc8aa6812f1a7435089430d3e251435185590a9e0cf419b80970abe15942b38563155e1764494824b042a06a41e6859c812f15dc34e86a112861a8c4a0869f128a1a4c2aa854f0a8e165c20c80970a6614dc24b849d0942129449e893b126e21041aa845108a6175404c809b111a180416c85bf0cd2122c3ea80e50d6e3d4c3d2881b03ce16da04bc4190d461a7c2cb85770d3a1a844a189450d2615542a78547126a021c04b85d50bae176449d892908a2026c04e834706aa) (ReplayFast.packedGroup 6 0x25ec16c806d0d6e1f542788693006615dc33485d712de02141aa87a6806715642a783d102420d64019812106820cf419b832f135a26f41da89b2806701b435b8071010a00cc09086a30d3a1a7c4be86a112f615542a7833d066e07942ea85d9126218240438455049a17441ac89bd0cb21d844e481a90c9d0d66351869d0ab20d0c1a083588c131a74351869f12fa01b435b81210dfe13c40a0855906860d0424bc6d706b3011406341e580e2021403686b700660d643ea869f0d3a1a8c4be82d909e21a844bd86930cca125c488884b094a079224bc6370d3a1a8c19b832f13823a0416288291351079634e86a30d2602141ac8071002e0504350897b1222212c14980e10de21af43e1862e806704843ea869f0d3a1a8c4be82d909e21a844bd869312de175c24e866903ca00cc144c56d06c907963c186ff09e2050436b83bf086d00ce351869d06820cf419b832f0116212c0198825008a26cc1da89ac813715b41b14085923601c40a7806d0d6e1cc437f869f0d3a1a8c4be82d909e20504350897b0ab20d0c1a086d7013624c404280c781062092042c6a30d3a019c02180851239026e2ec828d045102160ac803c80e301b435b86ff0d3e1a74351897d09e20504350897b0ab20d0c1a08085104a01c44b782890baa176449880c70dae010c48e8159092e25743de809b03c9125e34e86a30ab20d041a18085104a1a7c4be84f1028201b435b86ff05121754350897b0bb224c406386d7008a0484038896f0aaa3baa063c6a30d3a01c44b7855906820d0c04288250ede1bfc34f897d09e215542a7833d010e031c07c845b10960d1c1aa8121008a0fcc24b83c485131a8c34e806d0d6e01c44b7855906820d0c04288250faa1bfc34f897d05b213c43498555067a199433485770512021c07c884b011224c406383a106aa048402284978ec2262c0ac8023121d031e34e86a306860cf42aa808701f2212c04489310ab20d04042882512ba1ef4063815900862472144c6370d3a1a8c2ac834106860214412869f12fa13c40a0854f0a8e1b5c022812107aa0d544ae81e5089e111426b8a9f099a25da0f2c69d0d4615641a08343010a20942aa833d01f22644012884a80e31a74351855906820d0c04288250faa1e0c37f869f12fa0b6427881410d4225ec349854f0bae1274334857700e21b5c21b8045068e0f5409040718d461a742aa8343067a021c0458070818f1a74351855906820d0c04288250d3e25f416c84f10282155419e81171316021c012807181f2212a036c69f0d3a1a8c4be82d902821a844bd85590aaa0d0c1a086eb121224c4036884b094a0a4c07080df002e022c042896f104a008c012890f12ba01c40a78159123a010c1d081df068e0d5409083f31e1101c61a0833d034501b634e86a3121224c43dd86a112f61a7c2aa8343067a0cbc03680f50f52026c50a896f0476079424e8071051200d413f85bf0f4e15a42ff407186860cf42aa80f50f521a7435086a3122a25ea036c69d0d4615641a1834100da209404280e5123d01b634e86a10d4625ec0638971092e1e4c383869f12fa13c40a086930c120c541488289121e00d449080c501ca240c289853f026201c4036898a8c131eec34e86a30d4225ec0638971092e18243a0869f12fa0b640a08693064a24a43d4862b0c1e00d4062890305f60bcc49381ab12b524a63a081410d3e1a74351897d05b21a4c30483250f2624841a1833d0aaa03e4033803d0d3a1a84351897b092e1a7c4be84f102821a4c2ac85471252240c289853f07e60fb4090896d0f4e0e441f249298d461a742a38343018a00d4177887712b524861a1833d0aaa03e434e86a10d4625ec24b87930d3e25f427881410d2600dc4ae83f70a7e144c79989028c131a8c34e81df03b624740d38926818f1a74351890912621d0434f897d05b20504350897b0d2615641a18341018e0324481803505120bdc192891f01ca021441281e303be243c304891c923f27f448dc10d137524263a087070dd61a7c34e86a312fa0b640a086a112f61a4c2ac83430682176414689091096246c2978497093a12844b8896f12ba24a406380c9120600d417b832501062094490891e925315541a1833d01ea28540f2844f0f4d2486351869d0aaa0cf418b81e300d6243c09880371206031c76e491f8d3a1a8c350897b123612844ae849712e214bc375890910960a343a087070d3e25f416c81410d26269406380c9120600d417b83250262078c037890f006e262a48dc69d0d461a844bd828d0d3e25f42ec87bb122b1a4c31749118d3a1a8c0908361008a00cc4124909851a0504252808901bd229e0a184f101121b5a38cc7ab0e310fd60a183f4911b005c0d14847864a03843a186ed8f7e1bb2420c743064920a6159895a903718f44bb47e38d461a742d547d78286038c03e87c18dda1efc36a43cb8ab2153c0f28e890ac615a41e547a98d3e1a74351897d0d4225ec2eb85d912de026c49847358fc61cd23d3c5590a9e0f323aec7c30ea71e6c378470b81923b7236bc2d9022d1aee2ec8f548d631a8c34f86a78ac61662304c341067a3bd22bec53f08331bb43df8794873b1aec36b438b93d21e120f2c39d0ac62a9c1ce856303ca1a7c350838a87eb038c2db8116873b1a7c3518597154e1a8c34f81e50d42165c1c5c097048e))) (q (q (ReplayFast.packedGroup 6 0x24841a54a6187020dea52bc977069d294e00286ac948f0eb4521ced7082528a61f1848a9433132c49a4a15927e05e24fec25712f527a63be841093831b2c3aa49b386fe0df41eb8381135b39f41d449a987220d8a4d2c2930e9126461c6837a931706140a9497f8e120c924bec0e5007d25ee10f820092ef39ec000497584a205fc0bd497381ca00e24b8c0030d5d25be357872d040125b615c821292d70a5c13f49698b821954329868b0cde0d124b3c2210401258e2b6816692c309040b3495f8c8a15824aec18d04fd1a2634485a892b707440c5817892b301a4027494588c21194661494387fe07dc2de4941876a10b41a9493f82fe054a49ec25102f924ee3d583ad127311741eb837e926f132c1bd837d07ae117449ac3ad1dae1eaa498c3d7125f1c4c1d64929800a1aba493cea30e21246e10e891a92430e041eb837a923f170433686528f8f10b43e3491d800601a435586c7009d246e10089159d22055a488c5cf04da0852487c5c106b1242621584109207039405047c98f321fa23e3c4111d520d4a3dfc5c11d6d1ee61dc83a88f6708143d8c72f0ed91eae26584148f4f16cc29b87928f47050478945f987ee17e220cc143083112760a0849c8f3f0504762464b893e192a3cdc1411da91e3e24f87a68e831a5c3a046bb8d321aea3afc29d1dd91d2e14b8f168c5f1a64317462d8d3218b208bc141022d1a0634a86808d071a54341467f8d2a19fa03bc14500ed18ae34c862a8cc71a5c331407d828a01f203cc14500f116c634d85b081c7050c07140df8286037a070c14301c1199634b86648cd31a5c33446618d2e1982333c6970ccd16ce34d85b28e471d2c391473d8f361d7a384c79b0e111ace39e86b28e5f1cf439746fd8e7a1bf2371c73d0dc51b2e39e86ca8df71e3c37d46e18f1e1b82364c78f0d911dc63d587708e4b1eac392471f8f561c7a3c5c7bf0f151d6e3df875a8f3b1e8c3d946f98f461be236fc7a30dbd1e5e3dc879e8d8f1ee436346c38f921b0a3cac7c70f6114fe3ce853e8f271e5c29f47918f2a14fa3a3c7930a7d1d163c8853e864b1d1c19246a58e8a0c92000c6a500011ace35980008d531aa4000407b828a01ea098c13f02611d8634f87608edf05343b7460f828a183a46bc69b1ead22e62578f26916f052479a4877828e21da450c4031e511a8614e8ef081030534040407f829a01fa041c14d010504760a4811c8237052408d411f8292047a09dc147027503e60a580f881e7052c07940f5829603d233dc69f0cf518d635086348c671a8431946318d4218c209cc14702711a4634e86908cf31a7c33c46778d3e19da33ac69f0ce91af60a586bc8e870ba42814187830e0c943a187178f7e1c5a3a4c3250a7e3c643a4473f8e7e0c92433c3250e961d22356c6ad0001212e0348062905339ac520857514ed207e092881e904b1a7c34e8eb08f9b1e8c3e6481f899a23e2019c6a30d3e00cc4ba863b12a5206e0d285989033133c1d64817902e207c02e880e8fab1ef4408805d10311ef602b805911951ea64b289630af62462367c125001601940008e830d9d1e9e0a0808b051e038a2fcc02503be010c3eb45e78bce17e42b0478581de028a3c1c40309ea15722dac69b0b691dbe20380828ec317f427e86768eb31a7c15085f10c611d0616c86668d7b032414c86bc8e6315941b24707895214841fe855c8e0b051402284ef022d1bfe0a082d50086045a378c21f044a31fa36cc0011d5e040a36bc5c3088e108220cc293094a14fc20c80de8d7b12b407a46b986be0d8c2b283d08d6f159c74f418985220622349c5c91cf1192e04584eb07e918763cd86d88c1f079c1fc80788c13113c1b146038ad63aca24ec4f10dae1274334455588fa033a24ec7dd092f1e6c38244178b7e15821eac391007d0f2e2e2856086b315a42b04085810a22dc450810110cd021604288eb01fa25621a1c56b0ac6071a0f2c35507a904de2e18e6c82431a7c34e8650818f0e4401e408581fe03ec480407185663a72019c6a30d3a153c1a183370066047c45c4035872200ea019c69d0d4601c44b7803301521a8c34e85590aaa153c2a38343067a0cbc09b890301f603f44ad897709b213543258035109603d43d483cb088a27045328a91079a0edc0904071806602a434f869d0d4625f416c84f10d4225ec34985550a9e151c1a1833d065e175c24e8137120603f44bb84d909aa18dc20586650fb21ae43c28435010e022c07a884a80db081c16240358d3a1a8c1978547006602a41a1813712061a7c4be86a112f61a4c2aa854f094a0a4c05780ad12e200d420b848b09ae182c30e86370ac201b42ea85d908a224c42b682070eb101b616c84f10cca235c31540338d3e1a74351897d05b213c4349806d0d6e1f5403885770cce00cc48e86370d3e1a74351897d0a9e151c0d4808480671a7c34e86a312fa13c40a0806d0d6e1bfc19e80330d261a844bd87d500e215dc35d8931066e0b6433485d5049e021c36b855906860d0402180c680e301c42ac854f07a101c601986a30d3a0d0419b812100e2071c48e8761009226f2038c121006601b435b87d50dfe1a7c34e86a312fa13c40a086a112f61a4c2ac834306820cf419b85770c061aec498824f010e125a019c0330ace01c479b408592b6136440d40718d461a7434f897d0d42) (ReplayFast.packedGroup 6 0x5f27cdc46308213e663718754824304847cbc29902f5048601c876f024114ae1d0837c86230c4429581389f2b074c1a24f938ad6105a7c8c42b155d3e3e25a84b101353e3632886550b8219ea7c5c527061a1a427c4c3070d2107be2d781ef0b791c1e38385210136129c2ae47838a321e0a7c3c3b7069d3e160df85670b3d3e0e2928a0e9f0313245234f7f9ece19927bec167053a058a7bdc19702c93de6253848e9ee71bf43b64f49831e3d227b8cdaf0706368a7b2c4fb0ab93d260b182e302c90f4e24280d0879f0f4c2a683ce9e7f0a8c0664935899224d279bc51b0a42108a799c41f1eb6108a78fc1cd03ee05e23c1c4a90f053b8676b84148c2b0a6c7b186350c2a3dba1d4c713075104ee14b82dc81970c2c065852502753ab60ea8ead013a0c2c09c4ead8a5214ac2d742dd83e20b741a24e9f88660d4274cc4130dc61e02735c37707c92af60a6814b157927c608689f0944b051c0a58a24957b063c01c4ab78292052c7704aaf953e0d4a553c2c309ad2a7e7548412953315d4525459b8292052c05045998ba2107a280c5990b360b9c28086769517149409a4a618d0e18824a1c5ab0b5e250c0bc4a5d8b9e084a520c5cf042128b614d8634895712ac3194a0785c60b741988327042609fa4f1c47f0b92107a4e8c2a50c691c7638e81b49393148c186861f0d2112de25484b701a126f6242837e8b6f16dc06f49bb8a4a21da4bbc4b90c6917a62f48560927313d427d842080cb002c36686e500ca24e4061496999c610ac66f403380663cca4b2c03312d124660198e9e920f00cc54f478380661e0a383c0330e0d23160198f1e8ebf00cc3af455d806615721a2c03306891d364bb83508db71ad40a9469f866e23fa34ec0fd113d1a4e49384128a9f1cbc10145478db60d42019c6930d3e1a742a7854700661d32460c2ff0d0522ee37380bc8d271a4c55b48298a2e0bfc3a44033806620962e6856090431f8434147e3914a23c407d89488e9b135432881ab0fc51a8e42788c501fe2302349c8290d461a4c3a646a395162a6426486a30d3a39ac52085a913c60f5c3d4c00d1d091ac60028f3e8ab322ec48380af10790d061298200867b121413e433792ae03ec45a403380662a2a197c067018d00ce019854f0d3a1a7c2af864d0a8e135474c864f055212ec35185ab039216a41eb833d065e39ac4128f7113a204e413e86b11d5a281a019c3370ad615b42a7854709b200cc2ac83d112ca2ada19bc9bb0a9e151c26c8337023e00cc2ac83d106820cf419781c710421ea42678a2d139206cc439813901fa230a3d4c6a30d3e1ea2410c033066e0d040e389bb0a9e151c26c811f0ab20f444de8abd099e24644528043010620824ddc03313760ee4553496580661a7c5538aaf14ba19641da84cf12c9289613680cc921b132c20948eb9e2a1e423d2c38106a11cf621583508deb1cac10046b79d1e055a038c4cd00e11ac600586f48b63238446980b3106d165e31c88ea870f182c3404121831e00fa031c45d082900ce545882914c20f5c1b38f490fc607242bb86a30d3e3cdc4f186b71cd61d347b883a9144a290434981210eca1d8c0068a99156e1b347478e7b0992018c03383f7006616c43d6873d0b2e0d1c2b283870b3206bc4c545978b2e3d92019c6b706820cf40cd8a250fc61a8c019890d034a1e9435880c71ec93cde1d78f370aca3dcc52e4f6594ba3d941a94a6194c23d227bbc18f02c53dd611281549e933d242b287e30d461a7c0d385989e93165c7a48aae8b2f1a8c34f85590a9e158c1e685969e933d243a64f7395160edc4dd4f498baa297454588290d262a647b28f4906a22adc3a884c91d42104a7b8c8290d26153c2a384d49edf158c2b04f498a9e151c26a81208fcf1f9c2d9481b9e920d3a090c7e30d461a7c34e864d0242157c40d4f6d84a23dae39682048f8f0edc3e34f698ace15821f5c3eb1ecf14f43a34f65953210ac55747e78a6e1f9a4cdc18f02f11e963d2899a9ec70a6c3194f61810602040fa803e9ebf047408f82e501453d7627f82df023d3d6e27984d89eb3173c7a84a0f861e04e2506ca0f141a0d12365c6cb0ed93d5e29e8f229eab0ed41a983ab084a12ec2104f5384a205ea7a8c23704253d3e1ff85bc9e9b063412f817a9e9714a409c4f4580162aea79ac6ad0df20412799c2e303d20d124dbc6550c9e13dc74449b5936e26d41a24ee783b23b9a798c42b0bc93ca612a820094cb121c067434b86961d3c38983a907ae29941bf496d8b9e08c44b64f2781ca028a78cc3ff06f53c5e00386b29e0f3c1c3414f138e260eaa784c29d03413bee11c8210953715cc54d494192ee25021a5c34b07020df4532c45d14c93bde22e84109de31044776c38108ba0df276ac2970d1609fa762c0050d553ade2b88d3e9d670ed41a94abb8d56295c3898aba9d630814757c72b0d593a7e2e68421083e11b454f4e9b87c22642748c6550c9a0b8433d4e8985ce19ea559c5cd0842107c1af84d315653a0e12b820494530dec514837c850b0e441be4281850a0ca414043d987b21d1a740c4bb0842109473cc97706a51106220842098ff0d3c55dc92107512ae604c8792956712a42474a9f89a2134c2ae4a9b8ae235d2548c5731add2a1e2b98d8494f3110c20f4a779cf60d3a532c4110ef61ddc3898e7b0752)) (q (ReplayFast.packedGroup 6 0x23443e4814d102204f439982cb10821bb4192861d11663fa447d84970e7e1ce443387870fbe0cd42a8857b0cf617542fe88f709d622d604580e30e0a10dc00c8a568af708a416580fb041e051c0a4883b11fe1d0433285d90af6175446886a30d4207ec15a48b3804a0fdc44bc0e30f1b043403e4733828e1a6c32fcfe911f50c660a3822901f6156c19f83190d3616f447d43198452051c07d87c9029a204404482cb027a052419284970e0a1f8c2ad855107a108a63e4833b029a051c09e8149066a154419f814b10be20141798319116a19ec2ea865f0be217bc44380a7115a0b1c145808d093e26143c5886d1fd222c40f388410dda1ccc0718229002e053c0d1478b8046078c7d680e28cbf154419a8149063222d433c867b0b82051c42f82f30f92156c19f88b30b7a22c432f82c7110e19fe2fd85608cbf05240a6880503ce129414986990baa04f432ec8670f8a18ba289c7bf0335124e30686808633051c0a4885f05e61f24166831911660a4c0a4814d100a04f42ad833f0b7a22c40f383f91d810c661668697028e052442f82f3029a20143e4820f0aae0cec09e855b067e0c6404285bd0c6618d4458860b0baa079c33f87e50fd614f44338665051613a444384698bee22b218cc6570aae152419d832d06321a4431885c10ca50c660a3814910be1f24107814b0c32185c44580d3015a1a1c50d420f8a92051c0a483350aa20cb40a586370cf2124c34883190c26186430b80d308d2144c15987c90cba03ec19b88af111602e4107465d828e052c0698551066a18dc33c88ff11aa23e4059820f9422282432c820f1d52284a289c1470296154419a86370cf2053409e81490ab60cfc471881d12ae2264421895112661a5c27882d90932144c14382f70b7a254c0f383f90e9111a631b8549065a1a443058551066a19e40a3813d0296130426684c70c5620c434e86970cba03f441b85b111c212643c8878b08d1197634b81470296034c0a6813d029221543ff8889112e02b414382f7093211a4508878d0f12197c379873f0e8a01d4070462b828e052431543198926154419a86370cf2051c0a48fed063218ae08080ff0c7a219218cc6370a920cb4348860b029a052444e83190c5620dc07e87ff07f20fb444d85a1112518ae41884a50526154419a86370cf21a7434b84c70982053409e81490ab60cfc3cc87c30b7a18ac32e87491fde03f43ff81e711353fbe0a68147101a079c47243198aa20cd431b86790d3a20c42a4832d0d22182c7f78318913b051c0a488e701fa227234ec14702921a727f7c14d029220dc07e82fb0ffe21e41fc85a3113520de0a68147101a0fe41f688e50b422372418c1470292052c41880fd106d0c6618b83150632131c2608147027a05242ad833f094a1e643e187ad0b7a18ac32c85b311ca03f444d4fed8c6e152419684930d22182c2a883350cf205340a3813d0ab60cfc0a585bd1fe23fbc471881d12ae210c4aa89530d2e0b6414984a503ce0fe47f686bf0de6219c09581271fe7183c08680de9fdf05340a3813d055a0ac43e480fb11fa23fc4088fef11f53fc60a6813d0292052c44c88b51166201441988b1055a0ac47f7c697052612940f383f910ce3fb63e287af0c5619642d948eb916603ec47e483b81f613c447f47c9828e05240a5883b01f620ca342c69905261294475862c8927154419a86370cf205340a381490ab60cfc0428fe51fc6207424981e71fd5124e0a488990aa20cd431b867912ae13c416c814711c6145c17f8695027a156c19f849310ce1fac342860b0f923fae2de89528f9304f40a58843029a20742ab833b07f21d24252863312a9124e0a388e30a2e0bfc0a58843029a207434a8557067604f41438293051624cc4aa892d1fd2254c1fc86331fba182c30d894f0d0a254424987c89fd3156c19f85bc9fcf01ec1ce86a492ff02b4143897f02613f960a381490c7e18ec34f4fe3828e052431c869d8d3a23a2754c5f50ac134e614a828298df0dec1bf838108ba3aa2632cc6518de10b469c492f925e1dea632c42b085e3192202c3a1080a100c2ce4fe1856e084a295cfdb0a553f7e25980f89fbb0a842fb86349fb70df41fe837e84930b8c1244fd98b7e3dba7ebc5c70ca93c067d084cd1e013f562e0866b0ca53f4e07f82029fa31db41d64fcf884a02927e6cea11f8d3f2e1098295042904ee1808167027621327e4c38f06c53f1e21684129d77104c75d86409f8b17047b74fc38366054a19ec33b028e0cb40a580cd067a033a7e0ca750aea28fa7dfc1d50b593ef62328e9c9f772a042b98a369f7315d42b88a449f6f10b45574fb58cb21dfa7d9c38100753ec620f85f30c4115560a3814b0aa93ebe51e857514e13eb637688408b6f0c4c18a85b7022d3eae16c8664934315cc4d04fa9811602242a34fa78ae627127d2c29d052a05ea7d1c55f05c60b9c2cf4fa1899a10521d4c00f07b60ea43554f9f807e00e425484070ab91f060f383f90b69124614984a501c21f0403d448d8922150c2464f2f87620ecc3c84edb852e3cba182c2930c55032e2e880cb042a3b6c182813908f23e7a065c5d10616032c09c8f9f8a3e108a7cec4cd082512be25784a706f93c660e281c306893aa620887619d520d42383c2e70ec113ee1bb870706c213ec04d4efd9dfa3c642de427384e6) (ReplayFast.packedGroup 6 0x197a3f4c549065a3f64348478f8f1e255234fc14702921a7a3f2c55706760cd42a8808701160224126845512551f060df81ac8f4f3a5436e80008f1f051c0a488ea8f17051c0a4893311a603f444445918b22257a39cc6871fad19fe0a6814711e6208c02a89248c7b172423d84228bd3079c2d945b583ce0fe43d34597894a2692289c33b067e0682147c28f0f150be60ea8178841f3b841d54189831218f431d89008313165c47141778aae0cec0a68147027a052419a85510296083c0c48177020203fc41587f71fd2218434d83f90cfe0be4042873905ea19e434188650fca1f8427182cd0a7a1d1433284a50baa18d443142f98cfe05240c48177020205340a380ff0fee3fa443083f90d3604f419a855105f21f043d6879909c6137c432851310b50be60a48147029620ac24c84a510ba185c43141e58bf617a20bbc14d028e156c19f8177101a1e3c2ad833f0b7a051c0bb82f9031220c40f2889d094a052442a84e5027a19fc3cc87ad11ca3fbc2da479f8de61afc44b467f831208a62628a8883cb0be40a38177031205243f481e50452142428688e10c2e021217cc14702ee156c19f869b0cfd07960a38177029221540c488310aae0cec24f84990946237c47088d90c2e02147f48fef03ca18cc31a8fdd0c3617bc46688d30d3a0b4c044828b05f21e7a0f2c147029a20340a488550ab6154402281e511b51fa60a3814d101a156c19f878f87f219fa114c189028e05240bb885509ca04f42ad833f0f321d1c29f87dd1d863c4435f86f3045219fe2de88e4845306240a3814902ee2154272814d101a20c410785570676079c11485d50c6908a60a3814d101a052442a83350aa23eac474867b0bde17c446f88cd05160b4445988b482ef05340a4818901fa1ffc7f4889b07f2051c11480850d2a05dc2878831041e155c19d813d066a154434187e90e7219e434e84e30f32129444e867f0c691ce619a85511f1919fe2ea87e50a7a1fa409e814909c619943cc82d3093e22042fb8894845305240c480fd0ab60cfc11485bd113508a60a4818901fa20c410785570676051c0a58229113a186430b888901a602b450d86870c6508a60a6814901fa1ffc1fc81e70d36143c418813d094a08a40a483350aa2138c26f889f112a144e2f3867a84531e643d685b482ef05340a4818901fa1ffc418820f028e0c5c17f812b024e0bec17b808510f222242d18619113622741fc84910032008c357886b0e2a144c0bb817514921a1c39c41898312156c19f82291fd515ee4a585a512450cde28b88c08453052c0c488430452255425282930af6052444c814d103a051c471813d066a15440f383f90e320cdc33c867b0b821e3c30782d10cfe24b23c7c14b1086053440e814711c604ac09382fb05ee124449189330e67005c0118edb1215183e39983f903ce1d241928111022a18743a9860f024a037a399c1e70e651c660f384a505260b6438c8733825e04b409483250c3a1d4c7f9471985b213c41fc81e7094a0a4c3a4853f0256049c35f860f021a1062114c57b0312052c4218149029a20740a388e3041e155c3998229051e0a1c145890b126624b47f4861912a602141fc851713a2052c42181491132051c471813d0baa17dc2f8894f066e13ac24f8f7e8af706242ad833f0d363faa114c1890f0e1ccc114814b1086052444c814d103a051c471820f0aae0cec09e83251e461d4c29e87191216008c3c7894f0af618d238cc1890f0e1ccc114814d103a083c7f4871907f2254a3c3c14711c6052417f82f7010a186449947338292062444c814711c60cd42a882d105b224b43c383368e33052c42181491132051c4718557027a0c9479187530a7a27442bd894f09d6127c04587490252037a38bc7530c3a128c459457b8baa17bc19b84f10cc908a60a6881d03ce3fa44a94189841e05340a3813d02921f2411480fb059620440c4852f0a7214cc24f8499094a23dc47c88fd0632185c04285fd0daa15ec43346d58aae051c147828b117e23442fb89d08bfb155c19d81470fd61f7c340860b0c6217542f785fc8c2f155c19d86170c650c660a3814905de0bd446a8619010906260a3822901f6053440882cb0f92083c19d813d02920cd418c88bf0046078c1478733010a254447d869b07f21e3417788d50c3223f438c87d700fa021c04486d511a23c5438b862f031217540a7824e8e330a3c0f18023028e052419a833f0086043435180e3038e1bbc0a7871903111e3614781e300460c943c5861d0f1925460a68147102204f42d085a311e6232c1f687bd05e2260c7f347338f920a3c0a6814701f620440f18023059604f434a82f50f16219c192810d0fd6187403e85310d050c660a3822901f6053440887c9041e04f40a483350aa21ccc18c8315050e0a4c14588d511fa23447f488fb07f21864042865f0c16186c47c85110d021fa43cc883b0f0f17c433d465f8aae0cec31946198aae0cec30c8632863308a407d8147041e052418c82f105de0bd446588d5010a05dc289865f0e73152419d832d0d2209f42e786528cbf1a1c55a451382ee0cec19a8551067e19e4289867a863308a407d814d028e204418c857b83ce197a18cc22901f61ccc0a382cb041e155c09e88670fbe0c64468857b11fa27442ea85f1107617f633288fe8af708a407d81470632)))) (q (q (q (ReplayFast.packedGroup 6 0x6240db811105e2232c17781cb11a901e608787c901f606240db811106321e3c252814702920bd404282f111960bbc46a814d10220b2c0bb8577027a168c41183f906421a8c2ca88f1008a13bc24c87ad0c3a1dcc3cc807907860f742d388f2893305340a388d710210c861fc8043036a1c8430e807d0397005c0118edb117d06de0a68147021e03ec40881770d361a5c41188ff0b1623c40228980831305340a3810f01f620440ed81e71196208c2d1814d028e043c07d881103ce208c0bb814903be1a8c2c788f1008a163434f86510312271a088c147021e03ec16587c9027a052419a8551022214bc2998499093e129447c88f70f1e185c36a808510ce17f431b8fe50bde19da088c147021e03ec3e481770aee0524088828705260a2c46a878f11a21864042812f0d3e20ec7f287410fa61f840db851111f2186c32f41b78d02182c32f412f8aae0cd42a887590be23f5c33b4111829a051c08780fb10220b2c3e48557027a05242ad86a510ce3c8c192871f0ee214dc3ef8ec30ea61c5c476812f0f1a072c0db874909de044427587e301c6175c47b41b7821e03ec0a3814d10220b2c0bb85770a5a16cc41181b70d3e199c0c485a10b461ef447941b7829a051c08780fb10220b2c3e481770aee05242c6858b0d4623c402181b70dfe3ea41e241cb827a043c1658f23025e1a9429b839d029a051c07d881102ee15dc0a480790086011435187e30b1e17a4411412f829a051c08780fb10220b2c0bb857702920fcc1fc87e31046163c35180430e39043e0bb833b029a051c09e8149065a052c4718843103a043c19085d90f1e1a64252857b0ac63f5444b808505fe145c3078953025e252c2d289231fb215840ed80550b8a1a944bf87250f16072c0b4827c825f04f40a388e3029a20740a588430bb21e3c34c84a50642043c0a481770af6158c7ea8897010a0bfc30789530a2e04bc2bb83ed00ae17dc0ef89170b1a1a7c27887990fba19a22fbc6a50e920e7408a80788af7052c42185d90f1e129434c8321021e053440e814711c604f42bd895303ce0fe4307812b024e0bec17b849112461ccc3c5457b825e053440e85f70af6245c02189be8bef052c42185d90f1e129434c812f021e053440e814711c605dc2bb813d0292077c0ed8917124622d42c785a30d3e252404284f10cd20fcc28b8f668bb3155c19d86350a7305dc2b187ea864304bc087814d103a052c421814711c605dc2bb813d02920c84143829305161e2c3c7892d0c32021428b85390be217dc34f894f09e2127c0458669093a1f7402180450f32245c3f183f90b1e254a29cc14b10860a4c3c782870f16155c516412f8296210c2ab85d5025e0a1c149878b145a1e3a097c177066a15442ea812f12ae19dc0a588430aae14e4043808b129e116c22a85b78aca209229cc14d103a1c0c48b81df021e052c421813d0b6e14e429984a50dfe1e3c24b8787064916de0a6881d0e06245c02181df0296210c2ab81470292156c2fc89470b6e14d427784eb0fae1f8c4a785d7802e3baa2dbc14d103a052c4218703122e010c0ef85d5021e051c4718557027a1bfc1fa8701092e008c376890b01be2744093878f0d320c92097c14d103a1c0c48b804303be052c421814711c613c4382878f094a0a4c09780870f36049c2db412f8e0a1e3c2eb894f0bb224b40a58843052604bc0a6881d0e06245c02181df0baa043c0bb85770aae0cec19a8551049e116c0a78355036e251c38b87208e0b17542ab833b0c6904be2ea855706762524460814d103a0fcc38189170086077c2ea810f0296210c0a388e30aae0cec19a85510bb2175c2528293125a253c0978087049e116c0a783471e1d04be27886970f3604bc3d147038baa043c0a6881d0296210c0a388e302ee155c19d8335116a1a7c34b84f10af60c7c0f181e71216254c31a858f0f1e25242ec84a507e601144968159049e021c08b87a30e0204a437680de8af722d434f814d103a051c47181770e32254c2c7894907e60114381839d00f2015402b857a8e07053440e8177116a1a7c38c89530b1e25240228589021e052c421855706760cd42a887030e0a229c043808b125a09344a78a0108a91c6634b814d103a052c421814711c6155c19d813d0e32230631a878e916b043c0a6881d0296210c0bb83350aa216342ca86770b26254c4a4804509de22d43818117010e2304044892c91830cec19a8ecd049922d60a6881d07f2079c0bb857705a314dc2d9410f82ee0c6c18e82d502260b4408782d9122e24b44ab858d12a622d40a6881d07f2052c42185570fae127c252894f1fba1e3a45ac917125a053440e814b10860cec19f801700463bd448548b18cd20fcc7b3489f82920534402889902ee077c0f388750b1a208a44bc549065a105c34848898b163f8a330c889106205dc7ea85d50aee051c0a4814b0fd2021433085ef0be2029c44a8881011a281426789f48cc3051c0a4885505fe143c34e8fe309c6225c330488982ee3f542ea8577028e052407f81010fd2021431f850d05ea222443282cd0cc6225e41087d29113051c0a58149105617bc2f880a710b6214c42ec08d1409089e0a3814902ee3f543f4808510be0bcc3e485d5027a0ab47f282b30bde17c44568887051602347918f03044d208e0a38149116203ec47d47eb882e) (ReplayFast.packedGroup 6 0x15dc2ab8549067604f419a8551065a052c3cc87dd0e821a7433b8fd70caa173c2e687e5083202a413f848b0b6104c619a85510c6e19dc7f1412f804a0fdc094c79f0a7d043e037814702922154272807710620a4c252869902ee043c0a3814910aa05344068557027a156c08888e50b4220dc2d188dd0e8a14fc46387750d7e1bcc3cf805907be22cc00b8367073e2362088c577027a16d2087c22900dd01de03785570676051c03b80fd01fe239c31a807700de03fc07e81470a72239a03bc06f0aae0cec03b86610c6902be242837c80ef051c0a4889d0202218a037c1770aae0cec0a6814900ee226440280af03be079c43a88230b1201bc3c78635082e18ca037c17700ee02bc0a48899029a20140f3882300de227c34f81df10ea163c45284ed07e616240f1886d03b621fc18f8323028e217c0a588330aee04f419684a5021e038405480ad0252222c3cc874b0fba1aec0e58886821f01dc057889f0d3e05240a6880503be21d40bb889903ce208c2c788a509da0fcc18e8323028e217c2bb813d0dd61bb429e87910cce145408788a880e70494096857d01c101be0a4814d100a01cc03789a2815f051c0a4807710be052c419814d100a226419d833f031202bc092805500ae21fc45485a702220c6c16482c710ea221c097878f094a04c4070801700463bd44364131829201dc057814710be0534402805510fe015c45485a711320214098812d05e620843744111828e052403b8189015e217c0a6880500aa21fc02b88a90b4e021434a8131025a049444c82f3029620cc2ab833b027a0444104878f036e1cfc42087e10dda1a04070860b093e18c42f788ac841312941498846822304c40a48077028e217c0a68805015e04b40c4889905e6052c4198177067604f419f8017004621b4088878f0d320a4c39f88410fc23c54104868305160212098c14900ee051c42f818911320bcc0a5883302ee04f419a8551026102be0c4814900ee22640a3885f05e6052c4198177027a0cd42a880af026318dc15686770baa158c44b80850d2a089c3c784a505261972057c14900ee22640a58833029a20140578023003221b4357871102620b24163887502a6221c0ac89cc8263052c0a48077106606240a68805015e008c43681110f1e0a4c34c8899028e217c00b82f302ee0cec09e833f064a21043848f15041204c4145c6451ed2068a098c14900ee22640a3885f05e6052c419833b027a0cb40428fd70caa145c2e7813112fe02a413f888a8413052c0a48077106621b4088878f0526129419a85510cee175431741118296052403b883302ee155c4e88fd50be217bc44388ad014e2172057c1890222052403b8899028e217c179814d100a05dc2ab833b027a01ec30e80af04121e3c31881b70eb23f544438989058e0c92104c149029a01dc402811100f618740c48899028e217c179814b106605dc19d813d065a1a641498491064a02a405682c9058e222c43a888704fe164c0e5c2090ac102be0a4814d00ee2014088807b0da21f8430e8899028e217c179814b1066182c0e5878f092202b40578129111622bc340861f0109072e0c4814900ee22640a3885f05e605dc09e81b703960c9416482c710ea221c2c9812f0c2615820e5c14900ee22640bb81470d361a544c48823010a19142c38560836f052c0a4807710660a1c145888b110e186409741898222052403b8899028e217c179814d100a1a7c0c4852d09da13a43f188ad036e072c042865105620c5403d86d105961f841c3431582960524419814d100a009400c88a314ae0bbe1aa8a66859706240db814900ee226434f82cd0d2e051c42f82f3029620cc0bb85770aae0cec09e86d30c3a14f4192866305261754318878e856301dc0a4814710be053440280571152015443f81cb010a06240db8111113205dc2bb85a5066e1f9c41141cb8292051c03b885f029a20140e588a9056201542d3887e856301dc0a481cb11521a7c0c484e9115a051c27687e30a5a226416686970222217c179814b10660534402813d12fe222c30c878f05261a94192839d0e1201ec0988017004a02bc45188af06ee22e20e5c14900ee1a7c0c484e9115a051c27687e30a5a226416686970222217c179814b10660534402813d00ae25fc44586190f1e0a4c352839d00f6009445088a2836f1a7c0a3814900ee217c0a68805113205dc2a4832d0c6e18ec32d810f010a22a434880571fb2279a0c4c14900ee226434f82cd0d2e04440a3885f05e6052c419814d100a04f40c4863b010a043c45480570a2a25fc2cb888b0c321e3a087c6370a920cb40a381490d3e01dc44c863b010a1a4430581770aae0cec0878fd90c6a3fc20c4c14900ee226416686970222051c42f82f3029620cc0bb85770aae0cec09e86670fa61f743ef87e110ce0a1c149828b11161e3c4438619010a145c34087990c16127c23486308223052403b8899028e217c179814b1066053440281770aee155c09e853b0a6a0fcc1fc83ed0fc6208c454858f0b161a7c16b810f0cce1f7c43382870526222c30a878e821f051c0a4863b00f31684042407782ee15dc0a68147021e1f2407d8811031206dc088831505620bc418c878f094a01e434f883b0e821f643ed87df0dda0e740e580e30f3e038408683ed0d9e01da0e5c10f01f6051c0a688110f92)) (q (ReplayFast.packedGroup 6 0x216403b8865059a199c3ed8537029205340a387f70b4217a44304077828e052403a808500de008c08080ff02ee01e403984c5029a1fdc03b86450b22158442b85930d46011c4d84077866a154403b4079866a154431b862b00ef1fa433b4073828e052403a808500ee01bc01180ff0296040441584a5029a1fdc34c81770aee04f403c831305e2214403d807310ca199c3ee879907f2168c430407382ee01dc34c806f004603fc08081470296052441584a500f20c4c03a808500f6022c3918317029a1fdc2bb813d00e61e4c29b80e310ae043c03e86a2821f011c0da40e380e615dc0a3814901c501ee0a38149066a154427184e109be219442b885b0b22179c33b4079828e052403b806f004603fc0a58101105612940a687f70d3205dc2bb80790f5e01ec35182c903be022c29a84e309c2219442b80e38b1616cc430408b8fbe15dc0a3813d029214fc333807310c901ee0a4814d028e1fdc09e807b0a7e0fcc1fc88570b1e218203dc1470292022a03cc07700de008c07f814702960524080882b052605343fb869902ee04f403d86a300f2022e27184e110ca165442b40798292051c0378023020204f403b869901fe05343fb814b10560a4c03d86a3094a05dc2bb807910ca01f62c685b510c101ee16481df10cd01e603b806f004603fc0a3814b029204044158293094a05343fb869902ee15dc09e82cd0cce219c3ee81e703be1e6443086a307e6163c42b407580ee01bc01180ff028e052c0a4810110560a4c252814d0fee1a640bb8577027a18fc28682f500ea219427182cd0cce1f743ef879910ce0fcc1fc81df10ae21842c786a280eb008c17a806f0a1a18fc03b80ff028e052c0a4810110560a4c0a687f70d3205dc09e807509c2215c2c5859510c21a8c0f382c91e0d01d60bb806f004603fc080807305ea143431f8077028e052c0a4882b094a1a6409e87450fc2124a039c149029a051c3fb83f307f2215c2c58860804701dc34c806f02ee15dc0a68147027a052441884a5052601e42ea85631faa008c07e84e5101a225c042850d00e600941fb812f00f61e6418e81df0fba19a4351858d0d3901ce0378147029205dc03c85631faa008c07e8897010a14340a6880d09ca175403b8831094a1a6409e807307e61e643e1807480e701bc01180fd028e05240bb80790ac63f5444b80850a1a053440684e50baa01dc4188293094a1a6446d807300f6163c35182d500860fd404488cd0c9615842f588de80f7051c0a6880d027a23947f783f9025101ce0a388db11b2053440684a50aae156c00b801914ae01ec1d087bb06aa3c4446f808b086d008e0bb80791faa01bc418814d02921ffc03980250032223c01184e109be13044488a5705de2252011c06f028e052442a814d0ffe20c40bb80790ac63f5444b808505fe143c2ea80770526129434c813d004601ec3e187c50f32219c1f983f91122226c2c7858b05ad01ee25280758c1a0c12011c149029a1ffc037883100e6008c435814710aa05dc03c85631faa225c04282ff0a1e01dc25286990aee04f40f381df03b601d444d887110f21d143cc858d0e6a1f7434e86bb00f901ce0a3814902ee01e42b18fd5112e021403788550a1e05343ff85d500ee20c414984a50d3215dc09e807b01c6226c039831d03be21c42c7858d112222c434e4073829204f4418814d0ffe051c42a850f01c6226c17f807307e60624444889081c7079c1fc807280f705dc03c8fd500de12fc2608a9480f30524037810f01fa20c407184e109be2254088817700de043c07e8149029a1ffc03c889b07f2079c03b8831052612942bb807b024a038416886ee82230524088889080f705340a487ff07f2079c03d861d0f5a235a088c14d02921ffc2ab855b002e0094775888e81c705340a4806f021e03f43ff80791136143c03b8831094a1a64088817680fb052403780fd029a1ffc03b883105260cec19f80170032068476d86af02d21e2c39680ad0406096a03cc14d029201bc08780fd0ffe143c03b88310526129434c81770aee051c09e81cb00f221ac093853f0f261e6435f86f30ee21f74071887103be01f4448858b02621a7416b86390e92021417d85a310f1038e0e5814910620a4c252857706760cd419f858d0d3a1aec4408159049e021c44680e280fb05340a487ff0aae156c0ef804700fa0f1400b8025068e0e844474131839615dc0a4858f0b160b5c333869c824f01bc08780fd029205343ff807710620a4c34c8177028e0fcc1f688911126163c43885a103be021417f8131031101e60bb806f01fa072c0a681490ffe143c03b88310526129434c8147027a06dc1f983ed1122224c2c5869d024e18e403c412781fa05240a687ff027a20c428781cb036e0fcc448858b0d3a163c16b802303c615dc0c48667024e1f6437680e08397052427184e10d3a162c44841b78046078c039c0730a7e1afc03d4189829a05243ff8577027a14d41f988910b1e162c16b869d10ce1f7c333410f828e053440681770292043c7f781df03b61a8c463858f11b60fcc2d18188821f01bc0a3814910aa13940a6880d00ee20c4149869902ee15dc09e810f010a04c40c483f307f20fb446d88e511ba163c2c585a50d461a7446382d50cce0bf47ab418980de051c0a480850262143442a84e500ee20c4252869902ee) (ReplayFast.packedGroup 6 0xca150c6070bfe0a84255483b8e66335241bc0030d6520c629c8e3490570ed44d948298b921582411c2170c0d20860068660903b34fc2b58e1c901b08846a047ff89960ed429f47eb8d6a1f7a3f4c00d0a191f9e2af84850c49116e131845a8fcb0aa410247e38e5e05cc4b347e1801a1aca3efc42d0e7d1f76129896e8fb7094c75841e18c5a07841c447d9844a10cc2c547d781b21f5c529458b876e162a1e1c6b50e5e0f0a3ebc6df01251f4e624856318951f461da852e8f9306cc73886a302ad1df63be8c9e8eeb1dd470d47c580161aba3e1c381126d1ef61db83528f7713dc26a47af88561e3a30cc619040914fe29f83528f5b1acc3c0876d12751e8e265892f1f8d1e7e005879b8d661e663c0876d099624ea3c7c6b30e7d1e36240878b87c60dfa3c3c2170216103405380d7017d1df62b18c9c8eeb158c70e469f83660efc086869f06a51dce2fd864e8ee30ed43a547598016295a3a9c109017208123a7c6f902111d2e1c389370ec60e0453b4741800a2b7239fc7810eaa145a39ac42d0a591cce00586b288e306cc48e439588e20e52392c51909a91c8e2658e7e8e4337246e586bf1b691c7e2178412807b07e40fb803c8e3b0ed438cc4331cf11afe1da86be8e2f0ee473886cb07551c261ed85ef1fa11c160f98f4e8e07157c748460f8c1e15a42b28e5a83ff25d40ff47018b66030a37fce390ad2379237ac6f50ace15ac71f46f59a96158c6a646e98dd2159c2b18d5a8de735242b58e388ddf346c2b18d1c8dd7363c2b18d9086df0dbc3d546e99ab215ac72d46d59c92158c72546d3996e158c65c46d19952158c65346cf9c6e158c71c46bf89963b6435dc42b1219162e2c58e948d4b043444146a38d921c4234fc9c100a11a766e485631b951a6e2b18bc28d2b06cc7a34685836639ca341cb9b0ad22f0a340ce4b0ad237b233ec4330cc519e61df81b300a119a61128dd08cc708943d34661877e39e232fc6dd0e4d19760fa80e28cb700e43b7803e8c970efc52b4645885a10ac65f463f885a10ac65c463b83aa266a2ebc5d70ace15b46fa463997f618c62b68c1c8c5f31dc2b18c788c5710bc7cd46238d0e07544a1461f83aa285230ec1d500ed186e36680608c33042437d872c817b035c05e4617843a055230ac00f0d5d184e21286928c1f37dc306c5631be918262ba8d6e8bfb05f414b81788bf30acc78045f7997217c62b48c8e8bdf003c35945eb885639e22f4c26502f9179e10b81548bb305e40be82970345175e69b85651ab10e9621583a48b7319f40db45b5816a3a722d9c251013916c613c817a8b4f088404945a58e5e1f422d1c01308c60c5a2d0c4331ca1165e265828a8b2b10bc145459389963a122c8c5751a5503fe07f803c8b173e641a945878ac607be34381ef1d8d15f6215842d193d15ee009877d1f3514fe789874e881f132c3be840e8a770fb429cc26f013914de2168bda891315042a584888a6b146c7ad453392620dfa298c0e50af23e0c066452f9e861dac63f452d9e863a8c28bcef106a114562b98c4c8a2311f41be450f830a2b72286c3b5157513ee12582e5014113be150863489db042c08344eb80261aba272c4c91f69096e09f825a89c7196432044df8b0a1e5c386439d8abe0e7226ec2d11851136e7578202896b0e0c52b449f84ea07640be449d86020d12163c17d12d605e2156c2ad058d12662af8498872b0e541be449988da12bc20f449381ca039c064817b02fa07ac0d1449184c63cfc0bd447583b205f418685ae88d31a1c326445b832605ea22cc5bb03a216b222bc6290c2a1882200c41f0802108a21bc3e10b7216b220cc14b0292027a200c4f308b50fe60aa83f58dea1c3a1f9c3e50a3614840cf43ed98520f7e2b88c4c87bb1ad43978340878b132c49b841307021d821e1c21f06810e9654f8350873b1a1c311438789960eaa1b4c71106ab1cb41a0c15502fe3d4c100433784de0842192c55f04f21a1c0ed817b0c4611d44e843238cb23aea190c7810eaa10441b48350863f0e4c1bd431d843e30b218cc3b507490c5e35987810f550c5626583ac862731342b98c06860b087c79440318146035c01842ff88de107a17ec2c3024d0bee279855c85970b2c1bf42f580221aca179c381015d0bc623d841e85df132c74342eb843e0d0216cc77d1f390b5e22c854b08ad0b567578e8c85a315d460342cd840a190c128867d0c510b2e2d386288593135c01142c797b210cc62140f79dba03dc25683788563027c77180a4855b10ac2168bde851f15d4614428b8efa104a12dc695105101e603c81ac8453051414741e583ca3a22113c5670221050e0a186848243063c090413b8ad604ea104c56d09f5079e011896483c70b6424e408587f60212037c4a500dd077e2b48608833f1744211419d833e0ce40ce41db8b8e3b220e5c5c714c106de0ea85ae836b17447a8418989623f720bbc4b513a104f615389768263174410a41298ada0d82093c5d1042504460df8166821f05ec0be818d03163e5207fc2a301e9038e200808281170bac27e8678810b15342a983fd06c20d7c2b4845480fb13742a084da80f707440be407981ca15e44dd80cc80ef09e40be40758b9609c41084073896218d2037c2930c59008e0a3814902ee15dc037802301fe040403a808500f201cc29685310a16))) (q (q (ReplayFast.packedGroup 6 0xa9e25c82a70c6517a63d58ed7070d16d61b287830841163e28d855c8b1b05fc1fc457b86c60d842538f6488e313343a743379da6212a0fec2471099048619c812083c71a5c0f141878ad21832097c5c9066d03062e18a78817f051409740bd8182232c100407180e2168c61a80710b4602ec0098463024a1aa42bd86e5084a10b421580bf194a38e406b8247014502ee05d807108c6168c6a48c350c2a21b42bd87110e5a10b4652878703fa0d0205dc0710aea168c6bd40b7839e0d12038c0bb08e2061c05481fb0b1e02f40c3858f08e201c405b82a911d202a40fd840b1f8a075404e8179035a1f04128817f052e1a840d7827f061a3b9c0db85890b1a0f8c32884d509f213cc2a580a509160df41c08761118e246c38d83b716cd163e2388187015207ec0ea809d02f20a5c13f830d1286061c03888e908e207ec054809d03aa05e414b827f061a05fc756840b00fa02dc15484cb035a1f040d785ab0b1e16d40058125116a23c41db8bd08b6b11c403888e90e922ffc2328153124e1eaa2bec7bb0c9d125e0fb8efc88e301c40c384710c463bcc05b82a903aa1a1c0d685890b5511c60c3807111d211c43cf877118a511c605b82a911d23f64238800b0b2e0c5c215845d179e0df41db875888e3315c0ea83c30f822ffa038c071092d02f60ea809d02f23b544a14071830e01c477984710e661cfc3ef842b0afa002c357872d00023a3c37a86d1017a0d02238c18700e2171c238857d8aee188a238c471186e0f0c7b48bf680e3061c038800b0e6621ac39f842b1c8a3f645da8e410c960e041be83a583aa02744e4894280e330f4038845d06fa0e041d28c3913b20acc266818700e2224422e8ad906fa07542fc809d0bd205e4212842d04ea064401b8bd7068a09140514471986e3f6461c429b877e11c45994187853602dc15981870afa16d40058733116a165c3b68d9b08561c8c6cc8fc51b2d16d60c383128afb02dc15980110afa1acc2cb876d08561c8c7328e611f8a39720c3c29b030e182c05b82b310be1dc444586ea85370a6c24bcc35001622d471d429b986a21ac2058d7b1c7a094c3ed85c70ac221b4154845d0d0e072c0ed86550c9e0a6c27b85ed0c6a150c26a41819f8e329205dc0bb1c0e02dc15983ed00161ccc45a88d30eda38b421587231c523f1471240bb8b6a1ccc43587810eda060470380b70d761c8c15484970ea602ec71147538b8e075434385ab035a163432744979c563f6471340bb8b8e07544758687017616ac15483ff1e3e1d3c2de84bb0cd619320c0c5b50e661db43c08e0709961aec3918fc7030234fc70d8e1d11b6326a0c0c5b5092e171c0058e070b2e1094399876d0e461e0435d81811c3635d43ba866b10461f722dac4dd184a02dc15482b31862171c0ea8687035a16ac327858d128502ee2e381d50d0e193c3358942816f132c05b83170d561d4c35640b7899602dc08486f70e521dec10280bb0f5502de05b85b4892f35d445c8e20817b002c35486e5084a04943c3821703fa02f40514117892e045a46dc1bf0c051e1e00586ad0e561b9c21281250f0d02d608588e480e3133403880b51e81236615988da918f231c46c8d6291d71a1c0db48cb842e035c05147878e9e1b643c382028e9330ec4748c588afb004445a42ab837e399a148ce751315061e008879a8303132c0c0842b0d76087c2cb87771d4a1f740028e8f0f2a0abc1558a35147205540ab85e3052207740c341819aee29ec53f801104a61f6c3ee83170b2e1aac15482af0556085c10c845f084a15f43638181039206b40d780a51752042c46541818d5e1c542cb817503020bbc1d8874891d3132c15987990dfa1cbc25548e79dba152c08f47dd80221f72472c217014912ae25586b291c7080c2d2c5a50c811cee335859e8ddb1bb439d48e1842e39ca455c94d115603ec47a48df8ae6383246ec4c9153e3aca46dc2571f791d661c0875891b3095c232886c91af133470748d38b2e3832421c3b7108523462158880919b001c56948cb876e0142463cbff1e562ff2460c29704f922e615987da916b119412b86ad1e821b9c39580c302023a0a2fcc2b31f3a1e043978898816b02d42fc48b3801622321e1c42b07861cfa458ceff1d4d22be4328ee5068922a61db8bc880cb049403248a789aa008a452c0030f35228e10e82010e5e1f7a450c55109ad227e0928108913b1abc44dc72d113316cc1024897876e2aea44ac4cb14860e1a449c2050e5e1e623edc0110fb522460028ec50d5a3d043a9c6f70e561d4a440c88118dd223e1db834a911b13243d64533800a3d04762845d0a651e26215851688d71e24235488b8f861d821d2c4cd07491d8621587610d750b261968551066a0b1416448898996360a440c4c907ae291a43fc2251f6921e62b98e4290eb0acc438ce8300163aba2ffc7550eda17fa1fac3f50c2d21b6005812510cf219c35643dd842e0f72435c4cd05661d3e00581250e9e1ab23a4c429084e1d22433c6e7018521960de896090c7002c2328f4090c30b1401141e9957a07a242fcd931de6365242ec3d71379216e179835090ab10ac33048518ae636ea423c4cf0755210e0068aba8c0315cc726408b811618020f4cf491336063c7bb817b02ca07a41848fa5068921062b98cba8bff0ed463f44ab821202d410240339f4a) (ReplayFast.packedGroup 6 0xb2407e40fb80960cfc00c8a250676005c07d8199059e015419ec9f1134d03f651b8383146503ee00c8a2500aa005c0258ab7134e27c40ee82ce80ab005c0258381028e052c02a8555015e033c22e80dd03ba0b3c07e802501f620d2167c14d0292052c3fc80251059077600c8a250a2503f602a855501ba051c0a58019019e11740258381015e005c512833b029a0cfc07d81a1101103ee07e85731e822a8206ec04b003215240a68147029215440a5802700521fb43f780fd01f61fd455387f280ab15d419e404b8032289402a804b156e1ff406e800303ba26bc51b8a1d00d20b3a0eec019144a1fec42980190ff6037402a800300962adc512806903ba291451582cf830a096e49d802e83bb037402a814702960064067845d0aaa000c5128573147a036e3568f411d4212ec06d877a81bb006451289cf0ff624ba025c055003228940a3814b0cfe1554067845d009627744e78f17000e1e047a08fa1097627b406dc2c30045012e00c80550006052c0a3867f019e11742aa804b13f23d0425d84cd00460b0c502404b803219fc3fd8a2510a6015400181470296006406680cf0ff615542a4814d02921544034810d0fee1fb4400800101b603741bb86c10d8a200c017804b009a0f9c0ee84d500462014328820709c2201c42c82cf04b519fe3fe833d867a00645128fba80ab1ff400c8a2500aa28dc3fd882e80ab052c0a38019019e117406685550a9205342ad855109aa229c01182c3040e06ac20c8815122e00d41bb83cd00aa1f1c4d1405586760cd419f832d00aa19fc4da89b10992271a40ac0190296051c067845d0aaa28944cb8993132a22144c647fd80320cf4419477b8032289451e8fa114910cf63fd8019803215242a884d5028e052c40a4019803229340a3814b067a28c406789d308ba1ff42aa8a4f09961eac3bd871303aa19fc1eb83148ffb052c0a38019067a28c406682790ff90cf600c816906792216265800d1e8121ee2168e7890a73e9c4d347c793b2272c4ea87c713b90cf619e8a98902f28fc0c28a2280af1ab437c8ea680ab05340a3814900ae205c02a8913008621ea02ac05500b223ba419ca251f7120be2b98a80902b033c00c855508fe1ff649f8a4a8fab087474a40198faa00642aa8a748fab00640a3814b019e11fc1fa44558a92154426c43f58ae22ac21b5c21d07e90b260a4814b088a0282080c1851ced02362b88aa0803300641b3808d028e052c06682790a92154426a80230552052c0a380cf08ba03341288019102a15d43ea8e9c811b155c2a481470296299200cc0190202296c00c81fb152e02340a3814b019a033c22e825105923f141b5842d08221e0439782050552242c011436b93fe27d41da85e8820307ec48782c8811b05240a580a1011a2a5a00cca970292052c00c80a1011b10642128217028e052c06680cf04a211741b5401993f62a5c00c8221119e08842a8855708aa023408081490a92154426a88ac811b15442a481490296023408084d5106504062658a8e803307ec19a833b049a15442ab8455029a051c0a4814b110a10b42178a6314fa00d44cf88cf105e1ff44298019110e040426d48878a9205242a884d5110d233e08689be910b051c0a48885119e03f407d8ea490b305340a48069021a1ff2164c549059120560a3814b019a033c13c84851f5d204e1db87188ff7051c0a5887c80bb00344a04057829a051c40a80570ff60124405805d10251fee0a6814702921fec02e87f680af051c0a4804700ae01144274815902a011442c4815829a052440a80491005251e2e38f6888cf118c2338aa0927f15c452a493b8d861aa2499c25304b2295243ec271019921660a3814910fa015442c49318b9a3da2497c57313d524b619d8335067e0cb450647d59476132c51e467f829a051c3ea867e9257279c21989ca92470cec19a833f065a248a453c5490aa206a44534927829a052c52b800107023a3c49f80408523001c14849258ab615441e644698b8e11a2491c9dd123a26d248dc2470831245e0a6814b0075243625d82a9004512d600484b4921715242a884d488931124225855c9203172c10848ff854a13be0f881a082ef3e3c0bb84ef1e5923f62e28efa91f70e440d0453f876e14fa47bc6dd012523d60e8817903ee16b2479c5ab07c61a42476c4ad0966107a475c4a709fa1572474c30b01a204d233bc2e70ced239615c8a5c91af239446b8e0491cb132c2678e1891a7159c0b1411b823e046a465c56d02c5231e2a680828813132c08241f9881207e2460c1b9047306540b1413b8b8a08e409d48b586162302448c00d0d5d2226199811e90bf10fc306470b85321c2a24ec295093921362178e991d2909863358fd50c9e147427984d4845b0984116821090970764139411f813e028c27f811e90471714109470b895a1c2a3ddcfd3082502de0eb80b68f3f1e7c26584cd1bd51e7e6f984cf1bc51e1e78f85aa8f073c1426784cd1a8d1dc62af82128ecf1d9c6c684cf1af11d9e26688888eb31744210475384560984344474988fe09c406a471b811e078a37ac1311a72049a368c4650ece030a350c12714ba01f2344c5d104211416282811e83f307e40414651857a0b0c348413b8276084a306c5c3084103661f186888127036404945f9839628b40ed45b58b6a0d8a2f6c3b70755)) (q (ReplayFast.packedGroup 6 0x152424785511e41007619a804b065a007401182c5029600940a68035002e012419d827f067e007c1ab80250ada156c19f8163004e06942de85610c8e16aa00fc14b004a053401a833b067e068c19a804b065a008c1628017009209fc010855b0aa205ec02f89e100aa007c0d4856513720f440928040803b0cb400b80490676012c13f814b004a053401a854902920cd42a8833f09b2135416485cd121e1584126856d034605ec02f8a51003a21a441e8905011227ea00ec0211266007202ac05500b1012e012804b0ada158402580250ada173c2e880fb04163a5a025c14b004a053401a8049002e155c2a4833b067e012c24580ad0332018402f805580aa0082056c14b004a053401a833f03aa1762030c549002e155c245814b004a053401a833b067e0cb4141819900b2017e40b899880b300840a3814b0ab1015602a80b901663ba202ac021028e052c41f80ad1179012e2e8802505920cec19a804b06b2093a025c0250296053401a8049002e0cec19f832d024e1a2414181ab0bb10126012855706760cd402485cb00960154164805908f6067c060805f049e049c32480da80bf3b3c01240598092012c02a8059004a156c779856503dd01662ad83f280ab012c2a4855109aa009419a85511de611a42b485650cf5012e0248eb508aa008c15480250aca012c164859b06b6015401182a9017e02c44f283b913b1015605f89a28097009419d856d0092172c2b48335049e0844137814d0296012c01a89b9004a0cec2b6833f03360cd42a885650ad219ec0a48aab154a2ad44cc89fb0cb2205c086886e809700942b68335067601242e58569049e08441378fc080930154025804880ab242c024c3350aa2009402485650ad219ec196802308d20b12025c025009215a42ab85490aa2012c2fc84d88097012c0128049067e156c2b285bd08f615242ad83e51f7d012e00b833b065a09ec01280490aae15a431a8335073a218402480250aae0cec2b486350abe005c196827b0c4a15242a8839d09ae11ec7e040498a920cd42a8832d1de6136443040458ac60f2a014c45d083d00964928049004a06a40114025804a008402489d5029a04940a38029101e1ccc3b68a5909760e9c02c81a7119100a60108025005201244ea8125001629644d58549029a051c2a883b914be1aa43668047008a017c03081c907ae0e8c40884d50b5a17342c48560808f008400586ad0df2011a024c02513560104012833d0041010e23180131e8101060208336804b00a402a89b90d561bdc0128049076e010c02589cb0e321efc4f3404b876e00840a681470292052c092804110ae0cdc48e810d037e27fc4c78fb30c95012601089f513b20434023c125020624340ee404380021b143598755008627344e589d91ce20d4c08689e5125601440d78286808700840a38149024a010442b891d021a263c49389ee804b01544dc8025076e010a012c02900aa26e401280210aae05242a8814b151e27640928041066e010c1df8a8d037e287c7398217043e029c52682fd08a1010e73c84250b3501060a681470292010442b8043101d01060a681470292012402387f6804b008401289d9024a01041438603066e2a340d98a1e8083246c0d785c10042052419a833f0296071c50f8e73042e029c2238a8504c202ec1618a4c804b0edc01281af0096246c41280210a92154426a802305520b0c02080bb09961d3c4e940419442248c4938996804b0edc2e086af0e221acc3aa876d0292052c14386031cf2295c21280a7042e009451387231eaa2882012c381004205340a3814b1ce605540d9817f13ca0104092899d1072009440742878ac61cea06dc6350c410156010800b000a0044014814d0296273c4c689d9157a273401c803b02fe0e0402a89e51f8a279c4d183b70fb20d3c4e5875508321ad42f340558042002c002898d0296053401c817f0022273c55e89cd0026275c4ec89a303661b6c2ff402980aa00a401089c71362133c3a789a280d7133c743402981b6015401485490aa21364010806b076e27640058125017e1b642e88423021a012422e89f510da2adc1288a1f11c20842035c5490aa2136403580b1829602fc4ec89ed0162133c42240bf804202fc54283e7154502fe010874f08e2132c54a40b1804227644ee85e901620bba035c5490aa21364010814d028e052c2e884230eb211742128343130e2a544ec81250e9e1ccc005886d0db220e440784c709821d54143806b069a128c05f43438a92154426c8759084a00840a3814b0686133c478884501563a1a1f3c4cf0e9d0d0e01089ed001639e2014c05514ce29642678028867b04944ea4337829a051c0a488c3109e011440542cf8d6e1d8a02ac2a900a9077600581251e6903f6092810481f7008c2a488a081bb0cdc35540db865a0cd416280558a92154426c802280970cd419f83428053005c4ea874f1415007e00b85570a923bcc00f4027837e234a010c0171259007e412848a803b095c52240198b9e0b0c10a40178032051c0a5887d003a005c4d0804b0702245a00ec01700960e0400c8a25122e264a00bc04b029a052c00b8027003e008400e81dd0fe1009e0258019144a05340a4814b00aa036c013802901ba1fb407e833c81b7015400c8a2501f603f451e81470296033c22e80da81fb012c00c8a250aaa) (ReplayFast.packedGroup 6 0x15f23a2c7bb01291d0e12987448afb1e34343857d0e71029e3a180a68f0b12144de820901ca14a417d475d85b60852398c5211cd502b610980ad1201144e1428391010a144c1bd4085810a264211fc23f0f0902ce2ea80b28b3f167c4b1436187220d82349c42f0d250e8e2e783a284d7113c135429d853a3c2a306c4430c191c1e0e68786869b0a5c1a640bf92b602fa2cfc56d0e621c1c2cf474584ae35c239dc1b31315139e1dc84a789923a1a1c2c34909ce2ae41c2430f8346067414b817c86130c3c18480cc87eb129c1fa46f1852e066a040c0810075193e2b98b448a470894291408180c212b404040b38db210bc2198da08103020c04081f5016519162748db10de234b2037c29300dd13a6274821d043e327a274c80d18cd11ae23587448967147c43b44a58ca61474327438b95e21cec63540df89d20e2a037c06f094a1d7406f4147888a17440a34399843e06cc48a8e8c81370e6404d84b3007504be097826f0c891fb628c848f0a9613622aac6b30eae1db42aa832084cb09d4132805e845f08bc11a805e8f8f3d0c75187888eff1724211477b899a22c47ce46938d263cea0cac19502c11dce1db8f9085830b0402f46a780121aba335c66b0d4d1d7e072803a833315a40cc4325864a3bca028c6c51cf601441a9810b1f9d1d260d983b912b11cee0c28c748dc71b8c6318cf3085a3452371c6e318be10cc67746e3885e10ac62d40d38272034a36dc5751bb11b666418c89085631f2368cc691962087c64146cd8ba209b432282108d6f3a542f286e30f6d1a8e344864585b604c2302c2470c0607f447f860485b70b6c181807b0c8919fe11988e48cf7108c210843d88ee10f40304669885e08943bf465f876a39f41d546518ada08dc05682108c9310bc43f46478566133c1d684ab8ed21db437c872b095519167d2805e8c370d3c303c921074d17d6128886c8bcf157c31285f5042116d62e6820e86eb0e0c0048375075a117425d8351084a1072204c0e5019904fe0a0813f08110f8e10f896e865b0f8c1964361850a0d841bd459b87ae0e7227fc23b00e9114627f84508b1f08dc78d40338abe05ec0b281790066058a2c4c1d912860c340be457b92da256c02f455d8aa63c322adc2570da1156600180690c361aa22abc12308ba03522aac375081a0eb22a8c47b0a93108c29ac41f06fe3f6c28d84f3095e0182200c5c908f61002291c21d1b8610b46d3438b8cca0e2c21a40db85b6036a289c521021d02f6373872b017902b6180816702ca0a5c05644fb8962072a270c21d0681135e100865f012510ee1db89ac86c314841b042ff88760bfa135c5c50ad2181c41180a505c21412106c26b057a0832263c86502ca059c0f8805e89830dec1bf838f09060182251c2a303410d861b0836307f6040a074c54b01d2103a24ecfa302cd121e1be8209019e03a41d0446784f201dc50780d4880f12dc295439b81ca0e6a125c493014602847d2824a873700fc01c84070735115627d80a284970b94125445386660ce41254449877e06cc40d441b9a7a087c70a404b8abe11fc02589e285e3111417844198832343423e8e0c883311ec23f8cf8881f3d7c05043f5895a028202cc55f00b2108a103c55f040e1dca065c0cb0e910fce45d86ac87a307dc14b805e80db0b6c180806c87971a1c2d543a3857e19541868214873b0e441bd435b83da020a1abc25512dd0d3618080ac802f005c47e43458b86111c20f43438a3e04e219fc21304f90cf60bc817b1e5a232c019c30900650cee6858cc5043e338219bc5210a4616ba19ac37d06f61484196c3e100c10bee474813885d332a410e8db8850f0a1c10e82251b950a1e1438cb885bb32443228cae85930b2410e86688593321c10f8cbe850f087c642427b9b4a0edc6db426186660ce4126420f888a051a08dc0e5013e0ba408d420b821a0772012c0cf01aa12cc012420981ca033a0e3c1910326017a0e1c1c316022c141108ae68387070c58a822515d1070e10f821d15e506a6290836107f6043a0d2c41f0a6a108a0ccc5c30886051a0a6c331053a047a0a5c4a7090d051e0a3841e82930854108830305b6017a09dc55f1cda11f402c4017802e04ea0a3c0170b6900ce00b8032816f005c05b410f802e15ea081c017089103ee00b88ea81b7005c24e40bf802e22ba05dc017021d02e600b8f188167005c7cf40b1802e0822056c01705b902ae00b8918811b005c4834089802e2312039c0170ebd018600b855c80bf005c1a24059802e0dfc28d8fdb083e126417d40558be612c409e863504ce0342025c27902f6189415285f300e50126264820e808f070c0fb88ca8083005c279845308f63f6c2c7837e806b033c012c29901f1008e1c8851080431a8c4ac401f87020d8a00ec569082d005e01080170aae152419a8551065a052c024801d091e007c26c802305520b140cf802515022a0c46b8a7108ca3c047a080ab1091009602483f4803f009400f82c9009201042b889c513d6280c0868046803f007c212801d0092155c00b8549091e00840a385510296135401a8a8114e229ac232840f0996212405588f8806b0124010846700261ab475084110119007e01080490aae005c2a4801d091e007c01a804100962a4c2d18aa0809715c4020c01d14e900d62e6841a803f00740248557002e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c437a462582fe25f2294c3b71cf1144e3e0806d02cd046e2b281d50a260f140bc8707061d0346072811b013e028c7ae81ac819b03347c180d088cf26f424284f50a52119a2c7c4250179140e47b877683db3be40f6422f845e208a263c2470c06077c01b80a6890315b42df844f0c090a262e586510b1d043e2b480e5089e0d9448180a305ca140a042c39106fa0214240810e8293052475a420d846e083426340a7889e029c1444535870225f2295c75f12fa07d437844838af21024241803e897312141e9852b09721892025c5c90096158228fc1c1035909f610480e50af20c2c13e83390cb5110e28f820887f70e0c1a842a188f611dc236856908860a841fd8060826f170c29a813690931744374483988f60e3a41bc18504a60fe22a8c5c90aa120b611e8f7a84df1594137481189a2217a18fc061065a0c7a258c687039612c4282469385b6084207fc0ff007519ee7e686ac819f0bec0674621843e1a4a2cfc1bf0b3d14163108a2d0c5100d623e803481e703e407982991d550bb6176850489eb121406a435d8566080a050c44509ea0d7c1c8835d088a11dc23e835f06ca0e341bb855f0cf6018427c80a089eb11141b2855f083d0e3e2e8854886bb10e41c7849906b900d601a80d4883b107422284f50a363c8220ec4450839135e110825309ad183622286b8854315a42e182a109ee18323e9ce3d1c6e196471c46b987221f4c4d4835f0d72157c49c43fb871a0fec1ae47d3871a0d7c1fdc3fb132113b627680a48f8f170c7b74775837e258a211c5cd00c2023423c84228edf1db441c47658b92083a3a3c0e512fa240c01d8f5f03ea231a14fcb1b053e35ba07bce030ae635ca050c0a501ee0282377c573188916863008d8484b3096443642dd85ba16846f7842f1bf9168621685a08dd715cc5e64665984215cc601429f830a34da07bc29f01ed16160c281548317062c0c6805e89e30ed42c243eb8476208a0a0c14109e23dfa15fc3eb0cc904c62e782bf0262049c1868207136d1ba609d847d1e7a20940d244578abe115a18cc31900f60edc1d3466d8ce219b42b746d59a1236dc0388e308d3b157c79b4699856e1a6234dc00b107d1a462d585ad0a4f149c348469985c606b20cac1b903291a5e2af82b710591a2632b8f308ccf199c4be445181ca1142333c37b0cba1d7a2cec21704a21a221a6c34d0b3918b62af8213042a1bd414a8327049d186e2d9897a807f03943af803f03ea066c09cc32902711146051809f095e1142307c21f00c507b61178810807300fc01c81ed0edd17960068015169d09ae11d826a878b27241e245df80be23d40e8817907a223ca1e2cf8b06fd0c6e5c185731789052613880d280f7018c5e08565173601ec5db842b02922e941e28bb080f705245d2831b172204ec5b985e5178a15cc5c1807b04a22d542ef80588bcb052429e8ba482930c6c5c885750ae205245c140c3824a118c061439b85fe0e6a18dc60f0bca0c6a307c72d0d5e17962f28b54863739d4031831b12f6087c0aa816d06822e0a2f2c31b178215945cd8063043e003c005800d174a2dcc5c1813b176e1f1c1b4414982922f122efc45d10d914f623d80588637157c5e08f6916f50a3619083b11e5e1d1c78a853d0bbe18b418d828d0cce17922efc5e30bbe0b4c33343218d2e1a642ef406380c61a6a032c55506920c82031c6cf0c1e0edc3e980630dd600340328abb0ee90196367860f076e1d92031c6cf0c1e0edc03187650ee9018e30786cf00ca0edc374860f10a61c440a981af0e5a1f4c367806302fa06b412882a9040a1a74424861a80c71b5403d80630d391b560e681d30dd2214c3888155042e157c031869d04be3f8402f40638dd2183c429871102aa085c36787d30c2e1b4c36a86cf0fa6183c265806300e22abc3b686ef084a20dc05180e5109d0196367860f076e1d9403287748ecb1b3c1d487d280cb1b3c30783b70fa6019436ac6d50276186e7a286ee80cb1b3c30783b702fe05e40e4817b04a21f4c42286d300c61d943b1876d00ca39ec35986ef069e000c1c0897d109d018e26583a70c360f5c3a8837f1d42018a429c6cf0c1e157c7a1876b06a6109442987750c3612ec21084cb0da9214e30a87d2909f2d0c2b18b408d371a6c5e0484984da01ea422c42d09962aba08ec11d09f2217a41fc55f107b1aac359871310731d547aa475d8eba084241ac3bf036600847e14833838e05e2417c55f05320a7c108482d835a01cc109481b9e3e16f240bcd3f0ace386a40ac445088e15ba116c2bd045a017a137c56903de154c2fc414984de01ee03d855f02923e9410842cb859605f2289c3610a2520464728a4104be017a407c5cf042a194c10982e7052a017a406c38f08da0df2349c2b30cb2133c47146698e661db22bfc4cb085e1a4c334857f1129202e006879a90131d0400688078016335a402c125117d200e008800d17d504d654581350a520dfa3a0c74117dd20061518f968ffb1fec6e384cf1b651fee26584cd1b791fce0be85fd0bb20cac13f47e780060d5209ec00b0fe5034e2af84850f1a1f9c314813d0d1e034a3fcc391126d153e3cc82b30a9d1636128858c8fef095c43647f588f60a123f9c1250ab50d5600086af1d1e0d523f8cd330ace376a3f7c3b905dd1eee22e8a188f0f132c38f457d8abe) (q (ReplayFast.packedGroup 6 0x4ae359876d0d5a3a84095818103761aec391827b1f8e245a0ddc6ad1d4206ec3568ea100021b7436283d91f8a0ba40d983bf1cde32921ecc413071310b42158ca885d3329c4708db6830306043568ea10d761acc3b6872300c63b3213dc6b3115d06ee7e38b5e830304ac3568ea1030104ae3568ea100021b74357872d099606ec0958b5f171a10b410e8744825712f426184cb0d5a3a840008e7b0dba1abc3da872d02560d4c1a8866107de09ec1c48fc505d10e263318909064227cc640849500e20c1423542e999520ba474a427b994e1f5413d41bb89962ec426586ad1d42000473d86dd0d5e1ed4095835306a20fbc33084bd0986132c25d81bb0712198c484832113e612543c8875b056a08ea1c4cca91d2a0ad610b82b4837706ec6538e95042e0b0c41141bb85863f52095c42d19490416082812b001a001c00885e5184a309c56b8be9076e132c0728f91185a2abc212840f1f8a1534615865f0702215a0d8c2c30376073c0d6412b8d661db40d8812b174617b470242b58586297211dc101071104ae35686b30eda3a840958ba10d76060e3918ba91f8a2e9a095c6b30eda17b43568ea10d5e1ed438881831b5608ec095418380e233e4209818308563824156cfc51c1508ee3568ea10cfe22dc20984250856382c11d80a483631acc3b686af0e5a021c25d81b11746309c70283b7098a12fc73c8a57084a0e0424d82ad1b5a0ad470a841b05d6040473b8cfb0c4a2c9a15aca6f14e617547e284351c263c441ec87b8855b0e8c2e781690586006410986530e720a5410b82ed050604044818b26836312ec3568ea1000239ec35787b50e5a1c4426584c3097a29b45348ba1025636ac0388cf9030638247e28e0b08562424182873d06a60fbc24a846a83071cec7e1864b109e2c92095c5cf0586084c1f58653042e1a247054105820a00342f28c25184e2f541db8844820b000436286dd1222041448984bb099610b45d086630d3e3a547058e09043a3f541618daa820b325c2658c988123087429240578c0e1ab4750809100ae2d445a986bb12822d647e28b5680af000436e84bb00ae0aa435082171ce63a540d9842d055a03867e28c4081231acc2e784bb0c6e19ec0488baf0ac217fc03d40918d5a1be400086dd0976082c0868057020a0aa409586a1042e04047398e771d2a02440d881830862038437682b48c0f1acc3b684bb122a2d8465183b70c0e295a48ac6b30eda1ab4750891516be1aec391891796ce3f145b249158d661db425d85ed19492446488800d0bca30946138bd5076e3eda488c6b30eda1ab475080010d8a24447e38913974638143ec8e711c2a3f147094911992e326435d8723193e3f1464e490d84a621b2276c5751c2100860d980210e750f8e12a83e289d3243c27440e98b8e17e425880e8881b109420684ec921708741ab49078ae236a2482c4250cc5240635686df043a39cc74a81b3086639247e28e4a91fb23f473948ff96c21b443428cae91fb085c02848f9800e003456a48f7969a01c45a54473802200345f340ed88e603b406748f38ae62f82477c5731cc123ae10f885e91d3001c56b48e38ae6387a470c42d0fa9234e2b98e28919f003473c48c98632054a463c3810905231619981f1058a06b23f9c1a9050a15941d2468d83aa17241d289430d1a3cca293c1d51096176478f87070a4e3efa201c403092d00d640680a100463ab401a411b892e046c04e444f84da0272201c1d50aca06a43f9439f9dbe188a192c90f0649077e2b481df089e043c1b2840301d20e7a461c4611e8122fe07281a28faf08943eb48bd9d3610f4055464d8b9a1ba228dc4c91d09076e0db870707960ffc1f285210a36076c326873905c2099245dc3d7036d22c600587ac915f1db42f648ad857620ca3f3c0030f591a6610f87e6853b075406841c785863be452e81d502f206b434c81c70539119e13c84668d27173c13686931221125e17c809d03aa125c1e285aa914f1a8c2b0826904be075417c86970bbd110626884409143075418f87f2910f0cb447a487d843e163617c858d0139023612b800b07c501ce03981d5011919c610f84378f8a0da2039c2c305fa3be40ea817900e606b2046c5cd0ac2152423b84990dd205f43f984370bfa0c7c046827f0ce221f20ffc7110e5a07fc0aa488587ae3efa138c3b904e121fe12b800b12dd21f6181865290ef107c2f9c5f303952186150847b10c221a6150847b0b9218f420f843910d23d6a437c47b101a3f6c046863c90d3147428248618b9612c42cc485f800e04022f3c21f08563a9226fc21d040109c60d984df02a5099e24282710bce3ad2069c485015e034c0e582671e4914ae0b7817307f1149673b847982da25ba237c0071281107629e882486bf21641af403f8a5600fa050c0a108fa107479e403f881215e4292803e86bf17442228ebd0b321fb4237847909b2153449c84f906be240c1cf48598ba202842228ebd1272166423b84d883530a141c881a906f50a8615080c0890714ac241485781ca3d843af45fb85520c660d781ac826f11f409b42078b9a1ba4429828083e73b342e082c30426085c14a85fb040e08d4329830d016e017c25d81ad03e606bc2d6815707ae1c443b5831890a70b0c41285cd0dd2126437a81d7074610dc046484f87021892378c8250586) (ReplayFast.packedGroup 6 0x15841c0849906690ad62e682b4857f21bc02042b5801a321415a819917221ae44828dca856b01040c04295803e05a4161829510721bd41d184d104450ab60cd865a852b04ec76642918666114c08f4189803e36bc17e801904a217341488cfd10da117420f81890396238a148c0cb11c5010631e847b072a010420f42558b9a0952137c5731a3d0956736847d01ca08ec26982fa8447088c766423b88fa0822111c49903eb016423b831e83e7173422041e59de639320ddcef3003a17e42ae826e83630ffc1f241818ae6373201ec03d1df905ae2b98df882af15cc71d401f8aea007a0a2c21d194904162b88dba81d3132c38440df9bca01c468340678b2e10941b283af05dd007e033801f187d015e1eb87b8803f019c00f80571c2239245db800d1c5e0ee40108b3903661abc00087110d8a3f0c027817f065d019e00f805701be03a45aa8c35189206cc1dc83870ec61b14747804f02a6019c0bf80c70a1d03a66128b4f18560ee40d987ef052200441c38ad717d21d8c3628e8f1ce2013c7e18bd500ce05fc4b940df803e015c00686b30eda037c07481051762243c18a83d7073a2f0c5c888eb1595041600686af0e5a04143f7890f1b92396c18282eb1cba346c0698ef2820b00344878e37036639cc71c821f1b6903a600686b30eda173c0748bb1062a0f5c1ce82c30426085c42f8aca81d3173c00686ad1d4203a426587ef05861054109845d042e0a1442f8b4081d3003471b81b3056a39ca06fc01f174a003470387ef1c35007e00f805702261802017c1851671007e02b801f02d2044c18d401f80ae007c0898514803f015c2b2800d11221cb406f811301d204147e2801f0b2e10944d488ef060a087c42f8b44803f003400086c10aca165c21289a9001a2c4c0c28069003e00ba074c1130aca3b3448780e88227171c76f40e991221cb44288879060a38ea042c3610109037e00686ad1d422244396856501be132c0828fc502261e1c20a845d1b5e0c141758c9b19fa03a470f41139de6234a082c5cf1dbd04061c0802e81bf22443968ef31c1a3b346d583050559015e02b8ded00ae307402b800d1bb21e6c6f24099816e06b202bc10500ae026406f810116a62ebc3f48bb8820305a40808b5116ae132c1da87230cbe1db4177838105ea001c5a58483157d040600686ad0d663a843b68bb10d761c8c03d8f2b1791037e2bb80df16a600340d88891171e1cb47e28bbb043e0bac4bd810116e2095456487851779037e06f857700f6132c0898ecd169a23dc0a285970826001c3c08abf0e5e1e145ad8fc5060a2d620a2c42b1f8a2d62089c57700f600347e286ad1d421aec77986ea81bf2ebc5a8800d00021ab473d8ea10f123f145d9409980ae041404c83b70226051406f8c4103660a4456d814100222fb43c286ee828323f400040df828a05041db80870c6e003444888cf14ae1c4439687a10702055c06f816b036613c42ee868482d7370410f82eb0202055468986251675037e06f8e5082af003444887a1010e18dc2ea8e4901bf0edc52b849b036613c473982d301bd05062e7867f028231040d9829115b60b0c00c821307d626dc14a8217061a017c739844900220e045f6875f03ea25f20a0c67f028105161db82ef001a001c00884cb02d2312456e8bef118e197a089c3b7022605144218c131576001c0088adb17da1e146228fc504aa310c4bd821f0e5a0fe47a1817f0a6a0d3a0a2c67f187e050600685cf058600641098295042e02dc18c8e728227132c7c88113022b3f146254113801a0bba04cce2f00ae041404c800d000e200c56c878501c315cc61d409980ae041400086ad0d8a39ec75080990f1230e47e281128133000436280990366038441040999c6e1ab475080011cf6145c2158fc510f2171c04c4113986e06cc33080e18cf239cc05ac425016902662bb86cf0ac1015e0828057001a02645ec8b5318661f6462181130d3e0382089c7d91886044c7e28c411ce21b2c2f64113897e13143ec8c43076e276c4ef863708623f146208e7103661b1c36486c50e1a1e843b181570b0613c43dc8223057d0266008800d013204545a68b51169208742658fc70eee1e04747872f02250456006811509960edc7db84cb1f222f7c7e28bdd02571f0c32f4115801a30445eb821d085a3a5436f86e10e1e1cb4089c15502d6080204cc09916a22d2421687ff0361026604c84cb076e3edc2658f9117be2f4c13388f281332f5c216869f186e026425d8fc5187208944264099885a1a7c61b85cf1f8a30e411286b70cae0b0c32940578256015c5db86b30eda000436286af0f4218dc0a083b71cf2295c24d80990aee1ee473881b30cf223fc1d58ebf07d2142c4fb84f1022a044c2ea8f7e81330504359876d0bda05041db8e7914ae000436284c5097e060408687d9009a05141fb80991f8a24046e0409989362a742918793013208ea0c0ccaf19063f143688524828336cc4808ca280af04ac08281fb0b9e06040a08b61036215dc1da871917760b0c1098057123e079432941b180f63b320a0c12b03021acc3b685ed076e39e452b849b0d661db400086c50d5e1e8431b84bb098a06c43dc81b309e219e475f83e91ce60b4c2ee8140836306c416e81f3003106c61d182c30362203a0c0c0010d8a2ebc651810d0cfa38cc33c8fc51c61))) (q (q (ReplayFast.packedGroup 6 0x3e201ac573004b009401a838f08da01cc07d81ed1022221a07dc0450aa217443ae838f08da3d8c12f8269078a03ec19982351dfa049c1708097087e0fa207dc5510bbd01ce01a80250ba21d7412f8269071e11b4424855105fe3b34055857b0ade0c6407d83330572281c33983a309a2088c03940fb8ba21d7412f8269071e11b402f824f08b216ec0e8812707c20cb40bc80fb12720d3218cc5d10eba097c134838f08da19fc0f9805f065a116217fc03505fe0092039c40500e5072e02f81d1106500d62a880350c9a009401a8853039500d60128849070e00942e88319006a3b2c6b74319804a174401a8f69004a174418c4387900e301a17ec5d1057d01ce1be837b08da0cb2012c551004a0bf403985cd1ed219342c4837f813a257417c40ab904a3a6c02c8387015501ce01282fd00e6193479580590932204423b88a080e70bf4012882500b2126445e80730add0bf62a882fc859b133c40c82b30ed21cac3e682cc85fb009401a82fb892e159c0df81d50a26027209dc47d0685009609d802505fa0bec23d8947181221bc4158c0285fb00946008c0d05f611ec2e486e917c60dfc1eb864685f7009418942078b92081a012c55105f604ec6b38d93004a002c20140258b9a1abc39682fd1ade15b4012820f19ae31d412b89670f7e364217ec5cd107a3da46c742fb9ace0bec005800319ae2c240118d6f0a223cf41c083d705f90bee359876d1b2a206415983d71e7a0bea09dc035083a106c18940258b9a04ec011820f0049106e21180351a56359c6c98d6f08360a846c8442388460c4a0fac1f303e9108e01a85cd1a56359c6c984230c9a335c005883d1f8a363a211cd910837087c43f84038c9a335a200c3d710310fde1db884687df0e3c351845d0be90fa619685a887b317342a4430587de0c121d9cfdb090d078625081e081670d1c05940ed8a8603b2116c2b704590e8e1d1880e815b172c056414d8546053207dc54101f501062e48040814f029c301439d84ce12021cbc3270d2d0e1e21c843c870b15d44714267898e07f20a4c26702910c361fe87308033053c00c430589360e12046c56b0c0900d6182808d061a00d41b0c55108050c360468305180e36546b3836100462c24001830c86c3359c66b800b061b1ab43958d2b054236441598e8c811b023423e86e906fe0df42e483d707020c341a1c78b06fa0be42938037019d0c366b782fd88762e0a046c305061a02343e38551092d0236046845d08f60bf46728dcf182a002c197c3350d560f5c389881885fb027419a825107ae0cbc17e4335813a0f140db408d80b220a419a8dcf1a42357c6278e63011a399219ac37f07ae0df41c0832f1b4610ec5c8432f813a0944194c2b30f662062186c3051ace34ac6038d6f19ae002c1868d910b863dbc18cc561107e363a186c6ad0e5627f42a88d92812b10cc04a43058ba20bfc1828d6f10b21ba443482a10ac20bec154862c860b301c2e886e919ae002c15f8b8285ff17442a888a685fb34844368c4e81f713dc07d875885f7335c60383e71b290bce1798ad300162bda179c003000a2f92143c2871ced0bc60388cfc85d30bcc71d42dd80f61582059c6d9016610b46e142d3800e225a048c16f01210afe359876d076e3a042f642b5843e14aa0a0c1b3077e0502146c5751c0d095667882b5191d05be0b9816f06d506260038ada80ab15d46d7403f87660a3200fcc8f193606a457840198aea006400f85cd02d200fc1478055186a062460e82f10625062600385cd107a15cc0c4851508f6081e258841e83133f141a2847b18a101561478185000e0154357871117b6185c60a40558ae6015462640258b9a39b423e84d3083e033c0128fdf06520d0a01fc01915ba006400f803f03e607d4147403f8032007c2e681691852010418940198aea00640c4803f003e17341698573040e1ba42b0885f043e018c2bb8815083e117423d890d1a3d081e2b985cd1c3e0afc34382ff08fe0d1428240198aea007c00c82551b5e209429e81808033007c01f8b130b9a05a45948ecd0dd200640e5853d040d072e20e86f08313062401f801f039615d41698185001a1abc38885cd0ac2185c0aa821f0bee20f436942d38ae617345948b4508f6158420f85f30961072e2ba800d0312007c0e5818504aa1abc38885cd190a36bc7ba8dcb104a0a84031883d1b45095642f821705f9072e01f8b13007e007c594864f00ab3b342e6886108f621dc02a4189807e007c00681890d5e1c4459981850c2e32920c4c00d0d5e1c44599818502aa085c17e8db480ab173423d840109f6107a01fc575003e06240e580550fc21d540f981690ae600fc0fa82bf1c3d00fe0f985cd04aa039417f8423007e15141c08397019e11fc6ef834f076e2eaa02ac189003e15d402a42b5843a1f7202ac5cd0ae6015415a82bf00831fd402042bf801a1ab439585cd19fa243417586871de611747d88e1c856b387c68f890d052b11742a440558ae601543268e1e8397007c0c481cb0aea07cc70381f58b9a07d20e5c575001a173414a81cb057e381a0e5c1cb028a1f7214ac0550c9a237a0e5cc5d1216343202acef308fe278c02a81ca831315d400f8189052a0ad20fac561093207d215ac00d0d661d5415a81f30c1a0b4a0fac5cd03ea1582169cdb51722368c2e683b7069e) (ReplayFast.packedGroup 6 0x4f400c813b019e359400c8c0309960e540118ef30f1a0c7c2be866d055211a4259874f19a226f427a83d704a21ecc18a41e787ae1eec415413d819e008c09e413b804604ec6a9413d9de603b42be413b819e0e5401180191de61e34343857d063e0aa43368469097603b409d8c050e9e3354242882b08ae361a076c30303aa22b206cc09d05f23efc064865d061a00ea067c13d0406095406c80cf1a55036611a80ed0996116c31980d903ce1afc6ad40d988b6212c0e580ed01b1079e1118d610ee62df206cc3330b823dbc3378efd01b2079c18f4255840608d4265825504b324dc1c080ab063509561018235099624dc1c0865f0156096412a87611b950956101813d046a132c49b83810cbe02ac12a82598b820b7212ac22303aa1634164821701a1079e0ea82bb035a079c17184f3012d08d66d182351a6d08ee148823b055908d600c82351add08ee0a6865a846b1e6435a872f046a186c6fb42358b8215840c382f902fe3f0c5cd42038046080c6df422383aa212c11188328407008c6a98023027a07d410180191c9621f46c242238576147a101c0231aa617042ea802300323dbc2b082031b16394c3e887110e5a0da40ea84e1042e0344659420380462a1c03187d10e221cb41b481d509c2085c0688cac827b080c09e8223046a1e6460a873319c908d603884cb046a332c21586bb0eee2dac73d87bc846b006411a83c319ad08d600c8cdb013a075417c82510bfa05fc5ba827f00b20edc345876b11760e9a111c203004636fc0118d531a22392c00c821f046a088c6c5423590fe30fa111c671188904f610180231bda132c3cc872f1a6e33c46d1813d003227f44bd85b31ae104f660f813d1c01080e2e08f6f040608d411184cb182a1e6449b83810cbe1ccc67342238046088c6714235846a132c03889370702197c68d423580463444111c023187e3924005850c842b05fc02c42039ede07d43cc8937072633c410187331841080e54884651036221450c41f5804637b209dcd6d003234d209cc2f50edd04de1598cf6826304e469341119b9a15cc6b340fb895617b2055c3b71cfa17b2020c31102660c2c3144023804603ea012c2b30429008e01280230aa2055a011c0250082008c2a88d80804702ac011855105f502ae0208023004a173420e8f690c9a36042c480ab06fd01060128041022235ec01185d11ed2182c24b4111804a008c02085d11ed23b340988d7b01573d342bd4041804a01046bd860b05f6008a020c0250c9a17342a4845d1b6a1fdc683402381f6008c2a8802502ad008e01180251af5008e01186cd004a0fbc683402380820094055802306c235ea055c0ab008303ec01280410aa238ea020c041004a15cc6bd4041804a01042e8875d071e094422e884910da341a020c0251b6a010407dc0251869010602080251a910106020802506ce0444159813b03ea11f41be81370aa20e0407d8d811c86003416a40fb8aa2080c10a8d7f1d1a1cb47a189711d3e2c1c07d8c72842b00347578e928407379c6b5800d07c507d6669800d0d5e1cb47498e8d04061064685821d068a317209dc111056618dc04e81d505f21544128829702fe08143938e8f02a606bc0d68303027609fa088c041004a07d408882151b06087c006855106ae391a088c64d022107d604e81d505f209440bf83f906d6016410f8971042a19340fa8c5c842b343c09b8e4483eb19340fa8afa80b31c4439681530bf60812020c025042a0164693804111723542020c025042a016469385510081016600580591aa20acc35788750e5a353c102847b0b9209441654059904a016429e845d0fee353a10ac215117200640128e3c842b088c01285510566002c35782151ed5088e0128551042a002c357872d10da25ec22e80590a9220942e18e44842b094412b809d1b01074610e835c827308746394111998a006466940fb88fa08ec2bc88b504f903e62b98e6480af049401ac2b3099e1862011c47d0f16008a012c551004a145402b841d006903ce0b284ef02cd00d601a8057104a15b42e68f6901f2009202bc551006a015c01280f30ae628042b68df881e7015c01a8025001a15cc2e88f69107a397202bc55100ae009400686b30eda15cc1378f3d07ae206473240c18ae6397202bc03500ae0304012800d0d661db42e48f690ac215b431e84bb075637d41dc8b9a80af030401a80250302015c2b6816a80af1f7410b8111001a1f7410b85730d661db40b48e5d02ca059c0f881a71dfa0c6c02b85ac818315440798025006a00343ed82b30182157c2b3883d1cbd03063ee82170fb60acc00686b30ae6059c2ff82aa81430ed41db8bca806b00d40128019083a033a020c01907b2117448682591a6100d62a88139004a010401a884904de17440508251042a0aa41f38e648143174414a886c8083009405080fb00823054006847b0182170c7b78da3107a3722020c1d117f6074405080fb004a11ec1a2813717de2f6c129836b0082143a0e8c0fb014211ec0608345026e170c0128f6f001a074469b883d1ab107460068255107a149410e8cb681f703ec09cc515004903ee05085c31ede009415080f9801a15cc72e883d1bf102862a880a101e7060401240a1804a05a418980a1019f15cc6ae40a191de01ce10f800d0a49008e23e8023101a033c05080f30272)) (q (ReplayFast.packedGroup 6 0x55c058c097004a03646bd4097812e00946da4097804a02c404b80d501923bcc08b87851c7a2ec407b8ca4822f02c403880251a0d03260128157019104460ac81ac81ef10b4159877a8193009404b80c91af607a46a440c981aa009405880c9078635ea064c0b101aa01c404b8025019203dc23384171a1503de0a78cd316fe35fc05787851fb20e0409884491af9032607b80d5016200940a780711af6032468340f7812e00947958e3881ab00946f2403d8abe008c1ca857d0d0e06ac2d785050b560ddc01e4097812e02c40128de501aa10ac39f87e11869035606a80250de5035601280b1012e379406a842b043e1cfc29586b281ab02c403880251a0e018c5d88c35077e00342b982e914ad025e01280971af6009417c818f1a91025e0128d7b004a02c42c6809d05f2075410b821d043e09440bf819100b21abc07b80710a5a109404b83950f1a119c132831f1a16317408c80d4812f053c04b8ca481ef3064646800b01a233b206ac563089a1624052823f048a072a04bc2170146029407282a705da025c19d40b18046009471740959096017a047c10d0129009604787f90049023e0118dbf004a06a42b2856907220dec74d837d01620f5c1a3802301b203dc06a85a1187e023c09d40f79a5236246c38b81043e06cc16787b881b306a42b283911d360df43f9809d05f2162440d8623052e036413f40d58032354a067c65904e1023e6a9821f0d010096012808f019e03dc06a81111fb2132c6e58773172104462b381e9022103de067808f004a035407b8f931b921afc6e540f78c76044206ac08f1b45033e06a808f804a033c07b808f0246089c09b8947042e01c449b87990e5e0d74100811704a2009c01b83d30fc22fca091c025019e03dc047812d128e1e643978dfb06ba041e10b8226811f03dc0678025026e023c0388107101631245f783b50f0a14dc44a410781ee00940678137011e01c41ca84cb126e1e641c986fd0e5e04f408b82b302120814091825109ea335a047cc1d10160e5426589370f320e4c37e872f027a35cc159835d113e041c66889bd0f0a0f5c638808f1f0104f62e387bf0d0e07bc1868504826f03dc067812d09960962096c16b1add03de012802303ea033c07b812d187e089c10b8947026e04ee0118e4f00ae0d74688872d137a1dac2004137804636343b382b306ba1cb437d876b113e206442e8cd4825b008c61f812d001a008c2868e48825b008c6c38023027503de01180cf0b41038e32183d70b71033e31d8025819e03dc01280d500461ff449b838101562e4206ac0231b7d009607b80cf01c60094265807101aa04b415989370f320e0437e872f02120814091825109ea332426586fd0212048c12884f500e2179c32f86b302e633647ec8cda825b01c43cc86b3022e0034627411799ba26f43c283d70f4631ea06ac0cf01ee038c012811706260acc03884cb06ce24dc3cc83810dfa1cbc359813f021203541024117819e038c07c8d94804b008c08b87831a522fe46ab8057001a331c012813d1aa9045e08b812d099e0acc09b89bd015e12141eb838110560eb405587630ed239ec37c872b0f9a0d44083835d1d1a1c6c32041378566008c09b8c050fb62fb209bc02307ce3442096c023188e363400688910fc21cb43aa85ff1caa2efc7ec83b71cae233c1a7871905d610941c08cb50e8e346208bc0230b41038e07b80cf01c6132c0388117025a119c09b8b6a825b033c07b80e3022e01c410180c91999045e03884cb02d20f0c096860b08ce079c15989370f320e0437e872f0cbe02ac083810906ba081410d821d04320bdc0f1825d1d761cdc214811683cf132c5bc81378f8602aa096c203026d03561288123025a016c49a8f81135a11743088429084e0ec406a8a1708d504de038893703ce3482071c0e3004630fa071c0e30046354a071c25501c6119c011813705660f9c5b883b70bda14fc2978769084a07fc37c8217043a041c62f810b014904de0118d19001608d2071c13705660f9c13780c988b6212c0e58333066a02740f3834301c60322137c0231a2109562678136846b2aec1db8bbe826f008c72740f78046033c03e879f026e368c11a80f717ea202c69240f7846a03dc60e87990dfa1cbc6fd82b306ba227c746821d19e226f43c2848507ae324c2df82cc81ef199411a87990dfa1cbc12a80f705660d740848205043a048c12884091e39095609a828119e21d0c09288d4846b008c6f98c1b1b4235b400685731be2015c677813d937a0f5c742405784a6015a09bc023019e1e7c0fa813d08ce04dc60788b119bd04de09b8c23040702741598251112504de23387990e5e1ccc09b8898827b033c0fa8da300461e7c1018cf1027a308446c8c228193032401d4203926e079e19a830d068504f600581250ab6380c2d98056827720ac2ff84851075033e0678023027604f40f38ef30afa0aa477983950f1a0c7c343866d08d212cc697839500e23324242878509ea115c12882050e5a1cbc3b587df0e4631b20f3cd37027b080c09e80190276132c06783950046079c6008ef30d0e15f4154874f199e121441584571ad1079e101813b027a006426580cf072a008c0388ef30f1a0c7c2be854d0cda0aa423485e70966079c242878509ea20ac12888a30c5d079e7798cdb1fb2161c0f38cd88407) (ReplayFast.packedGroup 6 0x14c09e84c903aa0be404e817f04a2016437d86af0566042402d8328827b001408780a5006a32840ea858d05f2027410b817f04a2016406887c51a09014e64b8ead03aa163417c809d042e05fc12880590d5e002c67c805301ca08240518337029500d6002810f028204f40ea82f9013a05fc128832900b200d402d86ae827b001408780a50282381464b8b25000625c4388872d0682085c159813c82832cbc4b8811c827b1aac37b84cd05b210347a041318b4a3a32096c1b3077e013a086cea1056613347d0810d040904760ea809d05f2094410a410f800a043a06ac00301a9043e01281d505f2176419588c4821b0564084410b921e035a07ec32d0981035e343832503763bcc24487250e050356034825a809b07041324005800a01346d740518f5610446dc842b1b3d01360028c15004636fc01281d50bb223d41eb8db50b26000c5894005800a34fc5fd802503aa027417c82511606000c357872d040a0aa40d681f10bb1001602680050b1a04b40a2404d800a0134274858c809b001402680a516b90136026887d00a20354645821d1baa3f143e48dda81ab03547028c97085a1a7c7e28e0881ab326c10e858b085a3f143e48e1280a3191464f8ddd1c163854216858a809b21f4026811d00a2322c10e810d01aa37543e38fa5079e376c12481b3077221ca06ac7c71baa0f3c6ed83b91105014602882170b1901460288c97014b08742c6405180a208742e688250efa1dbc0d986b50c3d01461db811d0b9a014441287c70efa0f3c35240518d2a1dba026c6450b1900160268005121e04b443e8e38800b013407e805101aa00146128b250d32243c7054005809a03f443e810b00a2035400281df1c39001609884cb000a029206ac0d7184a04f4705810f003a33e406a8e0c827b309410f813d086e33e209ec21f0baa0394148865b02fe064c0aa83f908aa1c4412884251d463bdc2bc40d781ae21f4085c90f1859035e265887d01ae04c400580a583ba165c0858425014a085c1aa40d78996039408780d7042e0a72098c90f1a01035e148865b02fe064c0aa861308a9014643e890f1c29013607e804d00a2009406b813d02d204c45cc413d80e2050409e8137176105060968b6e81af048c5d7405180a22e8c5cb8ba1169e2b1400186ab0e261a640c14051972e2e8c03881cd16d9013607e80511c0e00940268de501ae01c461940d7804a054400580a902821b540388fc51c6501366f28c3503e6000c03489710d561aa435987110e5a1b1c3618e2f0e7e0d0410b8425014a028c08580d7009a0d2401641f395f63ab40ea858d0766176410b8493111105461e186991661014e67c807704f214c2028c169026203f4028805302a2305c6eb8ddf0016119418b415182a201c46134151876e021c3e2800b14ae39e424d86ab0d8e01c40928a731c2e095c43f887103aa01641f9821b055e0544114804e80a701441f681d519fa05e40e6809d0b1a05fc0f98251042e17047b7805300b107ce04e825103aa163402c821f12e22cb20e6c1d51d5a124442580ed106603440d682451ddd01460288dd9076e171c0388c27024a1ccc3b68687036e0f5c2ac83a7164e12ec076865480a3014430e8cea80a3014403b82790b62073406682a3117d01461db8cfb09961dcc6808fc519fe1c8c0d987630eda0f7402840fd81fa008c70340fd83e61734011825501fa111475e813f083e103c269824b11da123a07ec0fd04aa209412c80a903aa06c601182c71dce06c423a425983aa1734011809d05f209440bf82590b1a016410b8f430ed6014c60b8f551855014e357876b0d9225c412e83b90366014a12ecb2b01a233fa12cc5cd00463dbc2c6821f1c39095601188250d0e07540db83cb03631a740d840058016001456b40fd804603f40258b6d0b9a0e7c12a40fd8b9a008c07e8259088a04fc20f824b19f90966412802303aa027417c8b6d172e2d3c03d825102fe20fc1fc8003042e034456240fd84aa02a42e68023088a3af420f8ab30976134c24783af07560fd43b4810b07da1be407e4255904a008c5cb8b4f0d3601ea11fc5711ab908d62318d1e84330db42c9420f8ae23732101c5711b8907fe3b58ea30d5e0dbc40c41f58ae238d20f7c5711a2d079e2b88e5883c7133c2f68f731d4d0726003806681bb000c06e419b8eb23de40cf417588fe1dfa0acc2510aad04fe2b485c3041d04f6057848504f2101a09dcad100162b9209bc1370262048c00c813b000e2234732413b83f600945a241378ae604c6096813102462294603413183f60094584812d824607ec01281d505f2027418782510f3207c439787e50359048e01181171aa5046638a81750392016208bc0230232045c091816911d6168400e8e4a8247008c6f681190032393c08b800702d21acc47585a10eda392c7ec8e49076a211a08cc0231b0a045c0fd80250046075417c809d0bb209440f881ad055208143968971187d045e0fd802500462ce206cc00d0d5902061c886670101035612b846500161ab42c789e8819300340088bec8163066c06340818722008c142808106f502ae0068718812f3f645c340818a4228a42a9803c809313241db80ab1dda0122029c04f00a61ee201ec4ad0a960202012c0251b6a025c01180c9010a15942b48391015e02c4012803d1a0e22e471e40c9804a)))) (q (q (q (ReplayFast.packedGroup 6 0x21b43c18251014900d601183ec8037001401a812f000a00d400d86cd0ba2008c0ea80650fda01142cc40658046067c19b819a808b0694022404d8d0a1674436404589e6136428e81b6806b00d461f8035000a011429c8e4c808b15c401a8005008a013429c8e16809b006c01a8045000a013429c844f1a2d013629c800b10620cbc72c4045808a00d4002844f1a21011601a8e11008a006c01a804d0016182c399876d15760edc19a83d710322efa022ce2f006b001429c8035008a0f7a01ac045000a14ec02680050a720114032801b186a00d45f88c5904da1d742e288d118a900d601a800480cb001429c8065008a013400d80c3185e316406bc04916b5030e026804500ca006c2328a190bd20f5c1db8335169d01960228005184a14e461d8465038e30f40ea82f9013a17f40bf8269078a3e84383877700be3a3c15b88c8808b0134022806500b2011406b80050036030c2278d0c8187391c1b380a908c61234756807d103d011607180d7009a00140e380450a72113c6818d2300922dda022c539038e002c35587130d5a3a8435d8723018622cc71280451c51038e06b804d000a071c0718539089e3434005853903aa38340be8269078a11c43d78707055208bc72140e3838e14e472340d78ae200140ea844f01ae33f401ac1c703aa182c01a40d788ca24f443640a5945e0b6c52040598a720012026c0d7009a001429c8059089e071c29c81ef0e661db40fa80a503cd035e0028539009a0014227857101ae30ec2d18bf081af113c0e385ef0f0208d47d08e648187399c0228e6880e3173c77c867f0eba097c0e5404d800a013429d804d183a014e00285390036046a026c04d1c22001429c804d00363764002844f000a0be446b817f00a601c467e800b07ce39dc03382a9042e1dc2038ce2d10c63412029ce0d10c633e2026c01b000a14e40ea803585f2027413483c50b560f4415b81ad0382125a00dc1c7000b006c697800500362fea002c005003600d400786b30eda35240528d5e809707540d640438d0e17340218420806b012c02680050036014c2e6800f0d661d5c3b687551a920f6c7aa83751ab200d45814053803634da026c0050036354c0748d488097001400d804b00e2357a025c04d000a006c025404d800a006c02680d7047d013600d800506ce042c11f404b8aca3bcc11f401b803630540028053009a012c00d811d09d62fba029c01b07be0012026c01b0186305201ac82505f2075404e822301da06440d8804d0359006e02980050036003c359876d0c2a1c4417c81d502fe054c0d781ad01da00d2032c3db001e1acc03283a881af188c34640c380a630fc02980c3000a168c1b383ed0c3a2fba061c053186901467798b44808711a427e8702806b373c0528db48037006c01a8c14803700d400280510186035c00783670bde1ab43b686e70036029407180fb0c3a04146748dc70ffa010a082c1d50b821a1c0ed40fb87b6003c48383830aaa080a071c0e91621006e6d985711b76187467085b30035030e0cc85ef0eda030c052890f01d2371a061c5690ae2105c6dd4051800a00d402880c301af035c07183db0bde1d543b6875706ea368a071cb0d07520edc56140d7801e17bc3aa8b0f1b3e0fec212810500961724670841f024a11742d988668187014401a80050bde1db46da80a5041e172476f86231b9d014601a800501ae17bc3c0875501c601446d08db307063e1c5c740518bde1e0400780c300a2118423180fb0c3a25a42cb8ce081f736a435d8dba81c72c3c58a8b110d762c3206bc0351b7e001401a85ef0eda0d9c107861d01ae1fec0218ce1014a33a206bc11301ad030e2f7876d1b720f6c18a40598ae2311201ac059000a00d431b82b300e2038c44e8009027a030a071c2b301c6002444e40e385662b6c56c809d03fe3db2038c2b30c2a226a01ac059000a014c01a8071187a1ab439580e3188e027409e825112f6315a071c5a309962fcc461861d18b100d60298059000a0d9c17c814d006a0fb2061c87d15bd02961ed881880e3003c0048ae280b3001402982f9013a07540bf8251014a2b44353805880a7001417c809d03aa05fc128861500b100d634387070345006e00780c2800b006c0878d2d000a3514159809d04a234ec1028329099e1ca41eb87cb0b72190a00dc10f1b5e014c0878005006a30c4612807100362d3c15984cf10fa30b40cc86d7088e0d1460b851901f613645f484f91205006e087803500a601c40028c2518622b5c5a7801b185616343e3831c80370acc1dc8399108e30b43b1876d027e1b1474786b3182e04b400d8fc280e3043c01a800518622f5461282b3099e074439687290ed61f2c07183ac80a7043c0028035186230945a78c270992014c60b85ed00e21da45f4805b8df21cac08640538b1a087c616801d07d900d601a8053000a043c02d810902820acc1f3887d03aa163410b813d01a234020a0c13d10fa38aa09ec3450f8e0e92084c1d505f2163404e817f042e094406880590f8a33e202dc0a51935014e01a810f000a014c02d810912e21cb4159889882130acc1f38af90096149a02dc053006a043c0028b2f175a000c00086c50e92389c3e386991c55014e0878e06806b043c052803500a632640ea858d05f2027410b817f04a2034402c87c519f5014e08780a5006a) (ReplayFast.packedGroup 6 0xfa08ec0231bb1015e412803f823a015c01f8dbe80af015c08ec2c31eb1015e01f802100ae159c2b587211b45015e01f8056822f001c29440719b9601c45c84113804a2c3a026c237015900fe0b4803f009a1682067c00d0311013601f804d03f600840b48947004a044c7178e490a1a37b201fc04d019e047408b81fb004a18dc2b987bf00c204842bb803e824307ec0128117023a15cc03087bf0235047608b81fb004a00840b48f930226251c08d407b876a0edc03d41138226202208bc117029e00840fd802511f2171c2b085d70fde2e6a01fcabb0ae60edc01f8bcc81432aec2b980a0807f1acc3db87550f0210ac39e89090a520d4c2098509092a270c01f411b8d661d543c08abb0f120ed44544117804205aa06fc80301d9033e067802101bd044e2e389bd090a12e41d982771e95033e026811303f600940ab8053128e02bc1c080ce822700846f241038ae637a2026c5751c2215d41468021009a0bc46ec404d809a05a45d281131c3a170446d81031c3610943ff411389961dca081c2471e4e023207ec14d034103b671b8e3910aa2ec2067ce370c962ec205ac865118220b402f409b8aea01366ec80218042006402685b50ada008c037404d80420064026801a80b315b402bcef3030101360b48021009a15b402b8059004a16840ab81c90c9d0186006800715c101661c28057804215b4779404d8b9e03f2018c0b70b5d008601080310ada1d94026404f908e1ec41ae404d80460e12018c021088a00c42cc845d028e159400d835f019615d40118c291c3633f45d2800d009900c60108023070a008422289e30062008c2ba8e2102d213746d7805719f900c6010802b80460a32010c1690042013c010814f005605a402c80311c9101662b68865004e01643ba81bf0b3e0f1c0a682370a02011c0fc80b700be06843e0809b00da0c1c31a8061016a174c7b440b5866e189a018c021029e00ac62485750042053c015800d1c6e397c4468e1a8043008401885690103105c0ab4031804200c47174053801a001c56c40318036008471c8031051a36d401288eb166500c6010828d004200c400d8c35001a055c61a85cb02922ec476f8d071c6e133416c8685016a0772018ce3d004315d400d80210ad209ac20b8102804300840188e1107220dec1eb8e4f099e1ea461f4021803600c40108e1101da36fa010c03102d200842b2802f9d6a1682010c01b005e00847248e4b019e2eda010cb3f1caa311c0108bbe8063006c0188081004a014c70e8daf19fa087c3ee40818062044c2b28eb50101044e0898030810302041c2411382d21fe426e8e1b174a043e00687ee806300c42b2805903922d1c594816901ba20244464031821e006c0188b4709922d0c5a08b130cb20acc09840318036043c00381130992165c42f86ab1e82085c37b8031081a0acc6d740318992061400386b310be000428d8f410f02085c36083d708ba3ce41bc8425070200c2089cdcf11d6398a087c01b0226193c00d800701f213242cb806710be1aac7a0855f042e1bdc08782128227172c76f8113168e2d045658add001a139a089c4cb000e217c2cb86ab1e82085c37b8f1b021f0aa42064085801a0212010c3b90041040e1c280fb030103f611b810281bb3a6c07e84af1f9102265a38bc71cca217406e402b8056022400d41038ca2084a027c267009d029e0a680f2811330fc2b68169189e137461a81a915ba001c2738b54810f15cc62c4085802a23a203fc00709cd01be2ba8d3e805700ac1c2802b003615b40b481a90ac2013c2e9856d046e3cb40a681a901e5013e30181fd014e07c4251402b80560a34006802d0aea38442738ba4805b15d4710402b803605a41ce82890c1615b42bb808500de219433a8e390fa615b400680871b6a2ccc5d880690d5a1aac354879d0d8e1e5c361802b035e06e4027858100fe0ebc1f883c102520d941c08177071a040c01688270a0e050a037c01b02d20e742b6857710ca19d403780891c9615b404282890c16003404386591b7e2edc59c83b9123a01a40d786ad0d521e74361802a811305a41ce800d011204362738bc2811300340868659001a139c0b4839d0112015c5b94089899215b44de80af07ae02240bb8f8112f2176c2a7410d8512139c5c8406f9c9e15b400680668057059c0b1821702fe1f742f0806f0055042e17d80048213008c51441058b9608b207dc14f026d03b60a78116814f091c053408580460212074c1210009038e01184508037006c5fd40458b8a0d6200dc0451aa6006c0028d2a80b3159402c40c385860faa00dc01b1a7e202c6a440a59e2e1e0438f4071876e17aa032c00d0f590106545804080b30f24225836480a70014072823a808b008c69f801b8b220016002801b00b214e4029401b80b2006c0228d5280b3016400d80231a7d016600d8059047d01160028539008a006c5fd4045803635742b8840b008a006c0028065089e33340528cc5198201245b54065803601143c1800b08ca049420a87790dca1c02022c0051df21a4c2e78053003604cc02280710eba097c0e58333057223940f683a305ce0b9416b8c650976129420984d50eee152c73d848b115625142328a290f4a3302022c693008a331466188a515e9014e032801b00a608fc6a140a58ae2330a032c05300363ada022c46510c6)) (q (ReplayFast.packedGroup 6 0x1e0478b8b4080b308842b98b47000e135c627896f1a4205c4044402d8aea386c110842f09ca00b2026c047009a005c6d1801700b101362ba8017009a00940524001808e005c6df82210ae600046f6856d03c9000600b8dbf1bda005c2b685610ba613b401280cf187e2edc59c87dd000225bc0348d110d8205b408080ae816f003460b40b5885e08843d340ab9c2a009459e406d9b5a009458840478056053c2b98575015601b402340ab804638a440e8828808f02d42ba80170ae6011c11080ab000e05cc4b3872d0e4e1b847a1879508663a7c2d383530bc60a4c1d881e0816b15d408e40ab8aea008c6ec8813174902a62b68828810b021478440a5802e00a46428dcf1b7e2c4c0388dca81373bcc42040999de605aa042c33904c203ca033c02916d22e7c5e78acf085e001c094405b95962edc2378b9a809b005c6d74047804636ba00bc0170b9e00fc1618ecd042608ac0af8098807f08c47f0402f974605245b84017802e016c01f85670ae601340148047005e3ad431f8e6500c20b62023c05b0052013401f8169008e019c58d8df7191e1e7c052405d885e0b6202dc05b009a00a4042809b0c7e017471b8bb1104230d202ec05d1d6a01ec1a5405d82d20c4c060805d1081026e7248c3f195a38bc72583b5015502162ba81691c2213747038e1b00ba023a02dc05b00ce053c05a80850ada175c31c8de5021e2e6a042c1a91d6a05aa033c04d02d2021202dc04d0052019c054863f00b6014c076405b80b6220404d40a9819e39246568e2f0e3a392a033c16900520134042806711f21e7c6fd80a91bea139c5cd40678ae615b475a806100ce055a05ac5751bb23b441c240859bda3b442d0403f8ace06fc0428167046200fc15e81d70f81011e2b381bf0eea232c28080471e1102b67ce8bb481532c5c64680a51bcd029e00a800d1861028e006800715a10286014808e813f003416c409b968e045c5e3408f8aea326a045c007102502161158f7a805f05a40174075885e140c31540718992029201fc567007d0136026806d8ada00da026c0230aea174400b8dd9009a30b45d4800d057e382a026c02300522e9464d8023009a10cc0118c25001a036433086df1c12041c047404d886605a41db88cf09b900fe02f80b9047100e66d687871b5500c6264871e805300c40118029046e06d41c2875300ea0adc0538104805300c401180210aea37640268031004615d46d7803f029e205c2af806d004205a45d2803909ba33f4006882104a61ab42128029017900e62af802301ca00e41cd809f014603440cb8f5d00e20c2419f80cc80e305d44f1847f08863d6a036c03100460084042804d0abe15d46ec8ba5057e0a32026c031006f008c4148384806300840b48031046e005c02680b5006e065403680e30abe084c0628210809b01340188237032a0e140828f1a809b008401885750ae63764708804d085600fc02dc085025900c6018802500b500c62ba80211c2200c46ec405b80e200fc010814f00b623e42eb8ded1bf62e6c2738de480b701c42b3808b00b6033c7248bb7077e2aec717405b80e200fc2b3856b00b6372c6e48dcf085623746da405b811601c40b4803f0ace15ac02d88090236037a045c57500623842038c071004a022a038c071004237b40388dbf00e2033c432803f013601e402b82170fba136c1598d18813701c404580cf10ca15cc01f802102d203bc03c809b026602a4050409b9c6a02a4099408b89da01c6038802500e2026c012803080e3008404580711b4600fc010809b0f3e05a440487ad1bd630644358cec80e302b404581691012219403c8057048e01c2056c08b10ca01e402b8247042e05a4404803f015a158409980b70ba61a3c2d783d70b2502b63ee84db0566343a045c03f004205a404588f901de02b46d28d9f0fde2e22045c03f02d200c404580ef837e236c01382270a0207dc07e408b8ae600fc0b4810901de022c5c98dd300c21fbc6dd40ef81de014c3d78db8821301e401f816900b6091c079405b80b603be077811b01e300340038ae281df012426487ad11a2001c566405b80a61acc356873f00b610ac72240c5857a041414140ad8d5a016c6ff8b9f0fde37aa01bc23700da02b44328165041a047c0788037021102d611b80b50abe084c10882b7023e0a643858057018a0eca05ac23710ca01e41068056815326f4057827707fa12dc1d040a7832a015a018c0310709015e02b811e80f308f40a6816480e301c46da40318aea053c0b48031102e207426e842b10422e92018c86500f202d4416803102ce06fc0984031905a02d44608865007e008412380b70d1e00c42d583ff07ca150433b83cd1f0a16f203cc16900f2029c0b240798aea0214432803f042e091c11e81330d1e00c41eb88d71d0a382c6d58ba101521f7467c406d866203bc08f403981ca05740af803900f201b40d64133816e0b1402f81b9035904c605b868f00621c142d5412d85b200b2026c017029e20740268e28811b10ac16c408b848e07f4301856b0b7e03cc04682a5011504a63c78bac824300340298025184902a6054842b1cf21acc1dd83bd0f021d543db85731212104c39e832108ba14241c0849506fa29a4235405791ce0ac201fc057007e15d42b5814f004204842e68023070a205c6ec820708fe04e467e41218056) (ReplayFast.packedGroup 6 0x1e2025caeb16462c7c58e879f01162c6201ac023000625c43968205006a1e7c3d68da0806b01ec03a40098abe0014007895b0bfa05f40bc815b035a0c0402f803f00b60aa4128817f0ada004c4cd85670ad6053c0258057001201ec25a80350e5a081460a8b8b1ee2035201ac971006a014a004c0091b3a1fc46ee8de119162e5c1dc8221009d002600486ad0e5608146d14057963601ec02b8ac5165e078c576405787522b72025c005001e266c59980050abe003c4ad85fd02fa05e40ad81ad0602017c01f82a904a201b401cc6ad0e5608146da40338066017a009c00f000a004c01c804b00ae0c9c0de80590c3a01e6007800512b607544a181ad00b63e2434885450b79015e00280130072012c007895b0129012e19880e7023d00e6007801300720cc4400811e807300e4007800500260ac402b82df037a012a009c00f000a256c11e824100be074c13980131ed200ca01cc005001e256c074818f1336074c0d3805f04820582019c589001d004e002800f0abe00cc03c8865017e07a405d805703a60c040884005800a003e0078d85002635ec265803914320dc47a0403986e60862009cd7b1aea004c04c8d6f1116132c095874b076e00e418d40999aea004c6bd89370722301c26587e7161101a6334884680273614007c099180e008c03085c90ac2003c6bd807b0751003e30480230332364400785d11dbe018406585611b1e335c2b680130b22029463a8ebd00d222dc5c18e8b042e1a12052c013044a1a145c1400f814a17240548d671dbe06646c88d7b0b22363c00786211b2902960118060806b30a401a8c4880c32a6c6c9403d895200f2018c0610061028604280a6807b150c01e409b885e1f5a04cc0231ae9025e000801a811710bc191408782de223203fc4c90b29002e001800b05e604ec57f8ac101ee2bf203ac0b31cf101c61da84a680870004010824e801f0664603857107b6003c2db88251b26010c25d8e8480df10b43a64053800a15ac6258c3f00de014c62486bf186901be318800480a701bc614808718960754002807100a6159c03f882915ba01dc5ed8c3f17de01d411085391829021e002806f07da159c20b407f80de0fb2038c00500e201662b38ee5017201640b1407180de127c1f6406f804630fc038810b000a159c29c8417182a01fc61a800500a601c4627806f0e822232037c56701ba0f24037408181ae30ea03fc00500a607ec2b38561004601c462585d308ce021c215873f0e5e022c03f82750101022e10b85b30401021e6118ad518322f9c264853280e3025c0438c3f00e2307461a808b111e2d52038c005067a0634038409787da251c002408b8856045201acc350116305404c84cf0566025c01a8c4b09c61f3c3b5884707722d5204cc087189d025e00282d08117008c0448c07025e0fb2044c023051d00d62b584170069021e0118087000a24c431183ec810f301c042c0010032006a038c95b00b601c2040c56702ca059c0e2818a80ff159c0b2816702fa06340ec80b880e307543e0406f8ace01bc7b481c5093901be4ad884b00be098c425818b02f501b60048003184901662b3805880d30adc119812680cf0054090405b85760b0202cc18b01722582029c56703d1013600680f1004a00445f98149010d011e0008d3f0032388201cc097170900c66058003161500a60008d3e804f000403740178aea33f2000c017000215ac0404017802e00a401280310002005c0b481bf0ad6009c0b38f0903ee090c19581eb0cd60b143e040318052005c0128023006200042b581690ae6193c18d80c10b423cac00384e71cc900c67c98000805300042b5801f882e0e12000c031000200a400f8ca500a6011a00fc01f005200c4000801702d200e465b401f80520004026801f00b22d7c646838910422f5a02cc031000200a4029ccb9191e2d8c028c42b111d007e026803106ce000401483470ada026c00f8ca5197a01fc5b1404d805200c40008047804632b201cc1bf0ace00943ba8085119500c600080a0805b00344664001800238e4000802d002e15d4703802500a636d405a8bb0805b011c7178001800200c42168039005a223c5e1402d805a00e60008031085a05a401c888f00a201344a3831a809b0004018842d0072223c00b8025068e011c0264051802e00e4012800100620d1c2ba88d100cd013602d8bc080730004018842d008e15d400b8ba5076e14a41a981730eaa1d443978ea112ce00e2018c0010aea011c00b80311776385416980aa806315d42b98017086600c4012804d0442033c3ee86b310262dc43aa885b177901365c7808b00d900c62198575174636b41db835310261f8c3aa4001808e00047258df70ada00c477988ee806315b42ba8017005205a401881bf0eea01340138f7d04c210941b188fb1c3900c600b802d004a398c5a18e5b000e0432016c5751c3900062b98017000210bc0168059006201442cb8025128e001c5904031837e159c00b80291dbe1dd47be824d00623e8a02cc02d000210bc00b804d00a200946fd8071163501462ba80b70b2d01362cf8031875e2252016c04d000210bc00b802d00621b6c012809902d62c6c06984d719e100c62b9801702d215b47798031004a014418d8e5d000e1fba018c56d1de60e12016c04d000208842178017005a009402c803109ca))) (q (q (ReplayFast.packedGroup 6 0x1bfc5a18aa91a3a2ab417785971e820614358845f06090046000801b085e19242cb809f186d003e5a38d211cc6026c65e400d8ae600840b48031197603e402e8e608017002c0028003004232b2005c0030016001400f85610006000400d8085000e1a0461f8e2f1c9e089400684cf10be3a142cd8b38801700140b48012800f001c0028003010a008c00a800d001e009c004857300220134622800b17c100460018009002a003c0068011029200cc0178bd2806700145f6402f80060054007808500160132013c00300460054007800d00222fac0a480e0804700bc007802300121e6c3598781194a10b4778806e8047003c0028e2f000a000c2b98897177a3ad403d8aba800f001c0018169005200140018001005e003c012801b161e009c58840078006000400d800302d200a40038023005e009c0038db4804f000c0b480290012003c64280030032002c6e74007800600cc011802f001e001c013403380060214011802f001e001c75a86b300121e0401a87af194a018c216887b077e02b2011c005000605a401180291b7d008e0028003001200e4388802311222f62011c005005e003c0118033029200e4388803f0dc2005c11284330126344201fc0051252345201cc005000600240198023002e061400c80071d6a1acc3b680391eea2eec625883500c500e60028ca3196a0fdc5b04033800a18040014023800a000c0b485a1000a000c00b8019000e3f647248e2f1c9e0ed4035401f805e003e015800300aa000c000801b000600cc010808f0072008c0198003001e007c70d857f1c3900e60198565000615cc75a8e1e806f15cc0014033806600dc5d280030012003c1db808f108a003a01bc0051c2100ce36d8002805700ac014c02f001200cc64d8029043a00a4001852b0a49007e2b4801e805300bc0198029000500ce0018097000602440018019001232f40028003006600dc0008123001207ec012803f007203ec1a388090a4a011c0e186e3030a094c3578118808f3f640388cb6807f000c0198037003200240008123110232f201cc039006e03ec4de83d7001207ec01280010246028c2c94039806e03ec0578381000200fc0914037812e07ec01b8025001215cc0238cab166a087401c4047808e00240578381194a025c01b803f843a10b439a85470e5a00fa023c09703f600940238d07043a20dc59940478012329201fc16d09bd00e63f58584806f00147174033800a000c0008033024638ba019c0330006055c00081fb001235246528025043a2ccc0c288371a0e02bc1c08c3501aa2ec2019c003012e00640fd8025001200cc5a38cbd043a217a019c0330006025c07d81fb004a0004004803715e20e2c003801d050d00de04380968067000c04b81fb004a00040048c8f053e05bc10e8e76805f15d40014009801200ae0b480028027172c2d04009800a0024009802b1bda004c0178003001a3072017c0131bca000c00b801900261eb42648dfa805700140048017000600642b9800106ce00ac0198bbd177e2ebc5a98123171e00bc75a807b00d100ce0028009005616840028e2f000a000c00081231b7e000c0a48897000a0322015c009002e000c0158025006e00e401988eb1b6900ce0338033161d00e65d88e39000630d400b8157082e0a6c0314037801200ac0018017003215cc01c8037007e0124627403f9086000a01bc019006e2d540068bc30b7e2f1c03882dc8073000c00c80510072087c15a8524807323445ca403781f62e4a015c02b001100d600185730996222c3a5827b00f63ae42b0402b800a000c00b801900fa00ac0098135006a3ad401b87af0d66018c3cc8577079e30d401c8e451766342c26683bf024a23c201cc3eb055238f42388d06806f0044006804d100601245a540358ae6009c008800d17e100ae00b8003003215cc0a48027001a020402640278d661e640ab4017812e000a004c003004e000c2ba80171b5e002400180190aea00ac71580a10067087c292402b8012008c0018017005615d42648033006a312c006827b175100d615a842b051500ce2ba80131bba01cc60b402b8aea004c6ea8e0b00ce0232004c009000600ac00684dc8057000c011828d002615d46ec8575008e17540388063082d008e00284ed0005005e0018023002e021400285750026235c002857509da376470387731c39005e0028023002615d400484ff0186235c6ec8e07002e004413d40238aea2e92009c021000500261c28060800b00140448002800b000c2ba80010046006c0068013001207ec01b80051bb2149441f860e800b15d400080230042066432280051ced002600185750ae6008c70f8013000600342ba80230b9200ac0048dd905fa2e92004c0030002006c2ba80211dbe0022015c00300460152009c02b0005003e1468002801710b444040099c36381c5d28c9b008e133c38b400588f20152001c003001e00144ad81d5013a00240b380db0359002600781d50bfa00144ad81bd037e00ca001c00f03aa0014007856d0abe004c4ad85fd133605e40be815b04a206b4154805b0602017c01f80090046014c0058035000600e201ac023158e044c5778b17166e03dc598400b8026157c002800f12b617f40be817902b606b4180805f007e0024011856b00b6014c15482510ada266c2b38035009601ec55d800b00ee) (ReplayFast.packedGroup 3 0x30845ce8cf504163252000c005001a002400580030002001c23986ab0d8e02143cf828b00363ad400786e300223064652820b1731004600f879b0019003e2ea85f1030e1bfc7388682801b001400580071bd9002e0018021003e0214022800b03520a141c88e9b06f600f4006800f018e0f5404181f9105e03d419581490d21003e2af800300420e5c32e803b01fe03ac35e80430421003674d81a90abe000c0008169039e06ac1ad8fcb0161002e00280030002007c00d8045001600841b3808500fa00342e581491d6a3b7c020800f099a00440b48001033a31845ed838b1009004600181691012000400d80070022)) (q (ReplayFast.packedGroup 2 0x320c6e18f750e2225c4609400980060004012801700320034015802d001e000c01080010012321403f8dca801f0074005400d800605a401480011b69002e000802b006e3732004cdcf0003001400f8003010a001c005879f001a15cc0008149020601946104001800a000c042800700161e7c2b980090002) (ReplayFast.packedGroup 1 0x181690052001400080071b45001600f800302d200a4005801d000a005c0018001001200840128b11030a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28026 : (runProg 6 (evenMask 217) (s28026,get4 s28026 0) p28026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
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
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h13 h50 h51 h52 h57 h67 h69 h77 h85 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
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
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s28026 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z4758,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6224,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),(R Z7096 u71 71),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2994,Z7766,Z2994,Z2994⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z5116,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1410,Z6594,Z1410,Z1410⟩,⟨Z2232,(R Z7240 u101 101),Z2232,Z2232⟩,Z3234⟩,⟨⟨(R u13 Z634 13),Z5306,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1599 96),Z6795,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),Z7367,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3454⟩,⟨⟨Z990,(R Z5879 u70 70),Z990,Z990⟩,⟨Z1818,(R Z6964 u70 70),Z1818,Z1818⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7610 u101 101),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3706⟩⟩,⟨⟨⟨Z151,Z4871,Z151,Z151⟩,⟨Z1317,Z6374,Z1317,Z1317⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7135 u71 71),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3046 u115 115),(R (R Z7786 u52 52) u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5147,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1452 96),Z6646,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),Z7264,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z723 u70 70),Z5531,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u32 Z1638 32),Z6846,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),(R (R Z7387 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3533⟩,⟨⟨(R Z1040 u116 116),Z6022,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1870 u116 116),(R (R Z7001 u70 70) u101 101),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 Z2821 119),Z7690,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3816⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5001,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1350,(R (R Z6428 u52 52) u116 116),Z1350,Z1350⟩,⟨Z2169,(R Z7153 u71 71),Z2169,Z2169⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7811 u101 101),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),Z5211,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u85 Z1507 85),(R Z6715 u70 70),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u13 Z2305 13),Z7310,(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3351⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5704,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),(R (R Z6869 u52 52) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),Z7536,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3615⟩,⟨⟨(R u85 Z1130 85),(R Z6092 u70 70),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1944,(R (R (R Z7022 u52 52) u70 70) u116 116),Z1944,Z1944⟩,⟨(R u113 Z2924 113),Z7713,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3862⟩⟩,⟨⟨⟨(R Z322 u5 5),Z5069,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1390,Z6552,Z1390,Z1390⟩,⟨Z2203,(R (R Z7182 u52 52) u116 116),Z2203,Z2203⟩,⟨Z3179,(R (R Z7840 u52 52) u116 116),Z3179,Z3179⟩⟩,⟨⟨Z590,Z5262,Z590,Z590⟩,⟨(R u96 Z1549 96),(R Z6746 u71 71),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R Z7345 u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3418⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5801,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6910 u70 70),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7558,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3660⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z6146 u52 52) u71 71) u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2009 119),(R Z7051 u71 71),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7740,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4768,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1284,Z6250,Z1284,Z1284⟩,⟨(R u112 Z2076 112),(R Z7102 u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2998,(R Z7771 u101 101),Z2998,Z2998⟩⟩,⟨⟨Z471,Z5127,Z471,Z471⟩,⟨(R u32 Z1420 32),(R (R (R Z6606 u52 52) u101 101) u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2237,Z7245,Z2237,Z2237⟩,(R u119 Z3251 119)⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z5362,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1603 96),(R (R Z6812 u52 52) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R Z7372 u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3465⟩,⟨⟨(R Z1015 u52 52),Z5951,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1843 u52 52),(R Z6982 u70 70),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2773,Z7615,Z2773,Z2773⟩,Z3716⟩⟩,⟨⟨⟨Z161,Z4903,Z161,Z161⟩,⟨Z1333,Z6384,Z1333,Z1333⟩,⟨Z2141,(R (R (R Z7139 u52 52) u71 71) u116 116),Z2141,Z2141⟩,⟨(R Z3051 u115 115),Z7794,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z512,Z5167,Z512,Z512⟩,⟨Z1466,(R (R Z6661 u52 52) u116 116),Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z7269 u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3319⟩,⟨⟨(R u13 Z737 13),Z5597,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1644 96),(R (R Z6850 u52 52) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z7494,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3557⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),(R Z6060 u70 70),(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7006 u70 70),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7695,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3829⟩⟩,⟨⟨⟨Z267,Z5042,Z267,Z267⟩,⟨Z1354,Z6446,Z1354,Z1354⟩,⟨Z2177,(R (R (R Z7158 u52 52) u71 71) u116 116),Z2177,Z2177⟩,⟨Z3147,(R (R Z7818 u52 52) u116 116),Z3147,Z3147⟩⟩,⟨⟨Z548,Z5226,Z548,Z548⟩,⟨(R u32 Z1521 32),(R Z6724 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,(R (R Z7314 u52 52) u116 116),Z2312,Z2312⟩,Z3378⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5720,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,(R (R Z6884 u70 70) u71 71),Z1723,Z1723⟩,⟨(R u112 Z2476 112),(R (R (R Z7540 u52 52) u101 101) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3619⟩,⟨⟨Z1148,(R Z6100 u70 70),Z1148,Z1148⟩,⟨Z1967,(R Z7028 u70 70),Z1967,Z1967⟩,⟨(R u113 Z2933 113),(R (R Z7718 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3868⟩⟩,⟨⟨⟨Z354,Z5076,Z354,Z354⟩,⟨Z1397,(R Z6569 u101 101),Z1397,Z1397⟩,⟨Z2212,Z7208,Z2212,Z2212⟩,⟨Z3184,Z7852,Z3184,Z3184⟩⟩,⟨⟨Z595,Z5266,Z595,Z595⟩,⟨(R u96 Z1559 96),Z6753,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z7352,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3432⟩,⟨⟨Z936,Z5815,Z936,Z936⟩,⟨(R u51 Z1773 51),(R Z6916 u70 70),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2556 113),Z7583,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3666⟩,⟨⟨(R u96 Z1229 96),(R Z6160 u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),(R Z7059 u71 71),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2979,(R Z7746 u101 101),Z2979,Z2979⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4779,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z6274,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7120 u71 71) u101 101),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3019 51),(R (R Z7776 u52 52) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5139,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),(R Z6620 u101 101),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2241,Z7252,Z2241,Z2241⟩,Z3260⟩,⟨⟨(R u13 Z678 13),Z5417,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1608 96),Z6832,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R (R Z7377 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3495⟩,⟨⟨Z1021,Z5964,Z1021,Z1021⟩,⟨Z1848,(R (R (R Z6986 u52 52) u70 70) u116 116),Z1848,Z1848⟩,⟨Z2777,(R (R Z7620 u52 52) u116 116),Z2777,Z2777⟩,Z3758⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4910,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1338,Z6406,Z1338,Z1338⟩,⟨Z2151,(R Z7144 u71 71),Z2151,Z2151⟩,⟨Z3101,(R Z7798 u101 101),Z3101,Z3101⟩⟩,⟨⟨Z521,Z5183,Z521,Z521⟩,⟨(R u13 Z1482 13),(R (R Z6666 u52 52) u116 116),(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u112 Z2280 112),Z7275,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3326⟩,⟨⟨Z749,Z5649,Z749,Z749⟩,⟨(R u96 Z1648 96),(R Z6856 u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),Z7520,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3564⟩,⟨⟨Z1112,(R (R Z6070 u70 70) u101 101),Z1112,Z1112⟩,⟨Z1925,(R (R (R (R Z7010 u52 52) u70 70) u101 101) u116 116),Z1925,Z1925⟩,⟨(R (R Z2861 u52 52) u55 55),Z7702,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5059,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1360,(R (R Z6510 u52 52) u116 116),Z1360,Z1360⟩,⟨Z2183,(R Z7165 u71 71),Z2183,Z2183⟩,⟨(R Z3155 u117 117),Z7824,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5242,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),(R Z6731 u71 71),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,Z7322,Z2327,Z2327⟩,Z3392⟩,⟨⟨Z894,Z5738,Z894,Z894⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z6893 u70 70) u71 71) u101 101),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z7545 u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3637⟩,⟨⟨(R u119 Z1181 119),(R Z6120 u71 71),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z7036 u70 70),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u113 Z2939 113),Z7724,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3872⟩⟩,⟨⟨⟨Z360,Z5091,Z360,Z360⟩,⟨Z1402,Z6574,Z1402,Z1402⟩,⟨Z2223,Z7217,Z2223,Z2223⟩,Z3192⟩,⟨⟨Z606,Z5280,Z606,Z606⟩,⟨(R u32 Z1574 32),(R (R Z6758 u52 52) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),(R (R Z7356 u52 52) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨(R u51 Z954 51),Z5859,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u51 Z1784 51),(R Z6925 u70 70),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7595,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3675⟩,⟨⟨(R u96 Z1238 96),Z6182,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),(R Z7066 u71 71),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2985,Z7752,Z2985,Z2985⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨Z146,Z4821,Z146,Z146⟩,⟨Z1309,Z6288,Z1309,Z1309⟩,⟨Z2112,(R (R Z7129 u71 71) u101 101),Z2112,Z2112⟩,⟨Z3032,Z7781,Z3032,Z3032⟩⟩,⟨⟨Z498,Z5143,Z498,Z498⟩,⟨(R u96 Z1445 96),(R (R Z6632 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z7258,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z716,Z5476,Z716,Z716⟩,⟨(R u32 Z1631 32),Z6841,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2428 112),Z7382,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3512⟩,⟨⟨Z1036,(R (R Z6006 u52 52) u116 116),Z1036,Z1036⟩,⟨Z1859,(R (R Z6993 u70 70) u101 101),Z1859,Z1859⟩,⟨(R Z2782 u117 117),Z7630,(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4928,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1342,Z6415,Z1342,Z1342⟩,⟨Z2164,(R (R Z7149 u71 71) u101 101),Z2164,Z2164⟩,⟨Z3108,(R (R (R Z7805 u52 52) u101 101) u116 116),Z3108,Z3108⟩⟩,⟨⟨Z531,Z5189,Z531,Z531⟩,⟨Z1499,Z6680,Z1499,Z1499⟩,⟨(R u112 Z2287 112),(R (R Z7280 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3333⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5679,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1652 96),(R (R Z6863 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z7528,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3589⟩,⟨⟨(R u85 Z1122 85),(R (R (R Z6078 u52 52) u70 70) u116 116),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1934,(R Z7017 u70 70),Z1934,Z1934⟩,⟨(R u119 Z2869 119),(R Z7709 u101 101),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3854⟩⟩,⟨⟨⟨Z310,Z5065,Z310,Z310⟩,⟨Z1380,(R Z6538 u101 101),Z1380,Z1380⟩,⟨Z2187,(R Z7172 u71 71),Z2187,Z2187⟩,⟨Z3163,Z7832,Z3163,Z3163⟩⟩,⟨⟨Z567,Z5258,Z567,Z567⟩,⟨(R u32 Z1535 32),(R (R Z6740 u71 71) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z7327,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3397⟩,⟨⟨Z920,Z5746,Z920,Z920⟩,⟨Z1752,(R (R Z6898 u70 70) u71 71),Z1752,Z1752⟩,⟨(R u112 Z2484 112),(R (R Z7552 u52 52) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3653⟩,⟨⟨(R u119 Z1192 119),(R (R Z6138 u71 71) u101 101),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1981,(R Z7046 u71 71),Z1981,Z1981⟩,⟨Z2959,(R (R Z7735 u52 52) u116 116),Z2959,Z2959⟩,Z3876⟩⟩,⟨⟨⟨Z377,Z5104,Z377,Z377⟩,⟨Z1406,Z6584,Z1406,Z1406⟩,⟨Z2228,Z7224,Z2228,Z2228⟩,Z3208⟩,⟨⟨Z617,Z5298,Z617,Z617⟩,⟨(R u32 Z1579 32),Z6770,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R Z7362 u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3446⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5866,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6931 u70 70),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2748,(R Z7605 u101 101),Z2748,Z2748⟩,Z3699⟩,⟨⟨(R u96 Z1247 96),Z6206,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),(R Z7088 u71 71),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2989,(R (R Z7757 u52 52) u116 116),Z2989,Z2989⟩,Z4752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6226,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R Z7097 u71 71),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2995,Z7768,Z2995,Z2995⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z5118,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1411,Z6598,Z1411,Z1411⟩,⟨Z2233,Z7241,Z2233,Z2233⟩,(R Z3235 u55 55)⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z5309,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1600 96),(R (R Z6800 u52 52) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),Z7368,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3455⟩,⟨⟨Z991,(R Z5883 u71 71),Z991,Z991⟩,⟨Z1822,(R (R (R Z6965 u52 52) u70 70) u116 116),Z1822,Z1822⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7611 u101 101),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3708⟩⟩,⟨⟨⟨Z158,Z4878,Z158,Z158⟩,⟨Z1324,(R (R Z6378 u52 52) u116 116),Z1324,Z1324⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7136 u71 71),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z3047 u115 115),Z7788,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5152,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1456 96),Z6650,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R Z7265 u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z724,Z5537,Z724,Z724⟩,⟨(R u32 Z1640 32),Z6847,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2433 112),Z7397,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3534⟩,⟨⟨(R Z1041 u116 116),(R (R Z6030 u70 70) u71 71),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1873,(R Z7002 u70 70),Z1873,Z1873⟩,⟨(R u119 Z2822 119),(R (R Z7691 u52 52) u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3823⟩⟩,⟨⟨⟨Z261,Z5007,Z261,Z261⟩,⟨Z1351,Z6432,Z1351,Z1351⟩,⟨Z2170,(R Z7155 u71 71),Z2170,Z2170⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7815 u101 101),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z538 u9 9),Z5213,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u85 Z1510 85),(R Z6720 u70 70),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u13 Z2308 13),Z7311,(R u13 Z2308 13),(R u13 Z2308 13)⟩,Z3352⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5706,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),(R (R Z6871 u52 52) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z7537,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3616⟩,⟨⟨Z1134,(R Z6093 u70 70),Z1134,Z1134⟩,⟨Z1948,(R (R (R Z7024 u52 52) u70 70) u116 116),Z1948,Z1948⟩,⟨(R u113 Z2927 113),Z7715,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3863⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5070,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1394,Z6558,Z1394,Z1394⟩,⟨Z2204,Z7185,Z2204,Z2204⟩,⟨Z3180,(R (R Z7841 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z591,Z5263,Z591,Z591⟩,⟨(R u96 Z1556 96),(R Z6747 u71 71),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z7346,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3420⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5807,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R Z6911 u52 52) u70 70) u116 116),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2553 113),Z7564,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3661⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z6148 u52 52) u71 71) u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2020 119),(R Z7055 u71 71),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7741 u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4769,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1287,Z6254,Z1287,Z1287⟩,⟨Z2083,(R Z7105 u71 71),Z2083,Z2083⟩,⟨Z2999,(R Z7773 u101 101),Z2999,Z2999⟩⟩,⟨⟨Z472,Z5133,Z472,Z472⟩,⟨(R u32 Z1425 32),(R (R (R Z6608 u52 52) u101 101) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2238,Z7248,Z2238,Z2238⟩,(R u119 Z3252 119)⟩,⟨⟨Z671,Z5368,Z671,Z671⟩,⟨(R u96 Z1604 96),Z6816,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R Z7374 u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3488⟩,⟨⟨Z1016,(R Z5956 u70 70),Z1016,Z1016⟩,⟨(R Z1844 u52 52),(R Z6983 u70 70),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2774,Z7616,Z2774,Z2774⟩,Z3719⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4904,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1335,Z6394,Z1335,Z1335⟩,⟨Z2144,(R Z7140 u71 71),Z2144,Z2144⟩,⟨Z3075,Z7795,Z3075,Z3075⟩⟩,⟨⟨Z517,Z5172,Z517,Z517⟩,⟨(R u13 Z1472 13),(R (R Z6662 u52 52) u116 116),(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨(R u112 Z2274 112),(R Z7270 u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3321⟩,⟨⟨(R u13 Z738 13),Z5601,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1645 96),Z6851,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R (R Z7495 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3559⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),(R Z6062 u70 70),(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7007 u70 70),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7697 u101 101),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5053,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1355,Z6498,Z1355,Z1355⟩,⟨Z2180,(R (R (R Z7160 u52 52) u71 71) u116 116),Z2180,Z2180⟩,⟨Z3150,(R (R Z7820 u52 52) u116 116),Z3150,Z3150⟩⟩,⟨⟨Z557,Z5230,Z557,Z557⟩,⟨(R u32 Z1522 32),(R (R (R Z6725 u52 52) u70 70) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u13 Z2313 13),Z7317,(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3380⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5727,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6885 u70 70) u71 71),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z7541 u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3620⟩,⟨⟨(R Z1173 u55 55),(R Z6102 u71 71),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1971 u101 101),(R Z7029 u70 70),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u113 Z2934 113),(R (R Z7720 u52 52) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3869⟩⟩,⟨⟨⟨Z356,Z5077,Z356,Z356⟩,⟨Z1398,(R Z6570 u101 101),Z1398,Z1398⟩,⟨Z2214,(R (R Z7209 u52 52) u116 116),Z2214,Z2214⟩,Z3189⟩,⟨⟨Z599,Z5267,Z599,Z599⟩,⟨(R u96 Z1560 96),Z6754,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z7353,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433⟩,⟨⟨Z944,Z5816,Z944,Z944⟩,⟨Z1774,(R Z6918 u70 70),Z1774,Z1774⟩,⟨(R u113 Z2557 113),(R Z7589 u101 101),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3668⟩,⟨⟨(R u96 Z1232 96),(R Z6162 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),(R (R Z7060 u71 71) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2982,(R Z7747 u101 101),Z2982,Z2982⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1305 u73 73) u81 81),Z6282,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7121 u71 71),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3026,Z7777,Z3026,Z3026⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5140,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),(R Z6622 u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z7254,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3264⟩,⟨⟨(R u13 Z679 13),Z5422,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u32 Z1627 32),(R (R Z6833 u52 52) u116 116),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2408 48),Z7378,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3496⟩,⟨⟨Z1023,Z5978,Z1023,Z1023⟩,⟨Z1851,(R Z6990 u70 70),Z1851,Z1851⟩,⟨Z2778,(R (R Z7621 u52 52) u116 116),Z2778,Z2778⟩,Z3759⟩⟩,⟨⟨⟨Z185,Z4916,Z185,Z185⟩,⟨Z1339,Z6410,Z1339,Z1339⟩,⟨Z2156,(R (R Z7145 u71 71) u101 101),Z2156,Z2156⟩,⟨(R Z3103 u116 116),(R Z7800 u101 101),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z522,Z5184,Z522,Z522⟩,⟨(R u13 Z1485 13),(R (R Z6668 u52 52) u116 116),(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u112 Z2281 112),Z7276,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3327⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5658,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1649 96),(R (R (R Z6857 u52 52) u101 101) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),Z7522,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3566⟩,⟨⟨Z1114,(R (R Z6072 u70 70) u101 101),Z1114,Z1114⟩,⟨Z1929,(R (R Z7013 u70 70) u101 101),Z1929,Z1929⟩,⟨(R Z2864 u55 55),(R Z7705 u101 101),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3847⟩⟩,⟨⟨⟨Z307,Z5060,Z307,Z307⟩,⟨Z1374,Z6516,Z1374,Z1374⟩,⟨Z2184,(R Z7166 u71 71),Z2184,Z2184⟩,⟨(R Z3156 u117 117),Z7825,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z563 u67 67),Z5247,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1532 32),(R Z6737 u71 71),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,(R Z7324 u101 101),Z2333,Z2333⟩,Z3393⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5743,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6894 u70 70) u71 71),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z7546 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3639⟩,⟨⟨(R u85 Z1185 85),(R Z6126 u71 71),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z7037 u71 71),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2942,Z7725,Z2942,Z2942⟩,Z3873⟩⟩,⟨⟨⟨Z365,Z5093,Z365,Z365⟩,⟨Z1403,Z6575,Z1403,Z1403⟩,⟨Z2224,(R Z7219 u101 101),Z2224,Z2224⟩,Z3193⟩,⟨⟨Z613,Z5287,Z613,Z613⟩,⟨(R u32 Z1575 32),Z6761,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),Z7359,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439⟩,⟨⟨(R u51 Z956 51),Z5862,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u51 Z1785 51),(R (R (R Z6926 u52 52) u70 70) u116 116),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7596,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3677⟩,⟨⟨(R u96 Z1242 96),(R Z6201 u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R Z7067 u71 71),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2986,Z7753,Z2986,Z2986⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨Z147,Z4848,Z147,Z147⟩,⟨Z1312,Z6290,Z1312,Z1312⟩,⟨(R Z2130 u97 97),(R Z7130 u71 71),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3035,(R (R Z7782 u52 52) u116 116),Z3035,Z3035⟩⟩,⟨⟨Z501,Z5144,Z501,Z501⟩,⟨(R u96 Z1446 96),Z6636,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R (R Z7259 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z718 u70 70) u77 77),Z5480,(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨(R u32 Z1632 32),(R (R Z6842 u52 52) u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),(R (R Z7383 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3515⟩,⟨⟨(R Z1037 u116 116),(R (R Z6008 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1865 u116 116),(R (R (R Z6995 u52 52) u70 70) u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2783 u117 117),Z7632,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4932,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1343,(R Z6418 u101 101),Z1343,Z1343⟩,⟨Z2166,(R (R Z7150 u71 71) u101 101),Z2166,Z2166⟩,⟨Z3109,(R (R (R Z7806 u52 52) u101 101) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z532,Z5196,Z532,Z532⟩,⟨(R u85 Z1501 85),Z6684,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2295,(R (R Z7281 u52 52) u116 116),Z2295,Z2295⟩,Z3335⟩,⟨⟨(R Z775 u71 71),Z5692,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1653 96),Z6864,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2468 48),(R Z7531 u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3593⟩,⟨⟨(R u85 Z1125 85),(R (R (R Z6080 u52 52) u70 70) u116 116),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1937,(R Z7019 u70 70),Z1937,Z1937⟩,⟨(R u119 Z2870 119),(R Z7710 u101 101),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3859⟩⟩,⟨⟨⟨Z318,Z5066,Z318,Z318⟩,⟨Z1381,(R (R Z6546 u52 52) u116 116),Z1381,Z1381⟩,⟨Z2188,Z7178,Z2188,Z2188⟩,⟨Z3164,(R (R Z7834 u52 52) u116 116),Z3164,Z3164⟩⟩,⟨⟨Z579,Z5259,Z579,Z579⟩,⟨(R u96 Z1546 96),(R Z6741 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z7329,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3399⟩,⟨⟨Z922,Z5749,Z922,Z922⟩,⟨Z1755,(R (R Z6899 u70 70) u71 71),Z1755,Z1755⟩,⟨(R u112 Z2485 112),(R (R Z7554 u52 52) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3654⟩,⟨⟨(R u32 Z1209 32),(R Z6141 u71 71),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,(R (R (R Z7047 u52 52) u71 71) u116 116),Z1990,Z1990⟩,⟨Z2962,Z7736,Z2962,Z2962⟩,Z3877⟩⟩,⟨⟨⟨Z378,Z5106,Z378,Z378⟩,⟨Z1407,Z6589,Z1407,Z1407⟩,⟨Z2229,Z7226,Z2229,Z2229⟩,Z3210⟩,⟨⟨(R u13 Z621 13),Z5303,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1580 32),(R Z6771 u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z7363,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3447⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5870,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z6953 u52 52) u70 70) u116 116),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2749,(R (R (R Z7606 u52 52) u101 101) u116 116),Z2749,Z2749⟩,Z3701⟩,⟨⟨Z1254,(R (R Z6210 u52 52) u116 116),Z1254,Z1254⟩,⟨(R u112 Z2058 112),(R (R (R Z7089 u52 52) u71 71) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2990,(R (R Z7758 u52 52) u116 116),Z2990,Z2990⟩,Z4754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z4763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6230,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R Z7100 u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2996,(R Z7769 u101 101),Z2996,Z2996⟩⟩,⟨⟨(R Z405 u70 70),Z5120,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1412,(R Z6602 u101 101),Z1412,Z1412⟩,⟨Z2235,(R (R Z7242 u52 52) u116 116),Z2235,Z2235⟩,(R Z3236 u55 55)⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5340,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1601 96),Z6803,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),Z7369,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456⟩,⟨⟨Z992,Z5887,Z992,Z992⟩,⟨(R Z1839 u52 52),(R Z6966 u70 70),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7612 u52 52) u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3710⟩⟩,⟨⟨⟨Z159,Z4900,Z159,Z159⟩,⟨Z1327,(R (R Z6380 u52 52) u116 116),Z1327,Z1327⟩,⟨Z2136,(R (R Z7137 u71 71) u101 101),Z2136,Z2136⟩,⟨(R Z3049 u115 115),Z7789,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5160,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1457 96),(R (R Z6654 u52 52) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z7266 u52 52) u101 101) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3317⟩,⟨⟨(R u13 Z735 13),Z5561,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u32 Z1642 32),(R Z6848 u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z7491,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3540⟩,⟨⟨(R u85 Z1070 85),(R Z6040 u70 70),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R Z7003 u52 52) u70 70) u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u119 Z2823 119),Z7692,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3827⟩⟩,⟨⟨⟨Z262,Z5024,Z262,Z262⟩,⟨Z1352,Z6442,Z1352,Z1352⟩,⟨Z2171,(R Z7156 u71 71),Z2171,Z2171⟩,⟨Z3132,(R Z7816 u101 101),Z3132,Z3132⟩⟩,⟨⟨Z544,Z5217,Z544,Z544⟩,⟨(R Z1515 u77 77),(R Z6722 u70 70),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u13 Z2310 13),(R Z7312 u101 101),(R u13 Z2310 13),(R u13 Z2310 13)⟩,Z3372⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5707,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),(R (R Z6872 u52 52) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z7538,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3617⟩,⟨⟨Z1139,(R Z6094 u70 70),Z1139,Z1139⟩,⟨Z1950,(R (R (R Z7025 u52 52) u70 70) u116 116),Z1950,Z1950⟩,⟨(R u113 Z2928 113),Z7716,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3864⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5071,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1395,Z6560,Z1395,Z1395⟩,⟨Z2205,Z7205,Z2205,Z2205⟩,⟨Z3181,(R (R Z7842 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z593,Z5264,Z593,Z593⟩,⟨(R u96 Z1557 96),Z6748,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R (R Z7347 u52 52) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3424⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5809,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6912 u70 70),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2554 113),Z7578,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3663⟩,⟨⟨(R u32 Z1219 32),(R Z6150 u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z7057 u71 71),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7742 u52 52) u101 101) u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1301 u73 73) u81 81),(R (R Z6270 u52 52) u116 116),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2084,(R Z7106 u71 71),Z2084,Z2084⟩,⟨(R u51 Z3004 51),(R Z7774 u101 101),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z475,Z5137,Z475,Z475⟩,⟨(R u32 Z1426 32),(R Z6610 u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2239,(R Z7249 u101 101),Z2239,Z2239⟩,(R u119 Z3254 119)⟩,⟨⟨(R u13 Z676 13),Z5408,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1605 96),Z6829,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R Z7375 u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3491⟩,⟨⟨Z1017,(R Z5958 u71 71),Z1017,Z1017⟩,⟨Z1845,(R (R Z6984 u70 70) u101 101),Z1845,Z1845⟩,⟨Z2775,Z7617,Z2775,Z2775⟩,Z3724⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4905,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1336,Z6398,Z1336,Z1336⟩,⟨Z2145,(R Z7142 u71 71),Z2145,Z2145⟩,⟨(R Z3077 u52 52),Z7796,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z518,Z5173,Z518,Z518⟩,⟨(R u13 Z1476 13),(R (R Z6663 u52 52) u116 116),(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u112 Z2275 112),(R (R Z7272 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3323⟩,⟨⟨(R u13 Z739 13),Z5603,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1646 96),Z6853,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),Z7513,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3560⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z6064 u70 70),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7008 u70 70),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7698,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5056,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1356,(R Z6502 u101 101),Z1356,Z1356⟩,⟨Z2181,(R (R (R Z7161 u52 52) u71 71) u116 116),Z2181,Z2181⟩,⟨(R Z3152 u117 117),(R (R Z7821 u52 52) u116 116),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5236,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),(R Z6728 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u13 Z2314 13),Z7319,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3384⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5732,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6890 u70 70) u71 71),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2478 112),(R Z7543 u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3632⟩,⟨⟨(R u85 Z1175 85),(R Z6114 u71 71),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z7034 u70 70),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u113 Z2936 113),(R (R Z7721 u52 52) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3870⟩⟩,⟨⟨⟨Z357,Z5083,Z357,Z357⟩,⟨Z1400,(R Z6571 u101 101),Z1400,Z1400⟩,⟨Z2217,Z7210,Z2217,Z2217⟩,Z3190⟩,⟨⟨Z600,Z5272,Z600,Z600⟩,⟨(R u96 Z1561 96),Z6755,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R Z7354 u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3434⟩,⟨⟨(R u51 Z945 51),Z5834,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u51 Z1782 51),(R Z6923 u70 70),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2558 113),Z7590,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3670⟩,⟨⟨(R u96 Z1235 96),(R Z6166 u71 71),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),(R Z7061 u71 71),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2983,(R (R Z7748 u52 52) u116 116),Z2983,Z2983⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4805,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1306 u73 73) u81 81),Z6284,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7122 u52 52) u71 71) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3029,Z7779,Z3029,Z3029⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5141,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),(R Z6626 u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),Z7255,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u13 Z680 13),Z5453,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u32 Z1628 32),Z6836,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),Z7380,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3505⟩,⟨⟨Z1027,(R Z5998 u101 101),Z1027,Z1027⟩,⟨Z1853,(R Z6991 u70 70),Z1853,Z1853⟩,⟨Z2780,(R (R Z7622 u52 52) u116 116),Z2780,Z2780⟩,Z3760⟩⟩,⟨⟨⟨Z186,Z4921,Z186,Z186⟩,⟨Z1340,Z6413,Z1340,Z1340⟩,⟨Z2159,(R (R (R (R Z7146 u52 52) u71 71) u101 101) u116 116),Z2159,Z2159⟩,⟨(R Z3104 u116 116),(R Z7801 u101 101),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z529,Z5185,Z529,Z529⟩,⟨(R Z1488 u21 21),(R (R Z6670 u52 52) u116 116),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2285 112),Z7277,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3328⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5662,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1650 96),(R Z6861 u101 101),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),Z7524,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3572⟩,⟨⟨(R Z1119 u21 21),(R Z6074 u70 70),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1930,(R (R Z7015 u70 70) u101 101),Z1930,Z1930⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R (R Z7706 u52 52) u101 101) u116 116),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3848⟩⟩,⟨⟨⟨Z308,Z5062,Z308,Z308⟩,⟨Z1375,Z6526,Z1375,Z1375⟩,⟨Z2185,(R Z7170 u71 71),Z2185,Z2185⟩,⟨(R Z3157 u117 117),Z7826,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5253,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),(R Z6738 u71 71),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z7325,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3394⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5744,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,(R (R (R (R Z6895 u52 52) u70 70) u71 71) u116 116),Z1749,Z1749⟩,⟨(R u112 Z2482 112),Z7550,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3641⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R Z6130 u71 71),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z1976 u70 70),(R Z7044 u71 71),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2946,(R Z7733 u101 101),Z2946,Z2946⟩,Z3874⟩⟩,⟨⟨⟨Z372,Z5097,Z372,Z372⟩,⟨Z1404,(R (R Z6578 u52 52) u116 116),Z1404,Z1404⟩,⟨Z2225,(R (R Z7221 u52 52) u116 116),Z2225,Z2225⟩,Z3206⟩,⟨⟨Z614,Z5292,Z614,Z614⟩,⟨(R u32 Z1576 32),Z6765,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z7360,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3443⟩,⟨⟨(R Z957 u17 17),Z5864,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1787 u33 33),(R Z6929 u70 70),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7599 u52 52) u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3680⟩,⟨⟨(R u96 Z1244 96),(R Z6202 u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),(R Z7085 u71 71),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2987,(R (R Z7754 u52 52) u116 116),Z2987,Z2987⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨Z148,Z4854,Z148,Z148⟩,⟨Z1315,Z6366,Z1315,Z1315⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7131 u52 52) u71 71) u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3041,(R (R Z7784 u52 52) u116 116),Z3041,Z3041⟩⟩,⟨⟨Z504,Z5145,Z504,Z504⟩,⟨(R u96 Z1450 96),Z6643,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z7260,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z5505,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨(R u32 Z1633 32),Z6843,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),(R (R Z7385 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3528⟩,⟨⟨(R Z1038 u116 116),Z6010,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1866,(R Z6999 u70 70),Z1866,Z1866⟩,⟨(R Z2784 u117 117),Z7688,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4940,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1347,Z6422,Z1347,Z1347⟩,⟨Z2167,(R (R Z7151 u71 71) u101 101),Z2167,Z2167⟩,⟨Z3115,(R (R (R Z7807 u52 52) u101 101) u116 116),Z3115,Z3115⟩⟩,⟨⟨(R Z533 u9 9),Z5202,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u85 Z1503 85),Z6688,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u13 Z2302 13),(R (R Z7282 u52 52) u116 116),(R u13 Z2302 13),(R u13 Z2302 13)⟩,Z3337⟩,⟨⟨Z777,Z5697,Z777,Z777⟩,⟨(R u96 Z1654 96),Z6866,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2469 48),Z7532,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3613⟩,⟨⟨(R u85 Z1126 85),(R Z6084 u70 70),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1942,(R Z7020 u70 70),Z1942,Z1942⟩,⟨(R Z2892 u116 116),(R Z7711 u101 101),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨Z320,Z5067,Z320,Z320⟩,⟨Z1385,(R (R Z6548 u52 52) u116 116),Z1385,Z1385⟩,⟨Z2189,(R Z7180 u101 101),Z2189,Z2189⟩,⟨Z3165,(R (R Z7835 u52 52) u116 116),Z3165,Z3165⟩⟩,⟨⟨Z580,Z5260,Z580,Z580⟩,⟨(R u96 Z1547 96),(R (R (R Z6742 u52 52) u71 71) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z7331,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3412⟩,⟨⟨Z924,Z5785,Z924,Z924⟩,⟨(R Z1759 u97 97),(R Z6908 u70 70),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2487 112),(R (R Z7555 u52 52) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3656⟩,⟨⟨(R u32 Z1212 32),(R Z6142 u71 71),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1992,(R Z7048 u71 71),Z1992,Z1992⟩,⟨Z2965,Z7738,Z2965,Z2965⟩,Z3878⟩⟩,⟨⟨⟨Z379,Z5107,Z379,Z379⟩,⟨Z1408,Z6590,Z1408,Z1408⟩,⟨Z2230,Z7238,Z2230,Z2230⟩,Z3211⟩,⟨⟨(R u13 Z622 13),Z5304,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1581 32),Z6772,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R (R Z7364 u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3449⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5871,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6954 u70 70),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2750,(R Z7607 u101 101),Z2750,Z2750⟩,Z3703⟩,⟨⟨Z1255,(R (R Z6212 u52 52) u116 116),Z1255,Z1255⟩,⟨(R u112 Z2061 112),(R Z7092 u71 71),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2991,Z7760,Z2991,Z2991⟩,Z4755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1281,Z6244,Z1281,Z1281⟩,⟨(R u112 Z2074 112),(R (R (R Z7101 u52 52) u71 71) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2997,(R (R (R Z7770 u52 52) u101 101) u116 116),Z2997,Z2997⟩⟩,⟨⟨Z459,Z5122,Z459,Z459⟩,⟨(R u32 Z1419 32),(R Z6604 u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z7243,Z2236,Z2236⟩,(R u119 Z3248 119)⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z5357,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1602 96),(R Z6810 u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,(R (R (R Z7371 u52 52) u101 101) u116 116),Z2401,Z2401⟩,Z3462⟩,⟨⟨(R Z1014 u52 52),(R Z5923 u101 101),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1841 u52 52),(R Z6968 u70 70),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2771,Z7613,Z2771,Z2771⟩,Z3715⟩⟩,⟨⟨⟨Z160,Z4901,Z160,Z160⟩,⟨Z1330,Z6382,Z1330,Z1330⟩,⟨Z2138,(R Z7138 u71 71),Z2138,Z2138⟩,⟨(R Z3050 u115 115),Z7790,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z511 u66 66),Z5164,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1458 96),(R (R Z6656 u52 52) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R Z7267 u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3318⟩,⟨⟨(R u13 Z736 13),Z5583,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1643 96),Z6849,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R Z7493 u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3553⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),(R Z6050 u70 70),(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7004 u70 70),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 Z2833 119),Z7694,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3828⟩⟩,⟨⟨⟨Z263,Z5028,Z263,Z263⟩,⟨Z1353,Z6444,Z1353,Z1353⟩,⟨Z2172,(R Z7157 u71 71),Z2172,Z2172⟩,⟨Z3144,(R Z7817 u101 101),Z3144,Z3144⟩⟩,⟨⟨Z545,Z5224,Z545,Z545⟩,⟨(R u32 Z1520 32),(R (R Z6723 u70 70) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u13 Z2311 13),Z7313,(R u13 Z2311 13),(R u13 Z2311 13)⟩,Z3375⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5712,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,(R (R Z6873 u52 52) u116 116),Z1712,Z1712⟩,⟨(R u112 Z2475 112),(R Z7539 u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3618⟩,⟨⟨(R Z1147 u70 70),(R Z6098 u70 70),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1962,(R (R (R Z7026 u52 52) u70 70) u116 116),Z1962,Z1962⟩,⟨(R u113 Z2930 113),Z7717,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3866⟩⟩,⟨⟨⟨Z353,Z5072,Z353,Z353⟩,⟨Z1396,Z6566,Z1396,Z1396⟩,⟨Z2209,Z7206,Z2209,Z2209⟩,⟨Z3182,Z7848,Z3182,Z3182⟩⟩,⟨⟨Z594,Z5265,Z594,Z594⟩,⟨(R u96 Z1558 96),Z6750,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),Z7348,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3427⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5813,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1765,(R Z6914 u70 70),Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R (R Z7582 u52 52) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3665⟩,⟨⟨(R u32 Z1221 32),(R Z6158 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),(R Z7058 u71 71),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2978,(R Z7745 u101 101),Z2978,Z2978⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4775,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1302 u81 81),(R (R Z6272 u52 52) u116 116),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7118 u71 71),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3009,(R Z7775 u101 101),Z3009,Z3009⟩⟩,⟨⟨Z478,Z5138,Z478,Z478⟩,⟨(R u32 Z1430 32),(R Z6618 u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2240,(R (R Z7251 u52 52) u116 116),Z2240,Z2240⟩,(R u119 Z3255 119)⟩,⟨⟨(R u13 Z677 13),Z5414,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1606 96),(R Z6831 u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R Z7376 u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3493⟩,⟨⟨Z1018,Z5962,Z1018,Z1018⟩,⟨Z1846,(R Z6985 u70 70),Z1846,Z1846⟩,⟨Z2776,(R (R Z7618 u52 52) u116 116),Z2776,Z2776⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4908,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1337,Z6400,Z1337,Z1337⟩,⟨Z2146,(R Z7143 u71 71),Z2146,Z2146⟩,⟨(R Z3078 u52 52),(R (R (R Z7797 u52 52) u101 101) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z519,Z5178,Z519,Z519⟩,⟨(R u13 Z1478 13),(R (R Z6664 u52 52) u116 116),(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨(R u112 Z2279 112),Z7273,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3325⟩,⟨⟨(R u13 Z740 13),Z5624,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1647 96),Z6855,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R (R Z7516 u52 52) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3561⟩,⟨⟨Z1095,(R Z6066 u70 70),Z1095,Z1095⟩,⟨Z1924,(R (R Z7009 u70 70) u101 101),Z1924,Z1924⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7699 u52 52) u116 116),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5058,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1359,Z6506,Z1359,Z1359⟩,⟨Z2182,(R (R (R Z7162 u52 52) u71 71) u116 116),Z2182,Z2182⟩,⟨(R Z3153 u117 117),(R (R Z7822 u52 52) u116 116),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5240,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1530 32),(R Z6730 u70 70),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u13 Z2315 13),Z7321,(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3385⟩,⟨⟨Z883,Z5733,Z883,Z883⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6892 u70 70) u71 71),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z7544 u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3635⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R Z6118 u71 71),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z7035 u70 70),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u113 Z2937 113),(R (R Z7722 u52 52) u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3871⟩⟩,⟨⟨⟨Z359,Z5086,Z359,Z359⟩,⟨Z1401,Z6573,Z1401,Z1401⟩,⟨Z2219,Z7212,Z2219,Z2219⟩,Z3191⟩,⟨⟨Z605,Z5277,Z605,Z605⟩,⟨(R u32 Z1573 32),(R Z6756 u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),Z7355,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3436⟩,⟨⟨(R u51 Z946 51),Z5849,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1783,(R (R Z6924 u70 70) u101 101),Z1783,Z1783⟩,⟨(R Z2574 u116 116),(R (R Z7591 u52 52) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3672⟩,⟨⟨(R u96 Z1236 96),Z6178,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),(R (R (R Z7062 u52 52) u71 71) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2984,Z7749,Z2984,Z2984⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨Z141,Z4817,Z141,Z141⟩,⟨Z1307,Z6287,Z1307,Z1307⟩,⟨Z2110,(R Z7128 u71 71),Z2110,Z2110⟩,⟨Z3031,Z7780,Z3031,Z3031⟩⟩,⟨⟨Z497,Z5142,Z497,Z497⟩,⟨(R u96 Z1444 96),(R (R Z6630 u52 52) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R Z7257 u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z697,Z5459,Z697,Z697⟩,⟨(R u32 Z1629 32),(R Z6840 u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),Z7381,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3510⟩,⟨⟨Z1029,Z6002,Z1029,Z1029⟩,⟨Z1857,(R Z6992 u70 70),Z1857,Z1857⟩,⟨(R Z2781 u117 117),Z7625,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3761⟩⟩,⟨⟨⟨Z187,Z4926,Z187,Z187⟩,⟨Z1341,Z6414,Z1341,Z1341⟩,⟨Z2162,(R (R Z7147 u71 71) u101 101),Z2162,Z2162⟩,⟨Z3105,(R (R (R Z7803 u52 52) u101 101) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z530,Z5186,Z530,Z530⟩,⟨(R u85 Z1497 85),(R (R Z6672 u52 52) u116 116),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2286 112),(R (R Z7278 u52 52) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3331⟩,⟨⟨(R Z773 u77 77),Z5671,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1651 96),(R Z6862 u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R (R Z7525 u52 52) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3578⟩,⟨⟨Z1121,(R Z6076 u70 70),Z1121,Z1121⟩,⟨Z1931,(R (R (R Z7016 u52 52) u70 70) u116 116),Z1931,Z1931⟩,⟨(R Z2866 u52 52),(R Z7707 u101 101),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3849⟩⟩,⟨⟨⟨Z309,Z5064,Z309,Z309⟩,⟨Z1376,Z6528,Z1376,Z1376⟩,⟨Z2186,(R Z7171 u71 71),Z2186,Z2186⟩,⟨Z3158,Z7831,Z3158,Z3158⟩⟩,⟨⟨Z565,Z5257,Z565,Z565⟩,⟨(R u32 Z1534 32),(R Z6739 u71 71),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),(R (R Z7326 u52 52) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3395⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5745,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1750,(R (R Z6896 u70 70) u71 71),Z1750,Z1750⟩,⟨(R u112 Z2483 112),Z7551,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3651⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R Z6134 u71 71),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1977,(R (R Z7045 u71 71) u101 101),Z1977,Z1977⟩,⟨Z2958,Z7734,Z2958,Z2958⟩,Z3875⟩⟩,⟨⟨⟨Z374,Z5100,Z374,Z374⟩,⟨Z1405,(R (R Z6580 u52 52) u116 116),Z1405,Z1405⟩,⟨Z2226,Z7222,Z2226,Z2226⟩,Z3207⟩,⟨⟨Z616,Z5293,Z616,Z616⟩,⟨(R u32 Z1578 32),Z6768,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),Z7361,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3445⟩,⟨⟨Z967,Z5865,Z967,Z967⟩,⟨Z1796,(R Z6930 u70 70),Z1796,Z1796⟩,⟨Z2734,Z7602,Z2734,Z2734⟩,Z3697⟩,⟨⟨(R u96 Z1245 96),Z6205,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),(R (R Z7087 u71 71) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2988,(R (R Z7756 u52 52) u116 116),Z2988,Z2988⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨Z150,Z4868,Z150,Z150⟩,⟨Z1316,(R Z6370 u101 101),Z1316,Z1316⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7134 u71 71),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3044,(R (R Z7785 u52 52) u116 116),Z3044,Z3044⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5146,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),Z6644,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),Z7262,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5508,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1636 32),Z6845,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),(R (R Z7386 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3531⟩,⟨⟨(R Z1039 u116 116),Z6018,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1869 u116 116),(R Z7000 u70 70),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2785 u117 117),(R Z7689 u101 101),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4946,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1349,(R (R Z6426 u52 52) u116 116),Z1349,Z1349⟩,⟨Z2168,(R (R (R Z7152 u52 52) u71 71) u116 116),Z2168,Z2168⟩,⟨Z3121,(R Z7809 u101 101),Z3121,Z3121⟩⟩,⟨⟨(R Z534 u9 9),Z5203,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1505,(R (R Z6713 u70 70) u71 71),Z1505,Z1505⟩,⟨(R u13 Z2304 13),Z7284,(R u13 Z2304 13),(R u13 Z2304 13)⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5701,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z6868,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),(R (R Z7533 u52 52) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3614⟩,⟨⟨(R u85 Z1128 85),(R Z6090 u70 70),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1943,(R Z7021 u70 70),Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R (R Z7712 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z321 u5 5),Z5068,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1388,Z6550,Z1388,Z1388⟩,⟨Z2202,Z7181,Z2202,Z2202⟩,⟨Z3167,(R (R Z7836 u52 52) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z588,Z5261,Z588,Z588⟩,⟨(R u96 Z1548 96),(R Z6745 u71 71),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z7343,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3417⟩,⟨⟨Z927,Z5788,Z927,Z927⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6909 u70 70) u101 101),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2508 113),(R (R Z7556 u52 52) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3658⟩,⟨⟨(R u32 Z1215 32),(R Z6143 u71 71),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2002 u55 55),(R Z7050 u71 71),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7739,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z5110,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1409,Z6591,Z1409,Z1409⟩,⟨Z2231,Z7239,Z2231,Z2231⟩,(R Z3233 u55 55)⟩,⟨⟨(R u13 Z628 13),Z5305,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1582 32),Z6778,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z7365,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3452⟩,⟨⟨Z989,Z5872,Z989,Z989⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6963 u70 70) u101 101),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2754,(R Z7609 u101 101),Z2754,Z2754⟩,Z3704⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6214,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2064 112),(R Z7094 u71 71),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2993,Z7762,Z2993,Z2993⟩,Z4757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28026 ok28026)
