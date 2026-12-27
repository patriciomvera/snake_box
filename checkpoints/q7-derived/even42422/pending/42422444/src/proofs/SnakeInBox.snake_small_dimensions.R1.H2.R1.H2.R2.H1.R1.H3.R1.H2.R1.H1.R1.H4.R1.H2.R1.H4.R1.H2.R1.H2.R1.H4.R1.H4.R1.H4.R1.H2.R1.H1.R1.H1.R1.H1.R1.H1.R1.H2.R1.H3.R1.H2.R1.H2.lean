import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s32917 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 11068532865974057410572) (lf 9298239962830412316700) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7181295691) (lf 1157555957258895398) (lf 7181295691) (lf 7181295691)) (node (lf 135255904026790) (lf 107764085456946) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 87420906365063) (lf 3162467) (lf 87420906365063) (lf 87420906365063)) (node (lf 102266662445202) (lf 9298239969427482083368) (lf 102266662445202) (lf 102266662445202)) (node (lf 7583965257) (lf 82472499068936) (lf 7583965257) (lf 7583965257)) (lf 2007157)) (node (node (lf 118208171548823) (lf 7822122127965194256400) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 9371900851529957670964) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 135249460641806) (lf 135804653068439) (lf 135804653068439)) (lf 68727732084845)) (node (node (lf 8191210140627843072142) (lf 9297915701458217795608) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1056831) (lf 141302814539784) (lf 1056831) (lf 1056831)) (node (lf 14832853205) (lf 130851950936086) (lf 14832853205) (lf 14832853205)) (lf 3244301))) (node (node (node (lf 1188989886728896521) (lf 3547567) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 26941189316623) (lf 9371720695450234617886) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 1900577) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 137452107808836) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898509) (lf 3506545) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 9297969755648862617644) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823237144659) (lf 135249057988616) (lf 185823237144659) (lf 185823237144659)) (lf 2023543)) (node (node (lf 48932092846101) (lf 6862963493724590800912) (lf 48932092846101) (lf 48932092846101)) (node (lf 16845873339) (lf 9372026953419035902006) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 801730896981164052) (lf 5973286937) (lf 5973286937)) (lf 9445872513900345131228)) (node (node (lf 98967590600869) (lf 8855337958876459368472) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515697) (lf 1157554856002420748) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 7231871364596804927524) (lf 8523604055) (lf 8523604055)) (lf 3326231))) (node (node (node (lf 122893) (lf 3457353) (lf 122893) (lf 122893)) (node (lf 1450033) (lf 9372062969021915398174) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 16778535034) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 138554371571884) (lf 16376463476) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7674638256168252850316) (lf 3539321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 9372080991117006307372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 111060070252556) (lf 46734814781461) (lf 46734814781461)) (lf 2039929)) (node (node (lf 14698127507) (lf 7896107262643771342864) (lf 14698127507) (lf 14698127507)) (node (lf 16980091067) (lf 9371927886321861476428) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195851) (lf 15972810772) (lf 67626341195851) (lf 67626341195851)) (lf 140204578693311)) (node (node (lf 819750800968704134) (lf 9371657643955939688476) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13691846853) (lf 141303619682324) (lf 13691846853) (lf 13691846853)) (node (lf 778329) (lf 9076599815166644076580) (lf 778329) (lf 778329)) (lf 3473695))) (node (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 7896107275837910876200) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 141303754850422) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773255855) (lf 8781560004074392862770) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1243039680132481045) (lf 3506559) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9076653869361651925158) (lf 9298086850338686091310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 9224047654872394416142) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 69827243630683)) (node (node (lf 990895282853224588) (lf 7379400274593406222360) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341871) (lf 9372081028500401651824) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 137454523727892) (lf 138003407855819) (lf 138003407855819)) (lf 3219847)) (node (node (lf 97318121808009) (lf 8855256896282189807644) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 11006910500) (lf 128106595131529) (lf 128106595131529)) (node (lf 1810641) (lf 1044932981225308198) (lf 1810641) (lf 1810641)) (lf 3424553)))) (node (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 6715371534432717832222) (lf 130304007577741) (lf 130304007577741)) (node (lf 119860593524939) (lf 11945787425) (lf 119860593524939) (lf 119860593524939)) (node (lf 16712016073) (lf 129754318340146) (lf 16712016073) (lf 16712016073))) (node (node (lf 113810124972175) (lf 3309923) (lf 113810124972175) (lf 113810124972175)) (node (lf 29140480991253) (lf 7600842279266732589100) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 91268592222216) (lf 14027448521) (lf 14027448521)) (lf 68727329169461)) (node (node (lf 100615985488007) (lf 6198817656675055681552) (lf 100615985488007) (lf 100615985488007)) (node (lf 16711622837) (lf 9371864823832450269238) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270019068054) (lf 9224317870850037137422) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 114852675792889672658419804)) (node (node (lf 270361) (lf 7600842268271616311320) (lf 270361) (lf 270361)) (node (lf 401441) (lf 1157560353292206088) (lf 401441) (lf 401441)) (node (lf 14832804045) (lf 7231925400095752077334) (lf 14832804045) (lf 14832804045)) (lf 3457297))) (node (node (node (lf 92918464454791) (lf 3260741) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567662002190) (lf 7822230222052832739358) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130305886871749) (lf 15839010924) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930564993069) (lf 130855440597066) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9002857885867424759972) (lf 7379535393577343860780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211795902611) (lf 9076437672385918910476) (lf 118211795902611) (lf 118211795902611)) (lf 69826975031351)) (node (node (lf 119307280507017) (lf 8855211853688846254096) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845856947) (lf 9371864826031473524794) (lf 16845856947) (lf 16845856947)) (node (lf 16711885015) (lf 882796790993436692) (lf 16711885015) (lf 16711885015)) (lf 9445872510601273245884)) (node (node (lf 1368103) (lf 8855392002071987912728) (lf 1368103) (lf 1368103)) (node (lf 2105521) (lf 9529729038) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 9076545771971115532324) (lf 8523603999) (lf 8523603999)) (lf 3473689))) (node (node (node (lf 1946296333) (lf 3260747) (lf 1946296333) (lf 1946296333)) (node (lf 7583703087) (lf 7379481348182792060968) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 1157559256599134258) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 134156257230956) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013723795) (lf 3244411) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 7896026214343152943150) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400518164) (lf 130851279847436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 13872528070710125068344)) (node (node (lf 102265185861778) (lf 7822347307946563190800) (lf 102265185861778) (lf 102265185861778)) (node (lf 12684992669) (lf 8855392031758801862734) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 1125997771565187092) (lf 121510733439179) (lf 121510733439179)) (lf 9445881521099197104318)) (node (node (lf 22542605918217) (lf 7822176177757792567324) (lf 22542605918217) (lf 22542605918217)) (node (lf 21878128712) (lf 10067386390) (lf 21878128712) (lf 21878128712)) (node (lf 761937) (lf 97867675353126) (lf 761937) (lf 761937)) (lf 3195173))) (node (node (node (lf 112161729937549) (lf 3359067) (lf 112161729937549) (lf 112161729937549)) (node (lf 16174686353) (lf 7822347321140702724136) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378728590) (lf 1157562559563251828) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 13577380161132323242032) (lf 1126027462137823282) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 47830836387863) (lf 6198790635077291409424) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 8855401021365870575662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254355) (lf 7453232281387094294542) (lf 65426915254355) (lf 65426915254355)) (lf 13946306041455445884986)) (node (node (lf 10551816850933027094542) (lf 8043483061248158040088) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12819325087) (lf 141296371138568) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 6567779563046216957974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3350935)) (node (node (lf 128104447385737) (lf 7822320292945868685340) (lf 128104447385737) (lf 128104447385737)) (node (lf 972891882211803272) (lf 1157555957124677668) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105561) (lf 8707745999584586399782) (lf 2105561) (lf 2105561)) (lf 3391789)))) (node (node (node (node (lf 747680011046158471) (lf 3522875) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130304812884109) (lf 7895963155152276619294) (lf 130304812884109) (lf 130304812884109)) (node (lf 14631420107) (lf 13154656324) (lf 14631420107) (lf 14631420107)) (node (lf 132506789159081) (lf 137450899849266) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 783713206245908614) (lf 3211631) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 33538661720085) (lf 7379508371979579588652) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948557) (lf 97865662087176) (lf 16174948557) (lf 16174948557)) (lf 139104933028053)) (node (node (lf 7895918115861830975622) (lf 7379454313390888255504) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 9371873831031705026614) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 10066509844) (lf 5973401685) (lf 5973401685)) (lf 139105067245805)) (node (node (lf 1319065) (lf 7379517368183718068248) (lf 1319065) (lf 1319065)) (node (lf 1564857) (lf 1157507577001721868) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 9076599807470062682134) (lf 14832738461) (lf 14832738461)) (lf 3227925))) (node (node (node (lf 110511187435657) (lf 3211591) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105872015) (lf 7896107270340352737310) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 15972966510) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 15570976850) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 3309943) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 9150485875051465343020) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119860996235410) (lf 945832893064839180) (lf 119860996235410) (lf 119860996235410)) (lf 140204444672215)) (node (node (lf 972865490711134344) (lf 7379481334988652527632) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124077) (lf 9298086864632337252424) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 1098969576328445972) (lf 14564368537) (lf 14564368537)) (lf 69827243663455)) (node (node (lf 161631833538599) (lf 9298140881439586730008) (lf 161631833538599) (lf 161631833538599)) (node (lf 46734412161093) (lf 1157554856136638478) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 115459727441956) (lf 14967070879) (lf 14967070879)) (lf 3391773))) (node (node (node (lf 5167620109) (lf 3490125) (lf 5167620109) (lf 5167620109)) (node (lf 3288670225) (lf 7379517376979811090472) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330891) (lf 141302815080522) (lf 61029271330891) (lf 61029271330891)) (node (lf 13503584177088541573198) (lf 135255903092846) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14161436819) (lf 3441021) (lf 14161436819) (lf 14161436819)) (node (lf 105015642841239) (lf 7600959373956556062766) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206611) (lf 9076870017950147264524) (lf 134705007206611) (lf 134705007206611)) (lf 9445854497302812360888)) (node (node (lf 119859250970770) (lf 9298113855443775946768) (lf 119859250970770) (lf 119859250970770)) (node (lf 4228341815) (lf 9372026966613175435342) (lf 4228341815) (lf 4228341815)) (node (lf 14832853195) (lf 1126007667169984532) (lf 14832853195) (lf 14832853195)) (lf 1056893)) (node (node (lf 10920724719606218145800) (lf 6641602571436743295004) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436416069) (lf 1157554856673509398) (lf 5436416069) (lf 5436416069)) (node (lf 663585) (lf 15570616358) (lf 663585) (lf 663585)) (lf 3326245))) (node (node (node (lf 3154255887) (lf 3318163) (lf 3154255887) (lf 3154255887)) (node (lf 168228903354419) (lf 9371873823335123632168) (lf 168228903354419) (lf 168228903354419)) (node (lf 1712209) (lf 6051171642093026263048) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 1126027463748436042) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1252047977422454807) (lf 7822104113566684741648) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825639465) (lf 9298239972726016966702) (lf 3825639465) (lf 3825639465)) (node (lf 7986733143) (lf 97866064740366) (lf 7986733143) (lf 7986733143)) (lf 140204713140411)) (node (node (lf 86441664369572614550765582) (lf 6198817661073102192664) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325175) (lf 1157516372826439688) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 1044926383081701398) (lf 8389369947) (lf 8389369947)) (lf 3514795)) (node (node (lf 8560081976655523119240) (lf 9371864809538799108124) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 11140382753) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9445732885817342951584) (lf 9076707902657212792870) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457327)))) (node (node (node (node (lf 40134926016521) (lf 3440961) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877965025420) (lf 6420241643651337650206) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928551661581) (lf 17248632906) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 129755526299716) (lf 7315742795) (lf 7315742795))) (node (node (lf 927837191354310790) (lf 3408241) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 101716973740197) (lf 7896017206044386557996) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948497) (lf 15570370568) (lf 16174948497) (lf 16174948497)) (lf 138555110105268)) (node (node (lf 7896026205551422750854) (lf 8855193839290336739344) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11585104751533025091634) (lf 8855401025763917086774) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973385289) (lf 1098960780235292692) (lf 5973385289) (lf 5973385289)) (lf 139105067180221)) (node (node (lf 160531650773029) (lf 7379535382582227583000) (lf 160531650773029) (lf 160531650773029)) (node (lf 1548473) (lf 17248124940) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 1044950572337872918) (lf 6376087631) (lf 6376087631)) (lf 3162391))) (node (node (node (lf 900803498022609030) (lf 3342663) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1071953480082833550) (lf 8855401012569777553438) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130306960629957) (lf 16509747233) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 135254024044626) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697059465) (lf 3424633) (lf 114908697059465) (lf 114908697059465)) (node (lf 30239992635415) (lf 9371909854331165917228) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369429) (lf 91268860657676) (lf 48933972369429) (lf 48933972369429)) (lf 17114783927)) (node (node (lf 10671595667) (lf 7896026197850478526480) (lf 10671595667) (lf 10671595667)) (node (lf 8389107741) (lf 9298239987019668127816) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 13556596756) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 140204578889967)) (node (node (lf 100616656707719) (lf 6715326497336932417564) (lf 100616656707719) (lf 100616656707719)) (node (lf 178126521466949) (lf 1056788) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587343) (lf 134151425392676) (lf 17114587343) (lf 17114587343)) (lf 3522845))) (node (node (node (lf 42334217805837) (lf 3195219) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702697) (lf 9297978760649094119464) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465358) (lf 1157555960211685458) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 137455463252086) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418967) (lf 7822347324439237607470) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 6124994650483552600078) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056315)) (node (node (lf 10478164998020239958028) (lf 9372062961325334003728) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228309039) (lf 9372026971011221946454) (lf 4228309039) (lf 4228309039)) (node (lf 14967070931) (lf 1098989367538040852) (lf 14967070931) (lf 14967070931)) (lf 2105597)) (node (node (lf 92919941079177) (lf 9297942725255005323292) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 1157560354231730198) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827025) (lf 135251071254566) (lf 1827025) (lf 1827025)) (lf 3260711))) (node (node (node (lf 3154370575) (lf 3473761) (lf 3154370575) (lf 3154370575)) (node (lf 100617462112403) (lf 9371900844932887904296) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465169) (lf 9126969352) (lf 5436465169) (lf 5436465169)) (lf 132507057660081)) (node (node (lf 87421443301523) (lf 5829873768000938803216) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639529) (lf 7822239241346715402292) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 15570419726) (lf 119311441748119) (lf 119311441748119)) (lf 139654890217658)) (node (node (lf 12819095695) (lf 9297870665461944008728) (lf 12819095695) (lf 12819095695)) (node (lf 9371806279240076607646) (lf 1157522969896304648) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820701) (lf 111060741341206) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 1157532867514368038) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908903) (lf 9076743931454231822374) (lf 1908903) (lf 1908903)) (lf 3277107))))) (node (node (node (node (node (lf 1196166) (lf 3359031) (lf 1196166) (lf 1196166)) (node (lf 90673421238059478307602444) (lf 9372026939125384740892) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7181393995) (lf 1157559255793827878) (lf 7181393995) (lf 7181393995)) (node (lf 16712081641) (lf 111062620389426) (lf 16712081641) (lf 16712081641))) (node (node (lf 96216999387271) (lf 3195235) (lf 96216999387271) (lf 96216999387271)) (node (lf 102266796662930) (lf 9372026945722454507560) (lf 102266796662930) (lf 102266796662930)) (node (lf 5436416017) (lf 90169080578056) (lf 5436416017) (lf 5436416017)) (lf 68727597867093)) (node (node (lf 118209782161559) (lf 7895909104260166680592) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 9372026952319524274228) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 137448483930126) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 68727732084829)) (node (node (lf 1318945) (lf 6641602569237720039448) (lf 1318945) (lf 1318945)) (node (lf 499761) (lf 1157554855733985288) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 134150485868566) (lf 14832853197) (lf 14832853197)) (lf 3375377))) (node (node (node (lf 1188989886728962057) (lf 3178821) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 61026184060967) (lf 7379481342685233922078) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323595) (lf 1900705) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 115462277578826) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 26939175854089) (lf 3539313) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 9371756731943835041836) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505580115) (lf 137448081276936) (lf 185823505580115) (lf 185823505580115)) (lf 69827109511255)) (node (node (lf 84628054252200188107210772) (lf 7379472327789397770256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325107) (lf 9372062982216054931510) (lf 12819325107) (lf 12819325107)) (node (lf 8120901657) (lf 909817289648668692) (lf 8120901657) (lf 8120901657)) (lf 9445872513900345131196)) (node (node (lf 11544101029) (lf 9298059816646293913624) (lf 11544101029) (lf 11544101029)) (node (lf 1515681) (lf 1107974028415385612) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 7748380198661611896868) (lf 6376054815) (lf 6376054815)) (lf 3375385))) (node (node (node (lf 614413) (lf 3490121) (lf 614413) (lf 614413)) (node (lf 3288719405) (lf 9372080983420424912926) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 17249026170) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 16510681206) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850312) (lf 3187075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93696104730989123407757334) (lf 7600869301964008489006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 115458116829196) (lf 64327135158293) (lf 64327135158293)) (lf 13872528070710259515480)) (node (node (lf 14698373277) (lf 8855337954478412857360) (lf 14698373277) (lf 14698373277)) (node (lf 12685058221) (lf 9372026965513663807564) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 16375513108) (lf 67626072694859) (lf 67626072694859)) (lf 9445881521099734106334)) (node (node (lf 1384489) (lf 6715371533333206204444) (lf 1384489) (lf 1384489)) (node (lf 14228717765) (lf 747686058896179222) (lf 14228717765) (lf 14228717765)) (node (lf 1056863) (lf 9076680879959936892964) (lf 1056863) (lf 1056863)) (lf 3490079))) (node (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 8855337967672552390696) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717199) (lf 1157559260491448428) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788145326) (lf 9002920932959310135346) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1243039680132513813) (lf 3539327) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9076653869361651925142) (lf 9371873826633658515502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854716100) (lf 90169483231246) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 69827243630651)) (node (node (lf 1302559) (lf 7600761203478323494936) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 141303082745889) (lf 8523341855) (lf 8523341855)) (node (lf 14698569931) (lf 1108016358136594452) (lf 14698569931) (lf 14698569931)) (lf 3252619)) (node (node (lf 128104984289445) (lf 9297978754052024352796) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 17248321572) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105565) (lf 7453367402570055188518) (lf 2105565) (lf 2105565)) (lf 3457321)))) (node (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 7379454321087469649950) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860593524939) (lf 11946696754) (lf 119860593524939) (lf 119860593524939)) (node (lf 16712016041) (lf 130853829984306) (lf 16712016041) (lf 16712016041))) (node (node (lf 113811198713999) (lf 3342691) (lf 113811198713999) (lf 113811198713999)) (node (lf 64324987412517) (lf 9371729710346070769708) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 1044926382142177288) (lf 16174948559) (lf 16174948559)) (lf 1675407239156768820)) (node (node (lf 118208171532423) (lf 7379409277394614468624) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416524441) (lf 7896134305132256542774) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101206) (lf 1071984264193359886) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 114852675792889672658288700)) (node (node (lf 270353) (lf 8855220865286147522584) (lf 270353) (lf 270353)) (node (lf 1056817) (lf 1157562552315494408) (lf 1056817) (lf 1056817)) (node (lf 16980353237) (lf 7453286328980669349910) (lf 16980353237) (lf 16980353237)) (lf 3490065))) (node (node (node (lf 110510650499207) (lf 3293509) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957943850287122137102) (lf 9371756724247253647390) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 17248911468) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 134153975529546) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072140) (lf 3211639) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1098981675520925874) (lf 7896107278036934131756) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 119861130461395) (lf 9395404812) (lf 119861130461395) (lf 119861130461395)) (lf 1684412239320891446)) (node (node (lf 119309428007063) (lf 9150359758868735950864) (lf 119309428007063) (lf 119309428007063)) (node (lf 1126004373065261234) (lf 9372026955618059157562) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384921) (lf 909818389160312852) (lf 14564384921) (lf 14564384921)) (lf 2089087)) (node (node (lf 30239724216359) (lf 8855401009271242670104) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105505) (lf 10805690382) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 97867541135396) (lf 14967070935) (lf 14967070935)) (lf 3490073))) (node (node (node (lf 3020038157) (lf 3293515) (lf 3020038157) (lf 3020038157)) (node (lf 3288703017) (lf 7822203205952626606120) (lf 3288703017) (lf 3288703017)) (node (lf 61028331806795) (lf 141302815031364) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826438324271) (lf 135255768875116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9150404811357684154414) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 134149814779916) (lf 119311307530437) (lf 119311307530437)) (lf 136905775554793)) (node (node (lf 119857371906194) (lf 9298086833846011674640) (lf 119857371906194) (lf 119857371906194)) (node (lf 16980091053) (lf 8855401038958056620110) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 909834881834975252) (lf 138003542139091) (lf 138003542139091)) (lf 9445881518900173848766)) (node (node (lf 26940786663433) (lf 7895963154052764991516) (lf 26940786663433) (lf 26940786663433)) (node (lf 21878194248) (lf 17248206870) (lf 21878194248) (lf 21878194248)) (node (lf 1056861) (lf 107763280150566) (lf 1056861) (lf 1056861)) (lf 3227941))) (node (node (node (lf 112161730035853) (lf 3391835) (lf 112161730035853) (lf 112161730035853)) (node (lf 8855234388183685070992) (lf 7896134297435675148328) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1071971074416656526) (lf 1157562559697469558) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111225898279995991998988336) (lf 1044946177378304068) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47832447000599) (lf 6420151563962208682000) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655849) (lf 9150548926545760272430) (lf 3825655849) (lf 3825655849)) (node (lf 7986667603) (lf 1044926382544830478) (lf 7986667603) (lf 7986667603)) (lf 13946297033705294348346)) (node (node (lf 10551960966121102950414) (lf 8855139800492854706200) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 17114325179) (lf 725162012505718792) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 9076536757075279380502) (lf 1810525) (lf 1810525)) (lf 3416479)) (node (node (lf 128104984289417) (lf 7896107269240841109532) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249731208) (lf 1157560355171254308) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1777825) (lf 9002893904764476096550) (lf 1777825) (lf 1777825)) (lf 3457325)))) (node (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 8855193846986918133790) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 13154394180) (lf 1679437) (lf 1679437)) (node (lf 1117024664621220008) (lf 111063828348996) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 927828394321764486) (lf 3244399) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64324987297813) (lf 7527082324569524437036) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 107761266884616) (lf 14027432081) (lf 14027432081)) (lf 136905641074869)) (node (node (lf 7896026205551489900690) (lf 7600815242275805528080) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 67624059232307) (lf 8855392018564662329398) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401673) (lf 801723200399654932) (lf 5973401673) (lf 5973401673)) (lf 139105067245789)) (node (node (lf 1319057) (lf 8855256894083166552088) (lf 1319057) (lf 1319057)) (node (lf 1564849) (lf 747686058225090572) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 7748515298953851863062) (lf 16980353181) (lf 16980353181)) (lf 3277077))) (node (node (node (lf 110512261177481) (lf 3227975) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458745999) (lf 8855337962174994251806) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 17248927854) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845393964) (lf 129756465823826) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 97316511015053) (lf 3342711) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 9371864818334892130348) (lf 1499191) (lf 1499191)) (node (lf 119861130453138) (lf 1125976880844013580) (lf 119861130453138) (lf 119861130453138)) (lf 140204444672183)) (node (node (lf 972878685320454294) (lf 8855220860888101011472) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124061) (lf 8855392028460266979400) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 1107976775717404692) (lf 16711885001) (lf 16711885001)) (lf 115457138711704186634616894)) (node (node (lf 100617059377319) (lf 9298239960631389061144) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857270853) (lf 1157555955648282638) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 15570599972) (lf 14967038159) (lf 14967038159)) (lf 3440925))) (node (node (node (lf 5167751181) (lf 3539277) (lf 5167751181) (lf 5167751181)) (node (lf 7583703081) (lf 7822239234749645635624) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 1157555959674814538) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503521126143666798638) (lf 137454926381166) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322675) (lf 8855337970971087274030) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704470319301) (lf 9529622542) (lf 134704470319301) (lf 134704470319301)) (lf 9445854497302812229816)) (node (node (lf 1286173) (lf 9298122862643030704144) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 9298239993616737894484) (lf 4228341807) (lf 4228341807)) (node (lf 16846135515) (lf 127556905418772) (lf 16846135515) (lf 16846135515)) (lf 1056889)) (node (node (lf 10920724719606218129416) (lf 7600842270470639566876) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5973286981) (lf 1071945232067444758) (lf 5973286981) (lf 5973286981)) (node (lf 106390194915959185433296928) (lf 129753513033766) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162407))) (node (node (node (lf 25840603766799) (lf 3375457) (lf 25840603766799) (lf 25840603766799)) (node (lf 168229171789875) (lf 7896161319033439420456) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465229) (lf 6124958618387998687240) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107185) (lf 1108013065775792210) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10256777044239291973655) (lf 7895891089861657165840) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 3825639449) (lf 9372026949020989390894) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907479) (lf 107761669537806) (lf 65427317907479) (lf 65427317907479)) (lf 139105067032763)) (node (node (lf 10671546511) (lf 6420178589958019465240) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 9127075848) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 9076545764274534137878) (lf 6241869853) (lf 6241869853)) (lf 3547567)) (node (node (lf 8560118005452542083208) (lf 7822347314543632957468) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 11141390374) (lf 1663051) (lf 1663051)) (node (lf 2900074) (lf 9224281855247157641254) (lf 2900074) (lf 2900074)) (lf 3506479)))) (node (node (node (node (lf 40134926082057) (lf 3473729) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763625100) (lf 6641602572536254922782) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344237589254090412032012) (lf 14093533217) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255299691) (lf 130855037943876) (lf 8255299691) (lf 8255299691))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 8043591158634331406380) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 129751499767816) (lf 1728595) (lf 1728595)) (lf 136355885252788)) (node (node (lf 1253401) (lf 9297915697060171284496) (lf 1253401) (lf 1253401)) (node (lf 1414197357364871227) (lf 9371909859828724056118) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8120901717) (lf 1107967979624251412) (lf 8120901717) (lf 8120901717)) (lf 139105067049149)) (node (node (lf 160532187643941) (lf 7600959361861928157208) (lf 160532187643941) (lf 160532187643941)) (node (lf 1548465) (lf 882782501436162060) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 9002956946363166375958) (lf 8523604059) (lf 8523604059)) (lf 3211543))) (node (node (node (lf 900812294115631238) (lf 3375433) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071961176731410574) (lf 9371909846634584522782) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121509793800333) (lf 16510099574) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554573168844) (lf 137453047332946) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633258023) (lf 8855419034664868462636) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 9076545758776975998988) (lf 51132995625029) (lf 51132995625029)) (lf 140204310192311)) (node (node (lf 12550660253) (lf 9371765723749927010320) (lf 12550660253) (lf 12550660253)) (node (lf 12685107381) (lf 9372026963314640552008) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 14093533204) (lf 1794139) (lf 1794139)) (lf 140204578889951)) (node (node (lf 12282306727) (lf 7822131141761518780444) (lf 12282306727) (lf 12282306727)) (node (lf 117111747322053) (lf 2105364) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 135250937036836) (lf 14966972575) (lf 14966972575)) (lf 3359007))) (node (node (node (lf 9887797121271134814221) (lf 3277139) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11879702673) (lf 9371765736944066543656) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967755) (lf 141303083761772) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735727) (lf 1044942877635412018) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243022086335823893) (lf 3383707) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 105015642742935) (lf 7896134300734210031662) (lf 105015642742935) (lf 105015642742935)) (node (lf 990910679573217476) (lf 82472901722126) (lf 990910679573217476) (lf 990910679573217476)) (lf 69827377979483)) (node (node (lf 85837127663781805736230924) (lf 9372080975723843518480) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309023) (lf 9372062999808240975958) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 1107996566926999572) (lf 138003676356811) (lf 138003676356811)) (lf 2105593)) (node (node (lf 128104447402149) (lf 9371756723147742019612) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 1157516374705487908) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105567) (lf 137450094542886) (lf 2105567) (lf 2105567)) (lf 3309863))) (node (node (node (lf 5301854223) (lf 3490145) (lf 5301854223) (lf 5301854223)) (node (lf 102816485367955) (lf 8855401018067335692328) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436448841) (lf 909801896485748744) (lf 5436448841) (lf 5436448841)) (lf 9445818464107209818288)) (node (node (lf 100615582834835) (lf 6198808649475800924176) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639513) (lf 9371765743541136310324) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 129751902421006) (lf 135804653068499) (lf 135804653068499)) (lf 138555311210682)) (node (node (lf 14966579343) (lf 6715371531134182948888) (lf 14966579343) (lf 14966579343)) (node (lf 516157) (lf 909801900177178632) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 115458787917846) (lf 8389369933) (lf 8389369933)) (lf 3260681)) (node (node (lf 59927477723173) (lf 8855392004271011168284) (lf 59927477723173) (lf 59927477723173)) (node (lf 6107537483) (lf 141302814785574) (lf 6107537483) (lf 6107537483)) (node (lf 2023663) (lf 1099005863568244774) (lf 2023663) (lf 2023663)) (lf 3309875))))) (node (node (node (node (node (lf 9597689991) (lf 3408183) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 9372080982320913285148) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175328519692063703115) (lf 1107976778603741222) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16175145161) (lf 115460666966066) (lf 16175145161) (lf 16175145161))) (node (node (lf 113809185431687) (lf 3228003) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 9372080988917983051816) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 6567779555349635563528) (lf 7583965201) (lf 7583965201)) (lf 68727597867061)) (node (node (lf 100615985488019) (lf 8855139796094808195088) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622761) (lf 7896107283534492270646) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176150) (lf 9224173755661961019406) (lf 999917878962176150) (lf 999917878962176150)) (lf 68727732084797)) (node (node (lf 270367) (lf 7822194189957278826520) (lf 270367) (lf 270367)) (node (lf 466993) (lf 1157555955245629448) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 135249997512726) (lf 16980353243) (lf 16980353243)) (lf 3408145))) (node (node (node (lf 9740205152083657228297) (lf 3195205) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 61026049777679) (lf 9297942726354516951070) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 2105576) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478797) (lf 15570911306) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 26939175837705) (lf 3178869) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702859460773) (lf 7896026213243641315372) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505596499) (lf 78074720927756) (lf 185823505596499) (lf 185823505596499)) (lf 69827109511223)) (node (node (lf 84628054252200188107210760) (lf 7895981161854204739600) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001528610995) (lf 9372080996614564446262) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384981) (lf 1107975676205760532) (lf 14564384981) (lf 14564384981)) (lf 9445872513900345000124)) (node (node (lf 12080971941) (lf 9371864807339775852568) (lf 12080971941) (lf 12080971941)) (node (lf 2105529) (lf 1157507577135939598) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 8781397866791225835556) (lf 8523604047) (lf 8523604047)) (lf 3408153))) (node (node (node (lf 614415) (lf 3539273) (lf 614415) (lf 614415)) (node (lf 3288719401) (lf 6641602578033813061672) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132620) (lf 141302814883890) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574799) (lf 16779116666) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252833928) (lf 3195259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 9371756733043346669614) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 15570403340) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955258445950812216)) (node (node (lf 14698143891) (lf 9298059812248247402512) (lf 14698143891) (lf 14698143891)) (node (lf 12685058205) (lf 9372062994310682837068) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185298) (lf 16509747220) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 9445881521099734106302)) (node (node (lf 26940786663461) (lf 7379454319987958022172) (lf 26940786663461) (lf 26940786663461)) (node (lf 14228750533) (lf 10066599958) (lf 14228750533) (lf 14228750533)) (node (lf 778273) (lf 9002920925262728740900) (lf 778273) (lf 778273)) (lf 3522847))) (node (node (node (lf 94568470151309) (lf 3490135) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879653521) (lf 9298059825442386935848) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491791) (lf 1157559260625666158) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 9076707909254282559538) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 5756068777307456864272) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 8855392014166615818286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 91268994875406) (lf 1761367) (lf 1761367)) (lf 69827243499579)) (node (node (lf 34636696838159) (lf 7822122132363240767512) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325111) (lf 1157502079175065608) (lf 12819325111) (lf 12819325111)) (node (lf 16846119123) (lf 6125057705276382412822) (lf 16846119123) (lf 16846119123)) (lf 3285391)) (node (node (lf 101716168319113) (lf 9371765730346996776988) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 141302814769188) (lf 128107668906121) (lf 128107668906121)) (node (lf 1810593) (lf 7748515307749944885286) (lf 1810593) (lf 1810593)) (lf 3522857)))) (node (node (node (node (lf 11208351879) (lf 3440955) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 7600815249972386922526) (lf 130304812884133) (lf 130304812884133)) (node (lf 13826097355) (lf 17248436274) (lf 13826097355) (lf 13826097355)) (node (lf 15638012073) (lf 134152364916786) (lf 15638012073) (lf 15638012073))) (node (node (lf 113810124955783) (lf 3178861) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 6715425585324827770924) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 8707610875103090622472) (lf 14027448465) (lf 14027448465)) (lf 1675405039931916340)) (node (node (lf 118209782210711) (lf 7895918111459421437968) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 8855364996966898057270) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553951382) (lf 1108013061212389390) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 114852675792889672121417788)) (node (node (lf 1319071) (lf 9297942723055982067736) (lf 1319071) (lf 1319071)) (node (lf 96718788214909369626001440) (lf 76974471151628) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 1044932980151566358) (lf 14832803997) (lf 14832803997)) (lf 3178773))) (node (node (node (lf 110512261111943) (lf 3342661) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318524477583) (lf 7379517371482252951582) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629963) (lf 15972810785) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930605) (lf 135253487173706) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098979476296319140) (lf 8043681230626878980140) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 981902380739747986) (lf 882782497342128140) (lf 981902380739747986) (lf 981902380739747986)) (lf 1684415537855774774)) (node (node (lf 119309428007049) (lf 9297933711458680799248) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 9371864833728054919240) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 945847186716147732) (lf 14564368585) (lf 14564368585)) (lf 69827243729007)) (node (node (lf 161631296618535) (lf 9298122867041077215256) (lf 161631296618535) (lf 161631296618535)) (node (lf 9445588753034933305504) (lf 9530515470) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 107763145932836) (lf 14967070927) (lf 14967070927)) (lf 3522841))) (node (node (node (lf 5167521805) (lf 3391821) (lf 5167521805) (lf 5167521805)) (node (lf 3288702993) (lf 9297942731852075089960) (lf 3288702993) (lf 3288702993)) (node (lf 7449731147) (lf 1157554859760517188) (lf 7449731147) (lf 7449731147)) (node (lf 61030076637231) (lf 137454792163436) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1466515) (lf 3391869) (lf 1466515) (lf 1466515)) (node (lf 135802102669463) (lf 9371765740242601426990) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771155) (lf 135249326424076) (lf 134704738771155) (lf 134704738771155)) (lf 136905775456473)) (node (node (lf 119859250970780) (lf 7896161305839299887120) (lf 119859250970780) (lf 119859250970780)) (node (lf 16980091037) (lf 9371909873022863589454) (lf 16980091037) (lf 16980091037)) (node (lf 14832853203) (lf 1071964470836232212) (lf 14832853203) (lf 14832853203)) (lf 2105473)) (node (node (lf 26940786647049) (lf 9297915703657241051164) (lf 26940786647049) (lf 26940786647049)) (node (lf 21878194254) (lf 141302814654486) (lf 21878194254) (lf 21878194254)) (node (lf 729169) (lf 111061815083046) (lf 729169) (lf 729169)) (lf 3260709))) (node (node (node (lf 918828892453732493) (lf 3473755) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1466419) (lf 8855364989270316662824) (lf 1466419) (lf 1466419)) (node (lf 1071978771065200782) (lf 76974940848136) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 13577380161132323012656) (lf 9076743947946906239044) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47832447049751) (lf 7379382255796850196496) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 9298122879135705120814) (lf 3825655833) (lf 3825655833)) (node (lf 5839151127) (lf 8781397854696597929998) (lf 5839151127) (lf 5839151127)) (lf 13946306040904549089338)) (node (node (lf 10551960982613844549654) (lf 9297861658262689251352) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819292335) (lf 1157507576733286408) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 91269531746326) (lf 6241869909) (lf 6241869909)) (lf 3449251)) (node (node (lf 6789194545579406164104) (lf 8855337961075482624028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1044953874296242312) (lf 1125990077601628196) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2105553) (lf 9076680881059448520742) (lf 2105553) (lf 2105553)) (lf 3506477)))) (node (node (node (node (lf 22541666230281) (lf 3375425) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062952877965025444) (lf 9297915704756752678942) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551710789) (lf 13556596769) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 115461874925636) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837190414786694) (lf 3285391) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93091568025198314593337380) (lf 7600869300864496861228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 111059801817096) (lf 16174948553) (lf 16174948553)) (lf 139104664330421)) (node (node (lf 7896026202252887867526) (lf 7822176171160722800656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 67624193450035) (lf 9298113876334496874550) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901719) (lf 882787994900283412) (lf 8120901719) (lf 8120901719)) (lf 139105067245757)) (node (node (lf 1351717) (lf 9297978751853001097240) (lf 1351717) (lf 1351717)) (node (lf 1564833) (lf 9395511308) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 9002893895968383074326) (lf 1826911) (lf 1826911)) (lf 3293461))) (node (node (node (lf 110512261243017) (lf 3260743) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 9371864810638310735902) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724033677) (lf 16375881844) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 130855977467986) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114908697059469) (lf 3375481) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 8043708252224643252268) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 82472767504396) (lf 1744981) (lf 1744981)) (lf 136905775308983)) (node (node (lf 7969822190145161576584) (lf 7822230214356251344912) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 9298113886230101524552) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 11945787412) (lf 14564270233) (lf 14564270233)) (lf 115457138711704186097745982)) (node (node (lf 96218610196615) (lf 9372026936926361485336) (lf 96218610196615) (lf 96218610196615)) (node (lf 178125984563269) (lf 270356) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587351) (lf 129753378816036) (lf 17114587351) (lf 17114587351)) (lf 3473693))) (node (node (node (lf 24740957921293) (lf 3359055) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 7896026211044618059816) (lf 7583703057) (lf 7583703057)) (node (lf 7449862223) (lf 127557443002450) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538449985582) (lf 135256305746036) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 9298059828740921819182) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 1071934784021889038) (lf 134704738771141) (lf 134704738771141)) (lf 9445854497302006923448)) (node (node (lf 10478020867438799912972) (lf 9298239956233342550032) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4228341791) (lf 9372026969911710318676) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066955) (lf 1062960569982205972) (lf 122610245066955) (lf 122610245066955)) (lf 1056881)) (node (node (lf 97318121824421) (lf 7822203199355556839452) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899512329) (lf 1157559254720086038) (lf 4899512329) (lf 4899512329)) (node (lf 1827037) (lf 130853024677926) (lf 1827037) (lf 1827037)) (lf 3211559))) (node (node (node (lf 43432789811215) (lf 3408225) (lf 43432789811215) (lf 43432789811215)) (node (lf 168229171806259) (lf 8855392010868080934952) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465225) (lf 78074452492296) (lf 5436465225) (lf 5436465225)) (node (lf 132507057856721) (lf 1108016365787070574) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1252047979033067543) (lf 8855121781696298680336) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639541) (lf 9372062977818008420398) (lf 8120639541) (lf 8120639541)) (node (lf 7986667543) (lf 111060204470286) (lf 7986667543) (lf 7986667543)) (lf 140204578660539)) (node (node (lf 12819095703) (lf 7379409281792660979736) (lf 12819095703) (lf 12819095703)) (node (lf 17114325167) (lf 10805641224) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 97866601611286) (lf 6241820749) (lf 6241820749)) (lf 3383707)) (node (node (lf 8560118009301034123400) (lf 8855364982673246896156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 50033081294923) (lf 11141128230) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958121) (lf 1044950573411614758) (lf 1958121) (lf 1958121)) (lf 3162419)))) (node (node (node (node (lf 1188972293469110281) (lf 3506497) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8707709976289488437388) (lf 7600833264370896437278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 14094180434) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960523) (lf 134153572876356) (lf 7449960523) (lf 7449960523))) (node (node (lf 9346855575561) (lf 3457393) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996995749) (lf 8855247897879028072492) (lf 103915996995749) (lf 103915996995749)) (node (lf 50033618231379) (lf 130851011411976) (lf 50033618231379) (lf 50033618231379)) (lf 138554908508340)) (node (node (lf 13745439023113) (lf 9371702673355143708688) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107379) (lf 9371927874227233570870) (lf 12685107379) (lf 12685107379)) (node (lf 5973385241) (lf 747687700647411732) (lf 5973385241) (lf 5973385241)) (lf 139104664527037)) (node (node (lf 160532187676709) (lf 7822320290746845429784) (lf 160532187676709) (lf 160532187676709)) (node (lf 1548449) (lf 1157540562351046668) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 91270471270436) (lf 6376087583) (lf 6376087583)) (lf 3277079))) (node (node (node (lf 900812294652502150) (lf 3408201) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8781505959783715618958) (lf 9298239963929923944478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 17248993398) (lf 130305886822541) (lf 130305886822541)) (node (lf 138554573168812) (lf 15839592556) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 114908697043081) (lf 3473785) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258007) (lf 9150666019036560490540) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995624981) (lf 97865930522636) (lf 51132995624981) (lf 51132995624981)) (lf 16577650871)) (node (node (lf 14698143901) (lf 7600959357463881646096) (lf 14698143901) (lf 14698143901)) (node (lf 12685107373) (lf 9371900864724097204300) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978131) (lf 1900564) (lf 67626206978131) (lf 67626206978131)) (lf 140204578889919)) (node (node (lf 11342766215) (lf 7895918118056491204636) (lf 11342766215) (lf 11342766215)) (node (lf 116561924391109) (lf 115457378631700) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587295) (lf 137449960325156) (lf 17114587295) (lf 17114587295)) (lf 3408159))) (node (node (node (lf 95118293082253) (lf 3293523) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 7822257249148155150376) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 141303217979502) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191861423) (lf 9076680887656518287410) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1243039678521868309) (lf 3408255) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 135802505322647) (lf 8043708253324154880046) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269854716114) (lf 1044917586451677198) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827377979451)) (node (node (lf 12684861581) (lf 5829873772398985314328) (lf 12684861581) (lf 12684861581)) (node (lf 8523341879) (lf 9372026973210245202010) (lf 8523341879) (lf 8523341879)) (node (lf 14967070923) (lf 134155988795412) (lf 14967070923) (lf 14967070923)) (lf 2105585)) (node (node (lf 101716168335497) (lf 7822239228152575868956) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 11006148641) (lf 128107668906181) (lf 128107668906181)) (node (lf 1826977) (lf 7453286337776762372134) (lf 1826977) (lf 1826977)) (lf 3326247))) (node (node (node (lf 5301985295) (lf 3514795) (lf 5301985295) (lf 5301985295)) (node (lf 102266796671155) (lf 9298122875837170237480) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965261) (lf 127552475791368) (lf 7583965261) (lf 7583965261)) (lf 9445818464106941382832)) (node (node (lf 118207768879251) (lf 7379400270195359711248) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 7822338320538517733428) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 130851414065166) (lf 122609976631447) (lf 122609976631447)) (lf 139654822838458)) (node (node (lf 105014031999119) (lf 7895963151853741735960) (lf 105014031999119) (lf 105014031999119)) (node (lf 516145) (lf 945844441561317384) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 15570485270) (lf 6241755165) (lf 6241755165)) (lf 3293449)) (node (node (lf 59926403915789) (lf 9371900838335818137628) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 1157554857747251238) (lf 7181279307) (lf 7181279307)) (node (lf 1958055) (lf 1108013062823002150) (lf 1958055) (lf 1958055)) (lf 3326259))))) (node (node (node (node (node (lf 10134560903) (lf 3522871) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 6420223629252828135454) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 1157562554328760358) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175145129) (lf 15570714674) (lf 16175145129) (lf 16175145129))) (node (node (lf 96217938927759) (lf 3260771) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538661834789) (lf 6641611587432091074604) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448525) (lf 9076536749378697986056) (lf 14027448525) (lf 14027448525)) (lf 66528305913909)) (node (node (lf 118208171532435) (lf 9297861653864642740240) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 9371846809433940754486) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 1044946173754425358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727329235005)) (node (node (lf 270365) (lf 7379481339386699038744) (lf 270365) (lf 270365)) (node (lf 1056825) (lf 1157559253780561928) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 137449020801046) (lf 14832853149) (lf 14832853149)) (lf 3440913))) (node (node (node (lf 84122371432583) (lf 3227973) (lf 84122371432583) (lf 84122371432583)) (node (lf 61027123585039) (lf 9371729702649489375262) (lf 61027123585039) (lf 61027123585039)) (node (lf 121509793849541) (lf 15838576673) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792478765) (lf 129755928952906) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361882121) (lf 3277173) (lf 44531361882121) (lf 44531361882121)) (node (lf 846777897163571364) (lf 9371765739143089799212) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 120410953392339) (lf 1044913188270882828) (lf 120410953392339) (lf 120410953392339)) (lf 66528440148023)) (node (node (lf 84628054252200188107194376) (lf 8043555114444149587984) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845889723) (lf 8855337977568157040698) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 11140382740) (lf 14564384969) (lf 14564384969)) (lf 9445872513899808129212)) (node (node (lf 12081004709) (lf 8855364980474223640600) (lf 12081004709) (lf 12081004709)) (node (lf 1450145) (lf 1157516373229092878) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 9002758795676143108132) (lf 6375989279) (lf 6375989279)) (lf 3424537))) (node (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 6715398561528040243240) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 1157554858552557618) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 130857722298476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237139) (lf 3219847) (lf 1237139) (lf 1237139)) (node (lf 101717107957911) (lf 7600878309163263246382) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 129751768203276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13872528070710259286072)) (node (node (lf 14698373279) (lf 9371864802941729341456) (lf 14698373279) (lf 14698373279)) (node (lf 16980091061) (lf 9372081008709192351820) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844770185290) (lf 16778215444) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 9445881521099733975230)) (node (node (lf 31338833174565) (lf 7600815248872875294748) (lf 31338833174565) (lf 31338833174565)) (node (lf 5839118409) (lf 10805755926) (lf 5839118409) (lf 5839118409)) (node (lf 761945) (lf 1044950573277397028) (lf 761945) (lf 761945)) (lf 3178789))) (node (node (node (lf 112160656195725) (lf 3539287) (lf 112160656195725) (lf 112160656195725)) (node (lf 16174686377) (lf 9371864816135868874792) (lf 16174686377) (lf 16174686377)) (node (lf 1071978771065200842) (lf 1157560360539963508) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 13577380161132323242064) (lf 9224281861844227407922) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 30238650343447) (lf 5829855753602429288464) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 9298113871936450363438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401683) (lf 6567788565847425204238) (lf 5973401683) (lf 5973401683)) (lf 67627146502203)) (node (node (lf 52228882882575) (lf 7895909108658213191704) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 1157503178686709768) (lf 12819325103) (lf 12819325103)) (node (lf 16846119115) (lf 90170020102166) (lf 16846119115) (lf 16846119115)) (lf 3318163)) (node (node (lf 128105521160357) (lf 7600959364060951412764) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874766045380) (lf 1157554857613033508) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1777873) (lf 1044942876830105638) (lf 1777873) (lf 1777873)) (lf 3375405)))) (node (node (node (node (lf 11208417415) (lf 3506491) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 7822176178857304195102) (lf 130303739076749) (lf 130303739076749)) (node (lf 14631403723) (lf 13153894433) (lf 14631403723) (lf 14631403723)) (node (lf 136905372803241) (lf 135251876560946) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113811198828687) (lf 3244397) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638464533) (lf 6862999537914772619308) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 8781397851398063046664) (lf 14027432137) (lf 14027432137)) (lf 1675407238955171892)) (node (node (lf 6715326495144419672198) (lf 9371657637358869921808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9150418326558640242840) (lf 9298086854736732602422) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 9224480000436622770190) (lf 1777753) (lf 1777753)) (lf 114852675792886373586534460)) (node (node (lf 1319069) (lf 7600869289869380583448) (lf 1319069) (lf 1319069)) (node (lf 1564861) (lf 141296639574028) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 9002812831175090257942) (lf 16980353229) (lf 16980353229)) (lf 3195157))) (node (node (node (lf 92919001391241) (lf 3162439) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403519221903) (lf 7600959365160463040542) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793849485) (lf 15973228654) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722466349) (lf 137452510462026) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849055752) (lf 3277175) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675319574692) (lf 8855337969871575646252) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 117661972979858) (lf 909804095509004300) (lf 117661972979858) (lf 117661972979858)) (lf 17114800375)) (node (node (lf 828750302635278472) (lf 9371720687753653223440) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124085) (lf 8855365006862502707272) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 127554489204756) (lf 16711885013) (lf 16711885013)) (lf 69827243728991)) (node (node (lf 161631833489447) (lf 9371909843336049639448) (lf 161631833489447) (lf 161631833489447)) (node (lf 1613893) (lf 17248141326) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 111061680865316) (lf 17114587355) (lf 17114587355)) (lf 3375389))) (node (node (node (lf 3020136461) (lf 3457357) (lf 3020136461) (lf 3020136461)) (node (lf 7583703085) (lf 9371729708147047514152) (lf 7583703085) (lf 7583703085)) (node (lf 5302214671) (lf 1071964474259128388) (lf 5302214671) (lf 5302214671)) (node (lf 69826438094895) (lf 134156391448686) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1728659) (lf 3416479) (lf 1728659) (lf 1728659)) (node (lf 105015642841255) (lf 7600896323561772761134) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330785989) (lf 137448349712396) (lf 121510330785989) (lf 121510330785989)) (lf 136905641238745)) (node (node (lf 119859250954386) (lf 8855391997673941401616) (lf 119859250954386) (lf 119859250954386)) (node (lf 1564735) (lf 9298239990318203011150) (lf 1564735) (lf 1564735)) (node (lf 138003542139083) (lf 1107993268392067092) (lf 138003542139083) (lf 138003542139083)) (lf 1056895)) (node (node (lf 31338833158153) (lf 9371702679952213475356) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 1062938032812687382) (lf 1646665) (lf 1646665)) (node (lf 1056849) (lf 115459861659686) (lf 1056849) (lf 1056849)) (lf 3309861))) (node (node (node (lf 1171471) (lf 3539291) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 9298086847040151207976) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998050958) (lf 7453115184498247565320) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132188794928) (lf 1108013065238921290) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1252030385236410391) (lf 7600743184681767469072) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639543) (lf 9371909855430677545006) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 9076545759876487626766) (lf 65426781003799) (lf 65426781003799)) (lf 140204713140443)) (node (node (lf 10551960982613844549646) (lf 9371648634557661675544) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819292319) (lf 747686057956655112) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 7748380190965030502422) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 8560118009301034123428) (lf 9298059818845317169180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874766045320) (lf 1157562554194542628) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1712289) (lf 1044946175365038118) (lf 1712289) (lf 1712289)) (lf 3359023)))) (node (node (node (node (lf 40133852274697) (lf 3408193) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693858444) (lf 9371702681051725103134) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 42336231399437) (lf 13557309514) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255283307) (lf 15570862148) (lf 8255283307) (lf 8255283307))) (node (node (lf 927837191354318991) (lf 3375473) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93091568025198314593222676) (lf 7822230229749414133804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027399313) (lf 115457848393736) (lf 14027399313) (lf 14027399313)) (lf 138555110105300)) (node (node (lf 7896026205551489900678) (lf 7895963147455695224848) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414164371881812018) (lf 9371900852629469298742) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 5973401625) (lf 945838390622994452) (lf 5973401625) (lf 5973401625)) (lf 139105067180253)) (node (node (lf 1315079681447624741) (lf 9371765728147973521432) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105535) (lf 10805673996) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 9076680872263355498518) (lf 6376087639) (lf 6376087639)) (lf 3326229))) (node (node (node (lf 756688309946753158) (lf 3293511) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1071961176731410598) (lf 9371900839435329765406) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130306155323533) (lf 17248977012) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 134154512400466) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316511015049) (lf 3408249) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307680295) (lf 8855392013067104190508) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369477) (lf 90169349013516) (lf 48933972369477) (lf 48933972369477)) (lf 17114783959)) (node (node (lf 972878685320454280) (lf 9371756716550672252944) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 8855401035659521736776) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 13153894420) (lf 16711884953) (lf 16711884953)) (lf 115457138711701987074490430)) (node (node (lf 11745435815) (lf 9372080980121890029592) (lf 11745435815) (lf 11745435815)) (node (lf 178126521434181) (lf 1318932) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038111) (lf 130852890460196) (lf 14967038111) (lf 14967038111)) (lf 3490077))) (node (node (node (lf 42333143965709) (lf 3162451) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 8855256902879259574312) (lf 11879702701) (lf 11879702701)) (node (lf 7449731087) (lf 141302815146066) (lf 7449731087) (lf 7449731087)) (node (lf 17114734831) (lf 137455329034356) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418983) (lf 9371864819434403758126) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 1107963581577723918) (lf 134705007206597) (lf 134705007206597)) (lf 9445854496202495295672)) (node (node (lf 10478164998020239958036) (lf 9372026932528314974224) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8523341883) (lf 9298239994716249522262) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356819) (lf 1071967769371164692) (lf 138003676356819) (lf 138003676356819)) (lf 2105599)) (node (node (lf 101716168335525) (lf 8855220867485170778140) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101460473106039078920) (lf 1107974029086474262) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827033) (lf 134151559610406) (lf 1827033) (lf 1827033)) (lf 3227943))) (node (node (node (lf 43433863553039) (lf 3440993) (lf 43433863553039) (lf 43433863553039)) (node (lf 102816619602099) (lf 9298113868637915480104) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965263) (lf 7231763262812585050120) (lf 7583965263) (lf 7583965263)) (node (lf 132507057856689) (lf 1126035162343096438) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1252047979033116695) (lf 9297843639466133225488) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825541145) (lf 9372080992216517935150) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151126) (lf 115458251046926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139654890217690)) (node (node (lf 14966579351) (lf 7600770210677578252312) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 9127862280) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 107762206408726) (lf 8389369941) (lf 8389369941)) (lf 3178761)) (node (node (lf 8560118009301034107016) (lf 7896161312436369653788) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302231115) (lf 17248337958) (lf 5302231115) (lf 5302231115)) (node (lf 2023657) (lf 9002956955159259398182) (lf 2023657) (lf 2023657)) (lf 3195187)))) (node (node (node (node (lf 1188989885655154697) (lf 3522881) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1433647) (lf 8043555122140730982430) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 17248698450) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255266891) (lf 135253084520516) (lf 8255266891) (lf 8255266891))) (node (node (lf 26939175854093) (lf 3482023) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702859460787) (lf 9150395803058917769260) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522266157846528083) (lf 134149546344456) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1135043461982617780)) (node (node (lf 48929945329673) (lf 6641602564839673528336) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393267) (lf 9298239977124063477814) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901705) (lf 11006148628) (lf 8120901705) (lf 8120901705)) (lf 139104127525053)) (node (node (lf 99517413531813) (lf 7896107267041817853976) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105533) (lf 141302814572556) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 6567788577942053109796) (lf 6376054863) (lf 6376054863)) (lf 3293463))) (node (node (node (lf 900812294652559497) (lf 3424585) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1071961176664227982) (lf 9372026940224896368670) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629901) (lf 16778215457) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957301805228) (lf 15973810286) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 6493974569610265067656) (lf 3506553) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 65424633159703) (lf 9372026947921477763116) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 107761535320076) (lf 64327135158341) (lf 64327135158341)) (lf 1144050661371592886)) (node (node (lf 12550643859) (lf 7822320286348798918672) (lf 12550643859) (lf 12550643859)) (node (lf 12685107357) (lf 9371909871923351961676) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195859) (lf 15838576660) (lf 67626341195859) (lf 67626341195859)) (lf 140204578824383)) (node (node (lf 12282355879) (lf 8855148809891132719132) (lf 12282355879) (lf 12282355879)) (node (lf 116561924391109) (lf 141303082745876) (lf 116561924391109) (lf 116561924391109)) (node (lf 778333) (lf 7231925407792333471780) (lf 778333) (lf 778333)) (lf 3440927))) (node (node (node (lf 112710479126669) (lf 3342675) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 7600959370658021179432) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491851) (lf 141303620632692) (lf 131406606491851) (lf 131406606491851)) (node (lf 17114718415) (lf 1044946176170344498) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182981059645553180693) (lf 3473791) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 7010591510958326464662) (lf 9150512897748741242926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109380) (lf 8781325797102559870990) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 68727731871803)) (node (node (lf 14832345229) (lf 6715317487938654404632) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 9372063014101892137072) (lf 4228243487) (lf 4228243487)) (node (lf 16846151899) (lf 135255500439572) (lf 16846151899) (lf 16846151899)) (lf 3187075)) (node (node (lf 128104447402121) (lf 7896026204447548293148) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 11007172644) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810649) (lf 7748434242956652068902) (lf 1810649) (lf 1810649)) (lf 3408169))) (node (node (node (lf 43433863667727) (lf 3539297) (lf 43433863667727) (lf 43433863667727)) (node (lf 100067639189650) (lf 9371909852132142661672) (lf 100067639189650) (lf 100067639189650)) (node (lf 5436448785) (lf 6051207670890045292552) (lf 5436448785) (lf 5436448785)) (lf 9445818463007429755056)) (node (node (lf 100615985504407) (lf 7600761199080276983824) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639145) (lf 9371864822732938641460) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 134149948997646) (lf 135804116164759) (lf 135804116164759)) (lf 2072701)) (node (node (lf 122608365592719) (lf 8855193843688383250456) (lf 122608365592719) (lf 122608365592719)) (node (lf 516129) (lf 1157540562082611208) (lf 516129) (lf 516129)) (node (lf 8389369885) (lf 129752439291926) (lf 8389369885) (lf 8389369885)) (lf 3326217)) (node (node (lf 11068316686594672459788) (lf 8855401011470265925660) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107553867) (lf 1071947981584711718) (lf 6107553867) (lf 6107553867)) (node (lf 2023591) (lf 8781713119864653971494) (lf 2023591) (lf 2023591)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p32917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c591875d16421d64592874d1706316c1f08bf90cd2226c3b688b91eb23c5c58b86830a361b2278bc7570eb62c8c0cb8b831eb2316c1f08c4d079e12d478b85151ed70f2c1db8f699d1a20ba7acc2f905f6296c01a89969e2f065c5c18c5b07c21d5c3ae8b2117f219a444d876d11721d6c591874d0bd2178c76ac6c916231a042714669832e1d5c3ae8b210e9a17b42f185db0cde19a423e8477090a190c5848b111276111c058846c97f3094c12a8a5b006624ea5f6c1970eae1d745908759164a0eec584862b17060f8462d4acd890a02ba0cbc7570eb62c8c3ae87590bd2178c31d8197159a146c28f8b17160e2fae1dd84da97d30954242866e97b70cd43874acd832e1d743ac863b0c7a1d5c2f183ab073e2b345ed8be593ca018c0b04bdb8c421d5c3ad8b230eba2c843ac8b250e9a17a41d583a50afe0ce438788c5119a0e1417c82fb0ed6296c4cb8899026e19bc01a8481160d2b363ab875b16461d6459285e90bc61a043418ed4918b0ce42bf86c90e1e22dc2e4c8cf1199065e3ae87590c7618f431087570eb62c8c5908b250e9a178c1d5839f032e296c17c8253118a2b3436488b711721dac3b688cd113619bc2e484850e1e24ec19c80611eb12b363ab875b1646145428d852316362c5c4cb84a91eba000a462c1970eba1d6431d87570eb62c8c59285e90bc61a043418b1709c60eec415c61318491d9e3af893b002a1d9609b89968ebf17b41d583a900c203120fbced30339065e3ae87590c76104c31e81f90eb60e941cf81c303ee1a5c34c84b509a60a140cf82a701a20a0c18888c50bf217dc2fa819707520e941cf839717b62fac5f48f4b0eca2fb20cbc1970f8e1f3c3af87670fa620ac1dc81af17f123165f28c4b0ed2065a3eac7cf044721c441541f78eae07dc3ae87590c7a0e941cf82230fa33d8c57d47698fa21da41dc4765835e186c3ea87d90ec21d9446288af0dda1ab429d84e50965088e3ab875b16462c1c28f875d164212043ac8621164a1d341d483970d0a0bd462f86c90bf217d445c8c0318ca1db444d866f044608dc56641f78c1a1d5c3ae87590c7a18ec7b4875b16462c941d28c5f0d0a2bec78b80d103ed3da63ad87590bda17a434b83bb0c1a0f9a7b3c643047507de3ae875907520e9431e819f03ee00b40014f65917623427b1c19f05611eb63b987ac9ec30ed4411c5f310463d7e46188809ebb17a41d583a50266001c09b4f5b8bc60eac1cf81609eb305844f24f5786523d5606682829ea71d743ac863a9ea30ca40a44f4f80421f4c3bbc8c30eed3d3675c81b09e971d643ab8ee78aca1bda3eec7dd1dce0f2a7a4c3a9072e003c00582349e8f033c0014f45852606727a1c7570b7217c27a0c5730b2e291a79fc38d0d8e3c9440c4f37891e3cda523ca4702b504fe09f80029e7b174c78388d910e53cee0c7833f06ca0eb24b9c07700ea25ca79cc25704313cde1dd83e89e6b14b426e4a2f891216b47968a2f0be2101c799c52d078919fe3ae84950cfd3cc61dd858908853cbe3ae867e9e5b16042c183c492ef25dc039898895a3205c1c64a2f891211a2511ca2f00ee01d45114a2f945e01cc5684f2b833e07da794c515148d3c9e3b9887e9e4b1db445c4a478ba61ec4467887486c3296c1b08a469e273c4c0aa487b919e1fa2428c77110f6174a3f6c57b0c62080c20f87ed10fa2142791c7eb113e234a790c38d1e0e205446cc8db11b11e6e463879a9e3f14cc36a4f1d864a0b3c13e4f1b864a0b3c1414bef84be0d0c0cf821297db2fb45f783ac9e33064409a85e9075920060ad82970f6622ec4004f17833e0d0c1544f158686097c1d6412f832204ba789c7b7071a1dc440e4f118b1e1ca2606cc0d18160eb2787cbf317ee0eb276cced90f353c3630c8d3e97772edc5dd83ac826b064409a47378e9e168439b480991b62022785c3f508353c263a785a50e6d3c1e3a787369e0b233c3d84f038eaa19b4780c38d113a227c40d4eff919e226277ec8ad11913bee2e9886911b621ca42ac8db10a92236461888c9df33ae40d64ef7910617ca77ac7d90f3b22543ce4ef3844a2eba778c75d0eb21d5c57b8af30c562b5a41bc871106d3bbe00280929ddb17d461247698ed220b2775c7690fb93ba63ee83cd1dcf1da441c4ee58ec220c41e64ee3800e00ea770c4eb1dbf0f3476ec4a51db720c476cc8c710b13b5e30a85f29dab137458b4ed38ed21f42768c42b07893b3e25f8ecd89463b2e1dc8ec99d1a215a763c3a5073e0aaa3c6c8c30f192c36327864716193b162758eb49d87001c0014ec184e63acc2514ebf90e2217275ec8870be53aee2f984a3110f221c42dc89510b53ae62f987d5118e220a75bc4290c753ad625282751d67217443887fa9d6308940d84eaf85763a4e2f98e9304e93ab606b8bc09d571d743ad85ed0bd20fa43094ea984e21fdc753c7610faa06ba752c4d30d2d3a8e15d82749d43221c2f94e9f8fea3a7646187c69d373a5c74cce930be53a5e14582729d2b0a342f982731d27221c3fcc8950ff13a463548af49d1f1d6c3ac82a10d31212e438884a908f1d8c4234e8d9186208a745c0c91d13002c0014e87800a000a742c8831d07231c41847638ec6221644285f29d031d6c3ac8ac315be1a145704e7f915a221273ec8c70fa939ee24082530cd939e62f685e907cd) (ReplayFast.packedGroup 6 0x1d6c3ab85e90bb620ec35f85ff0a0a033c001800516f20ae45b8483b8ebe033c0018005001a2de45b882bb17111d7e3ad87570e9a17a42f185db09b6141c1d78b5b0d920f5c45e8705913e21021c1c75b0eb21a6209cc0e5032e039c33480eb0bb60eac1cb83830e0a04e40c04705879e1d743ad87590eae0e941cf8a43148228dc34180d7170e317c515861303d20ac209cc19701ca039c075866907061d5c1d2839f0e0a033409c82ab0ebe27f40698b008ebf035c06a89da8e0b065c0018005001a2dc415f8b890bee2e02334c75d0eae176c1d583970902120c23a8a3f12ae2d440448180870717a42f184e309ba0bb43ae87570bda176c1d583a9072e0e0c3348181147628fc254825304aa285c48780c30d3f00a400146698bd2178c26e875d0eae19a451d8a3f0952092412a8a27121e020c00146698bd2178c27183af0eba1d6c3ab83d710821dbc45e866916be092412a8af5010e2562334c5e90bb61d743ab874d0d921b1c35086690a162d62334c7590eae0924127825304aa19a4342895b010e2bda334c757074a0e7c3348087126e24bc7b1891c8cd31d5c1d2839f158a2a2c7b18a4e87070ebc2ed83ab072e19a41c181808cd31d743ab874d147e0f5c337883f1176226a1c1c06f09360ebc17681890eba1d6c3ac87570e9a0f5c41d883f10821dd43b6876f10d21e1c44d88bd015a19bc4ab8b6116be2d641c180890d92129c382870716a22d742cc85448af70ea41d28e8703e90e0e03782ed03121d743ab874d0f0e2064056838d12ae0d640438af2832f1d743ad87590eae1d342f485e3164a2c845918383160e120428f857b0cd21a7c553824f0c5a19bc44d876d107e065c3af83d6832f065c0238757186e265c1c18b070bda0eac1d48013002e031449d41978eae1d745908383160e12043ad8b230eb22c9434f8aa70c5a1d34127866f11321dac3f48669032e318c3428afb066e0e941cf8203032a0ac234fc7570cd21d74590875b16460e0c0cb8759164a0e941cf8bed0d0a2bec34f8b090c56316c158875d0eb6067c309475f875e138a34fc757186e265c0c4875d16421d7c422804700c601844f2893b04aa2b343c2876b0f621a7a422c75f0eae1d6c5918759164a2fb43428afb186e265c17d875d16420e0c583851f0902065c2f685e307520e7c223821d075e06540cf83d714b6211412981d30fcb1dcc3f24bed8eae1d6c5918c37132e0bec334875d16420e0c583851f0902065c3ac8b250e9a17b42f18c630d9218ac45e8b090ede21043af83d717da0ebc223475f8eae30dc4cb8383160e004c00b875f127530de3348c370cd21d5c3ad8b230eb22c941d2839f0d0a2bec58b82aa963b07a40d146698eae1d74590875b16460e0c583851f09021d64592874d0bd20eac1d286810cd22a9c127862d066e19bc44c889b0ed61db446688b90e1e1b242bf857105f6279458e899702823c5c09b46698cd21d6c3ac875d07061a64309819707520e7c0cf821497db011c3ab875d16421d6c5918383160e147c240874d05f61b2445c876d17da06243c389e500ba24ec12a80ae97db011c3ab875d16421d6c5918383160e147c3ac8b250e9a23147ac862b127601845844b178bd20eac1d281331eba1f4606480028cd31d5c3ae8b210eb22c940cb875b16460e0c5838c5b0c562c243168aa70d02147c2f483ab074a0e7c334804700c2018c49d89e51eb21a6417c82fb14b6265c0cf813702660a9c3b2c0c91d8519a63ab875d16421d64592819718b618b455383a9073e08622bdc7570eb62c8c3ac8b25162e1a0c5f28c3687073aac1d787570eba2c843b28b0908fa1d64592862b0af61d6c591874d074a0e7c3348047083e2134427876b0ede2264469866f0706093c129870f154e296c34086850fa119a63ab8765161219a400985ed07560ea40628bed12753aae33480130ecf17a42f683e88ecb19a400985ed0bd21d943b383bb1d560fc23b3c7570eba2c843b28a5b0cd2004c3ac8b250bd20eac1d28f5b0c5a1d9c5534f5b8eb21d5c592875b16462c5c341819717ca318a5fcc0c700052f963ad87590d2d1d960cb87650c1a316a588c3bb09c51d963348013032e1d5c3ae8b210eb22c942f685e90bc618b45fc8aa70ebe24ec5f28447008e018c4f28f5b162e1d945888f588ecb19a400987570eb62c8c2f483ab074a148c3b24f598eb21d5c59283390afe062c3ad8b230e9a3d627adc7590eae2c9419c857f03161d6c591874d0d06146c7acc6c91eb222da5f2c7570eba2c843ac8b250c5a2a9c5fc866900261d6c591874d0bd2178c1d583a5073e0ebc1dd8b170d06146c2bb86c9116e1dac43084c9026e265c06a8be497db1d5c3ae8b210eb22c9431581971742015c7ad89e48d3f1d643ab8b250afe0ce40ac4669832e1d5c3ae8b210eb22c942f685e30cd218b43158aa716122fe434f8bed088e011c0308063127627940c582550afe0ce456687851eb31dac3d881589e2f3b0c0994bf98eae1d6c59185e907560e9417d8f590ec91a7e3ab875b16462c5c3ac8b250d061a7c34b8b868d3f1d5c3ad8b23162e146c3ac8b250d061d3436488bd0ede1f8c45c876d0f0e1d7459086690c562c243168aa7032e17b42f183a9073e2fe45668447043a0f840ca8c5f03a61a7c0cf8a5a959b011c030893b03162b32334c1970eae)) (q (ReplayFast.packedGroup 6 0x65a4cbc7570eba17b41d483ab0186255c2f485db08f2120c23f8b51167604ec234842b07d1256e7ae8bf91275251e46082c3100f1dcc403480391b6200a49dc3ab074a17a4099493789da2d62497c8bf0f5721f43d5491d849219ba455c00d0005227619c815a91371a145ed462f8c5e312a14acc4918060e941cb8bd505be0a52441c80110e521063d388bb10ed1dbe3b787889063225c400c8db0f751ffe7b288628fd7049c487815a8fcf1ab43e8c7f70ebf231c455470783b20692317c3d51701080e3ae87590eae080c5b0862f1581080e3ae8757040518ae3ae875b0c261d5c4da8a831676006c5c042038c5618c455f41678d4e2f620b2c6851d5904ee09d8f530eae1d745a18759168e0594316875f156505967a98165188e04ec5f3875702ce2bfc1448bbe82cf0e941cf82a682cb3d4c09d8be704061d6c3ac8167123a318c34c8697050a12d40b281c30e0e31343b0c3e107811c1e1dc86238faa066a0b2cf530406059c09d891d18c61d6c3ac869702ca1d742f485e30c260f8426d81ed81a2000a0b3c1650fa23d4c5c1875707520e941cf839717a23c644d2811d177d05963118167001e00340b241679ea62e0c09d8be70eae0ea41d281ec82cb1d743ab8b430bda0ea41d580c3128e09543a684850cde22743b788791036226c3b688b91ea62ec45b1875b168a1d645a385db074a0e7c1cb8bd11e3206044d28a350a460bec0b381650d92174c383838c8c47000409d8f530eae1d6c3ac85e90bb60eac1cb8007000a24745e8818118c628d434c8697162e269407380e9032e2cfc13b8505094e05420f6c1ed17fa072453342958572065a127c3a902761d5c7a98759168e1d745a1839f043a2acc3168c2a844f202445a42038276080c7a9875e84073d4c3ab8759168e1d745a18ab30c5a316a0f7ce850be504ee61287570eb22d1c3ae8b431ea617d461586230be6220c3b088310eae0e5c2fc83a9046e2b5c3ae875b0276184c1e78b4307921924619413b83de011c0ca87570eb62d143ac8b470eba2d0c3a6813b165a147c24082031566067c57f8685066a0bd436488b70ed61ffc14a838312b6317a101c24f0c5a0cdc101866f1dfe1fa209dc1ef008e06543ab8759168e1d745a18227002600cc4a3818b04aa121405787850ed61fa409d8aff033e2acc3168337040504ee3ab8227006a269401989470eb62d143ac8b470d0a04ea113c1ef1ea61d5c3ad8b450eb22d1c3ae8b430bda17a42f183ab07520e941cf82270d021a143418aff167a067c559862d170604dc26e82ab177e2694068811d00d2000c5e8800b0185089e0f78047032a1d6c3ab8b450eb22d1c2f483ab074a089c4a387e713e201ac2bf8339033e2bfc17a87eb01a621023f5c18710011f9e2f683a90756030c03781ef008e06547a987570eb22d1c3ae8b430e9a17a41d2805d1566093c316833716c62e0c10187e70fd61dd43b787bb11a604dc5df870f134a04742df8bd102d605cc51a422783de026c113819f00d1089e3ab85e907560e9457f884102771d6c3ab8b4505ea1d645a383350eba2d0c12a818b032a1d34291822701a627c4497876b0ffe233414a813b071a20643b688b90d9104ee13687570eb22d1c3a68937146a04ec09e8b2916820c542b8870a926f1d5c1d2839706aa0d7c1ad8b2915ae065c09f81b51e920b7a497c75b0eae2d1417a87df8e9a0a5e45b86c8844f1d6c3ab8b450a460bd43ac8b47066a1d745a1848504aa062c0f78047032a1d342ed83ab072e0a5c3ff876b0f0a1e9440b80ab02460e3403780e502ca060451a402d8bda17a401683ee83df1d5c2f183ab073e089c0f7816113e1089e3ef893b0eae3d4c3ad8b450eb22d1c3ae85ed0bd2178c1d583a9074a299c30982270d062cf426e84e307c2031409b8947134a00545c18f4b0e022e2a113c93b0eba1d6c2fa8757168a299c17c86130bf2065411347df927617e43ab81950eb62d143ae85e307560e7c340816113e207bc53386130bea0be4113c7570eb22d1c1cf85e3075605844f883390afe061c2f483a5126e251c1138013125d089e3ae8757168612141298759168e1d341d4839703a61f7c3f0876b0eda23343c3881911361c3c056838d0cda01bc113823d1de124de3ae87571686094c3ad8b450e9a17b41d583a9018a004c01881d3134a1f8c291876f117a1b220f7c757126e2bfc49d8f530eb22d1c3ae8b430bda0eac1d4819f03d22acc06281ef128d24de7a9875b0eae2d143ac8b47050a1a1449b869918c524de3ab8759168e3d4c3ae8b4307520e7c49b495b84da0e941cb85f90bee300c633895985c20aec0cb493b873e3d4c1d487570eba2d0c3ac8b4718b624de31682191565220644085f2925f0054420491d8eb61d5c5a28759168e0e941cf86810d0a0ac457f490f8f62233c3d248458ede2272420c137134920fe1d2839f10771a04158475f87520e7c10a41ef82a607e4316805500da2e8209cc0e5032e039c33482ed0eba1d6c3ac87570e9a178c1d5839f02721a040f78a43147e290446286c9138222e40b0876d113619bc12782551442017448741ef82721a04072819701ce19a407582ed023617a42ed83ab072e06045f2883b1d1e0334141814703de1d7c28584b283df176c1cb83ab03020f3c1d483a50bee17fc0f78b81000a00f241dc0e5032e) (ReplayFast.packedGroup 6 0xeac01480c512ae233443087b10eb22d8419c857f030e1d6c5af874d0bc61a0c28d870f0c42028444e84c900ae0ebc223824e81431d743ab85e907560e9406a80a081471d5c3ae85ed07520eac01480c512ae17a41d28b65002e028609b89b481071d5c3ae85ed07520eac01480c512ae02043b587b10eb22d8419c857f030e1d9c1dd813b00ae0562040c7590eae1d745b08339030e00a43ad8b5f0e9a17b42f485e307560ea43d288b701022c0c04189b50a460bec0928123002603540628b5512ae005400b8a83167602840ca819f157e015476a824d075e0eec09d847f0fd902863a683a5073e03f2041c5e907560e9409988b700521d5c3ad875d16be1d342f683ab0752028c5ac85150106255c062802f00622a0c30982f9173e028436340838eae1d6c3ae8b5f01462d6404182f901f62a0a041c7570eba020458180a316b222dc04140fd85621a0436440839eba0e943ab875b0eba2d7c28a874d073e000c58b808305561a0436240fb87560e942f481371eba1d5c3ad875d16be145443a875916c215fc0c3874d006a2cec24185d30b4628fc07c800281471d5c3ae88170eb22d8419c81870eb62d7c3a68101020628fc0cb82ef06b60e343ab875d01022c0c3de8187005217b41d583a90146255c060806f02d1028e014875d0eae09441268a8317de2afa040c8170f7a1e943ac87570eba2d8419c818700521d6c5af874d0bda0eac1d482f5010226d407d85c10a2a147c5ac8b3b127604040818a3f032e0d6c1c6817100de03044ab80a30eba1d5c2f483a506fa094404f8a8302e200d451f81010269028e3ab875d0eb62d7c07d851f167614545ac85c10f4a02044da82f5102e1ef43ac8b610672061c014874d172204040818a3f032e0d6c1c6817104a2028c541803516c903ee3ab875d0eb62d7c17a875916c21a143ef40a98e9a1b22050c8750f7a1d643ab875d16c215fc0c380290eb62d7c3a685ed07560ea4353819701fe28fc2d185d302d601bc05080c112ad020e3ab875b0eba2d7c07e80fb16b21a9c0cb408185ea061c29180d3024500a63ac87570eba2d843ad8b5f008e256c4da81890a460bec0418b0301020e0c04087570eba041451f802912b626d40c4813f0152000c59588cb02820d543ba8b5d0f7616740b640a98eb21d5c3ae8b610eb62d7c0418b030d0a0cd4014874d027e000c595814116ba15c436f870a81031d643ab875d0eb6020c014895b136a02a400180cf0d320202054c75d0eae256c4da8105147e03a45ac80e5037a00a42f485db0bfe07b428340838052059c0418e8f0152000a041c1670eae1d740828a3f0052256c4da83f10006032413c808317a90fc60b387570eba00a43ac8b610eb62d7c2f485e30d062d540f684dc82cf06f42fc81668487227c3f1416784863b1c0de8029074a0e5c00185ff02ce031c1714243848639e41f8476d83121faa1f8c02912b600f431542438eae1d740de83a5073e0a9c15581950bf207640cf8abf07e2090c0b3462f8eb61d6475241678eae1d740828a3f12b626d40cb80e7037a00a43ad8b5f0eb217a42ed85ff0d2e134c2818b59022e059a121c7590eae1d745b08337020a28fc0de875b16be256c4da82fb0312011c3a681b315e60d7c121838d13b6205a1f8c7570eba17b42f483f10c5e2cea2bdc8bb0f4d04160148105020f0334001410580520e941cb81070af60b8c08280028af717fc0de4107837a17fc08340818eb21d5c3ae8b610eb62d7c2f485e3074a0e7c15584dd0101041e0cb8029020e000a1c1ca030afe034c44e890f02450a5e40c838c82cb2e1c08e8bc0820f1d5c3ad875d16be17a42ed81650d4e2d6408380cf0a0d05963ab875d12b626d42f485db018e033c5ec850702c906f60148bf903790a563b58296837b00a43ab875d12b626d41d2839f1796000c0de82950706033415543838eba1d6c3ac87570bd2176c1d283971d1e0b7c34b819701d62d642548504852b1d743ad87590eae2c0c34c87590eae1d745b0875b16be1a1414a41bd8eae1d7401480030eb22d843ad8b5f01522c0c34281bd052b033414a41bd8052000c054838282cb03ac5ac40a9874a0e7c06682a68107039c0cb408196aa05945814029815200a40058bcb0eae1d74054895b136a00a40408a3f010a2d442d3808315e60d7c006800b00de1d6c5af82fb0a4606243a689a50d421b1c45a87750f7605ba014c75b0eba17b41d583a9018600ac014882a81531d5c3ae89570152176c00283970756001c0c08a3f0012256c4da83a9046a2bcc0398ba7174a3bcc4d285fb176502a605487570eba255c4ad89b507520e943b68b3b002e15ec3c385f5037a07d23c3cb670eba1d5c2f685db08da2e1422b8b508af70004005800d0af62db42fb89a48edb00b4054c7570eba255c4ad89b50312011c541801504a2279445c876d0f0e02bc054806f132d22e612880150eae1d6c3ae8b5f05f6148c0c4874d0f4e1f8445c812501ca074436381a90d4226924f2c7570eba255c541825112b626d400a875b16be0bec2918189008e1d340028007001200fc4f280af0f0e1db43d388b9024a269435086c693cb1d5c3ae85ed0bd2176c23f847902762d44234846d085617d41f3402d8c1a00b24edc76b0fd207fa4e0c7a711761e1a4d2c75d0eae17a42ed83a5072e142c1738b5901d6))) (q (q (ReplayFast.packedGroup 6 0x17941d586f30e4d0dee0c580570afa056a19ac5d31082048a14ac52b0265093e0058bf8849b1f740d7421d800600141f7420385f2074a0ffc42b00cd07b606a85790ed905a6450816590fa1e2a0aac255090a02aa09fc5f905cd04ee2b78f0a8273062c03a85a701561e0c3c488db113e1eec3da816f06f6055207ec57f113a028c38740fb83120bec2918123125e1b22054c57f06721c3c0ab80a391aa020e43e87b681030eec22340598ee61f1202acf010cdd00b65fd8c6105763112014c75d0eae178c1d5839f005200b40b08a02805b00a43ab875d0bda0eac1d483a5073e0e5c04080e500b2031478c8957136a00b409d805716ca04745c7402d8eae1d6c3ae8b5f07520e5c1cf83a50102039402c8f19136a17b41d58029018a255c016875916c2020c05186830d0a2d545818f31167618ac00b8b6500aa3d8c55f40a381061d5c3ae83a9072e0e7c1d2808101ca016478c81651369020e2f68029005a178c22184450c421d5c3ad875d16be0ea41cb839f074a020407280591e3226d417d8523075603144ab875916c20ce42bf81870e9a17a42ed86810c5e1c3c466876b10ea22dc36286a10a0e2d6427784f3173a2dfc05385d280b300b43ac87570eba2d84014875b16be1d342f685e301f626d429182fb01061a0402c824f088a18844624059830e1d643ab875d16c215fc19c80a902b200a41d4839f00b22afc10c875d0eb2104c31d4083830e1d643ab875d16c215fc19c80a902b2020c09f813a81071d643ab875d16c215fc19c801301062d5407d89b50eb62d7c29182fb014217a42f184dd01a62c0c1d2839f0556034427182b1030e02a40ac80290bda0eac1d483bb0146255c74380c081531d5c3ae801301062d5407d89b50eb22d842bf83390eb62d7c29182fb0142034c581802d01020394014874d0bda17a42f183a5073e1ec43db876b0ee220f446a80a90d02137427182ab075e03f412783bb088a2cec31081390e1a09dc59586df16ba129c5ac80e90cd20f5a07ec029082603f40b4813f9ea604fa0b4c4131ea62e8207ec39f00520ea431080fc81531ec43b588b70eae1d7407d89b50eb62d7c29182fb015102860c380a081071d5c3ad875d16be1d645b0808101ca0ce42bf85e907560e9404181678a36061c17d80d50143049c4878156805b00b43ae875702ce2d742b18081014203943ae87570bd2176c1d583a5072e000c00281810a0a28fc5ac80e901050286072875d0eae17a41d583a5019a05140998a3f014226d2016c75d0eae059c5ae808101ca0ea41d2839f072e3c644da802d019a051451f80a181ce06f40cb402d8eba1d5c050802d16a902863ab875b0eba2d7c1d48397073e0e9404080e51e3226d417d85230eb22d843a68683052a0282016c7570eba0ea41cb839f074a02040728f19136a17b41d58029018a255c0b38b5d0ac6000c0b481ed002a00b454141ed8eae1d742f683a9075600a406289570bd22d9402b8f37049d05a63ab875d07520e5c1cf83a501ca3c644da85ed075600a406289570bd2176c59d801716fe141449b4167810203943ab875d0bd2176c1d5839702ce16642ce859716a228fc5ac8181011a3d1c28241678a76054c3ac87570eba2d840b38b2b029e1b7c066816882cf14ec0b381ed019a176c04080e5072e0eac0a9814b03021044046800283db0e7c1cb832a837b0e941cb816b85be17fc171416987e61d643ab875d16c20ce42bf875b16be1d341d2839f0a8e21a43ba88cb0e161a0434282ab1605059e29d87590eae1bda07dc08101ca24ea041c133136902063ac87570eba2d8419c857f0eb62d7c3a683a5073e02043b588cd010603ec310889b0e1e20ec58140fb80522e6407d87570eba00a41cf83a90106087455f81fd17c503ee3ab875d010602043b588cd0eb22d8419c857f0eb62d7c3a6889b0e1e20fc58140838eb21d74041863b0eba1d5c3ac8b610eb62d7c19c80810ed623342bf874d01061884387868316aa1a0407d85e90bc62c42041c0fb010602043b588610eb21d5c3ae8b610afe00a43ad8b5f0bda178c1d4839f02ce111c1d783bb16aa1a0c28d84c901aa26d401a82190345059e09d802907520e7c09f80fd174104fe014875d0eae0ea41cf805902cd03f610c820281f71d5c3ae80fb027e03f458180d312b626d20b3c219157d04fe041875d0eb6184c5e68105800e2fe207ec083032a02043b587e90eae1d740cf8abf01fa001400180c7179503f63ac87570eba2d8419c80290bda0eac1d480c112ae015412681fe81f70ea41d2839f072e2eea051c75d0eae026c02a8abf033e00ec7ae803e810702043b587590eae1d745b0875b16be03f434086851606028c07d87570eba02043b580a101062d52051c75d0eae02845aa85ed07520eac01480c512ae21343ac8b610afe17a42f183a5014604dc27189b5075e0eec09d805708fe041420f40fd8eba1d5c040876b01422d5446687b10eb22d8419c857f0e9a1c3c31080fd0106028a082c20316ca067c00a8a8281471d5c3ae83ab074a17a409b89b501a62c0c2f683a9005203144ab8b3b0c56028c0cf8055157d03f63ab875d0bda0ea41d58029018a255c3ac8b610afe061c2f1889d00ae093c22383bb01f72cec3ab875d0bda0ea41d58029018a255c2f483a5026e2da400b89b481431d5c3ae85ed0752) (ReplayFast.packedGroup 6 0x3b2c2504883882a0ed243fc0c9050521f63358879908a210243bc6ad094a1cac29d86fc8dbf0d0c36f4875830e291a438c1871e251d5e0c38f40827311e409c40fd830e03f20f6c51d03d9059e2bc81668c5f1d5c31740a9830e02a23c4c97312ed15d628e8788870706241c1441f8aea107a334c7510cd121963aa891c90430c1478a46c98ea61b22363c7530d8d1b0e3a986c282b3061c0ac4157830e055a0adc18702b51cce3a787328e6b1d3c39a40af831602ba055c18b0155199e3aa86668cdf1d5433741278312049a091c189024504960c481248e1f1d4438747098ea21c22335c7550cd5204641088108f7320843dc484390fa2192409c87d10851f0e43e87c28ffb204c3fe47a190261e823cbc8130f2d1dfe409877e8f3f21c43cf479590e21e523bec8710ef9213e44f884e8fe3227c3f848639176218a435c8cf10d5202e467880a90d3236c4344873912a229a3c9c8950f252186456888e8f0322b43c04779918e1de242ec8c3114917ce44485f28ba721fc2e9484190f2174a41fc8770ba520ce43a85d2903b21cc2e9438d903a0e3240dc81b071905b60c2816c82df06140b740ad831602b20b8c18502e111be30d846e8eeb12043c347678b6e1d9a3acc7570ee91c2e3ac870a8eb71d6c78f478383261e0a386c1930e190a560c88294903f0cf479c4155831605521d5c573075520663aa8be8902b14b479b475d8eb23c42062c193018902fe0c980be8187064c06140c1832603020c0c18d030119f63ae867c8cf71d7433d47ef8eaa39ea09bc191026d04c60c881308267064409947298eb21ca236bc75b0dad1d2e3ab874a8dab1d6c36a46d38eb61b4a368c75b0da11d263ab87488e8f1d5c3a347458eae1d123a1c7570e851c9e3ac87268e4b1d6439247238eb21c8a390c7590e410fb60c983ec8c57064431547e983a20e3440c87e191761f823e2c6ff0df51e9e1c685d31e4e207a3a6c81507191bb61c68821103d1b760b980928d4f02c40344683818e05cc0a845ed8c3e185c713446f8c2a39321cfc4eb073d11ae2f98e7f112508fe23785d908d508e611c8393047d176e30d87c4893f089457143a991b61fba1d2ce830f910e7e2a18ede832f003c0cb43978c361cb437640fb9d061fda016c4f5079900a63f480fb00523d2c016402980523bb441f85db0bda01bc23683a9072e08d401687590eae0e941cf832b107a1a0c5718ae1159e210436e85f718d60b8441940fb805a00a403787590eae17b42ed8eed08da20f4773802900de0ea41cb8235107e1a0c42085f7187a176c2f6802900de11b43ad8adf005a1d643a683a5072e1a8441987a7093e0b9c42e8adb01ca09dc08186990d4e3a045618989094e03ec06b8ad890bb1d643ab8ae315c22b3c24f86dd0fc6301a426c00900052106014804518a120f62b1841090672b1c3d3c75b0eae2b8c3528ade8f170f3435588350bd32254457449f8eb61d5c57186a315bd00b624f85ff0f4e0ea424f85fd072e00a4037823b0bd2176c2ff85030bda11b43c585fd0bf200b462e47a7907a30f224fc7a7093d1a9e2ed85ed005201bc23687590eae10443418ae315c22b7474086db18d11a0e22b8832893f30f42f485db0a0600a403783a9072e08d4776883f107a1a9c15985db0bda00a4037846d0eba1d6c3ac875715b62ba45778aed15d619146008c590362113c3ed8c5310e2104442e853b093e12d4341869718c920fe5fb8225186520f62758c1e9067113c629482b833a1f1e2f98f5f0f8d205e30a8ea08fe71f7c41947e39dd206c23efc8ad11251bb637687638ec623223eec4a5110e3b5a3b8c00b102d06f611487c310fa1fca016c75d0eae1dc456d402980522ebc3f487570eb21bdc1d48397074a0e7c787856718321be419485ed0bb600b42fd82371866119c22687bb037900b63ab87590df20ca437b8567005a1f720cbc2d5023100b62fa87570eb21bdc29d86f9062215946228c61005a3b1462b40298fc63bb45d787a70fd230cc6218c3d0e5a1d5c1d483a5073e0e5c11b8f0f0fbe20f40cb82b305ce03244158c1f09d600a20cbc197057e3a2c5e5483d8bd2176c745850a805300a457786ad0c9222c441dc837079920ae2b184b2902f031c0b981188fdb3af425247eb9d7206ba3f1cbaf1dda1f8c3f4c5f918491f8e3d387dc837b2f2c3ae83a9074a0e7c1cb8c0d037a0ae40cb8b0d158d1f7e61e83a9072e0e941cf8f0f12b230323eecc3d07520e5c11b83a5073e3c3c6198c190bda17a42ed8467089a1eec5e5850b05ce0afc27a8b0a8f8b1cb432a46a78eb61d5c3534771969a191c5a546a78ee21a9c35286a315911a9e3ab875b0ee2065c3538aee8f77002c0b980988f6f231c44847b1911617ca3d3c5f718491e2e22b8c328f13061c06a82f7024d1e1e3aa82530cdd1e0e13080c08eeb16bc3a547738b6a140a3b8cacb1d222baa1f6c49904d2030a1f5c3eb0bce0fb23b5c48f0b0617c2336c7550cd91d9e0c8810103011c3624b80c08e171a542c5872482c3063c0b046f384c2086236fc3ad0532084a362c1190226001c18381368d0b0344259466986721c32317c5bd06ee17dc3a5462b82060c0414a45e38baa176422245c18a4e16cc24485f0883f0ec423d841e89e7002c04843f18ba6220c0b843ab830e0ccc0ab43838a2e03a4091437d873a)) (q (ReplayFast.packedGroup 6 0x582486c037007a125c3c1421b921a039c4794217842e0e6c10d4f7985fa06924e0c255090a19b2286c9c10159142628685d70a113dde039835f02e13dd617f8259036607d27b9c5bd03013dc600381189edf10ac1e04f6d841a081c157420b840a082c1574f65897e3d8e2508ec99d920eda7afc3710b6a1aec3a5470b868e1c2a7aec0cf1c093d6e231840c9eb31ddc0104f5389da12827a5c48d1e9316b42364f418862083c0344bd180122f4418381a497a300dc3868bd09e7716143934f37891a0312566c3d51599096e12d808b01813cc62d786f50e8d3c9e299852f07852e261ba8b889e470f1420783c10a5a16b42c0848907591dae2d5876a9e3f124c0624f198e021a3a78bc543094516462c881609e2b16340b04f13834e0c140d14f1183ca0692785c5250a153c0624a867c9dff0d1c74f4efb83b23bca3bfc77f0041396e1ea8e5a9de7068c1a181a49de33724776c5f91c0d1dfe3bf882c9dcf0f541da4b898b722e220eec00903ba070276dc11d00452e0e29a8b829daf1584259476b8a4e1daa76ac58308853b1e17f833c821b0dbc08685b703010cf612f833d055d3b1626283b69d7b104c1dc4ead89da3b7a606c3a3073a0e9c1ca8c0c9d570cac0a44ea7868e18d438583c49d4b18f431f83470b1e1c9232ec25d091619f4233823f04d216ec048425d8916197412e867c9d3f190431e8e91892219f2747c0f7079a3a163d088389d03149473fc5b307591ad635a8adc9cf714a436a4e79819613fc2574c6b81fe04ca634c5b506e21aec3a34c6788521032632c34b0c721c9a631c537061a04da630c5370265317e09981370ec2137c27180cb09fe160425941178a6e1b5a089c1130002045a62ec561081d316e21e83c098b3160c2c484b098af01ac033826101852cf6338863e805300a459e4a35805228d2560c02915812b6e0148ada923b00a448e476b80521daa2e0c0290b811b7e01486de945f00a45174821805220822f8c0291e750eb601485f0855f00a41d642ad855e0e641564c5380c200ea628c41308921032454c68f09463afc4544c4d833a312e46184a29893188c1db4c4788561d82622c1c30349310e25f8886937b208c1dc4967937a039c4b349b9937203a44af4c3d819e15940a54c37816200e2619c159185705543b787b4984b0bec29186c70cda22f642288bc983f3afc2514c1989ea0afc1264c07942229ac03a891698070f3c1e44c019d3a066a423c84708092ff6792883e88d711ac2ed4bfb897e0eda5fbcea117df1fe41384bed882601aa5f4c163043e02625f3c3cf0c252f96791820097c73ae47584bdb800a3d1a5ecc563081d2f56215840c97a300240ec803c979b05b402c85d2911b22343194bcb85761f8a5e0c1d903452efe149819a97670acc142827e9623070c5884bb193120f325d7c83707912e9e11281ac974b208c1db4ba18b9220ca5cfc54309492e760cc8b999d4e1f225c8c77f10712e3e218840c97173da41e44acd87922b344174b898cc21d2a5c3c18b108220fc3b7857b015a0e140934b85869208625c1c035061604da5c0c56516ff033c2584b7984b603125b8c0c905012db627583cc96d303ec138417982f208c404c4b678a5604da5b2c153029d2d8e03b80ac96bf0aec0d74b5595d20dc45aa872896bb0afc0d74b5b89ca2d6625a84ae96ab17543a54b51896a1a3a5a6c4e5096a12aa5a5c565168f033c2594b4587360e841554b4384be08625a0c2bd04e92cfe26283b8960f13d45834b3d8686095c1d64adf8dfa1be42c28ade96771a5437d4b2d897e1a3a595c2bb04e12ca62488f2e964b12fc6984b23853a256a590c53102652c5e131867a96230a140d24b0d85762c2e0d781c3158e0692584cefb0a892a2e2778a8a960f0afc3564b0389d60f2a580c30503e92bfe150827e8cff19fc133826303452bee0f38af78546069257ac4930f052bce262889095df13941e64aeb81a20a0a574c6fb0df20dc43ac4ae38dfa1bdc1a0872895bf0d1c3944add86061b4a174c0d105010b96174839105c91c161eb870510812b6e2a585570be12236446888095b3162c37d4ad789a60f12567c0b300c92b3674683b49597113c41d4ac982ba0522563c28504e12b161e783bc958720dc1e54ac18296063c0af85f0957f130c2504ab3857a2882553c3e107852a2e15f80f694cf0bec3d34a5b83920662523c1ef148711341e64a41857e06c251fc53b0d0521de2f48876901f1f0c4074a37882626d251ac3c3078214942c485f0945714a43694a278a761292510c28b04e1285e1e789f1896a0f0a4f2c1c91df125ce1e789730785276e44a8734936b12d41e2488b911617ca4d2c3c1078a0f3c25a89978796262676d84a092ef05cc2794973896a12824adc31f05012476190891c92b30a8c0eb81a492af09c406b84a092770a3413849378926030a48ec3270759164e2c9834d02c1243e74683b291b721743fa48d588760f12467c36f030123361e783ca91930f541e548c7882a13041dc48c585663d5a14bc249052d230e75f87ce914f0a2445348bb89860a3445cc4a11d6609c2457c4c1110d22b614588a784e2229674f819c913f032416a8282913b0b547ab489b867a086244ac85111c1224e150888e8fe31fc440d4891882a0ee2447c329019a0a02445cebf0941222674183ca910f) (ReplayFast.packedGroup 6 0x3afc7edc3cd1fb3112451384109faf2e2c1db4f6b87aa3daa7eac56118ba1386424841089bf13842ef84de9fa31864314c4151379189614586310c4a189e1dc882d10523b4c4398627033918963148625033a3f4434746319d421ec44de88731da61a3c318819c9fa7187c6814b2d8c5218940ce8b2d1fa321cc3e64fcf8a86187c75d4ebd8a76088c75e840e98930f540e48c48885f10bc1d64fcd9a06185c67d4fcb8ac23174753842f15c53f262068411082614ec766482790c2209a7e3c53b0826103a7dac4ed097e128442c88571d063a341dc8c510799299e0c48a6690f31d5443c40558316015243ec18b10f931360c48c4c98bf14c462f4bfd83122ff25f9c47517e52f460ec8bd09e473c8c20640fd867203f27d4c4871f7902ae12a80aa9f4709247d44f7985fe3de210ac429042902a63a880a8827711cc09d4ec78a463e8a0f9c4851d8d07c60f983a103e1203e1ee880e98d70c0463546698afe19a27d2c0c91f692f7e1b58fa486930d245ef4bd78a5e2f5a58cc37716313dce1bb8f72822f0c3408b46b58a521ad27e2c0d1095d31861868c609e630dac7984c658b1e31927e1c4bf13132c0c27589889f83000c01c80c71f7f0c2c0994fbd89120f027ddc4d307851f8e22b82250fc505a6064827e8157121405581691d8d3ee62618eba9f6f13d41e547d78fbe1f5a7dac2d904fd3ece28f86c69f6316143924faf860e0aaa5c9c2670c0e2e4a7d6c20f03453eae124866c9f531924336423584b20db40d982349f4f10841e0848908193e9637a85af0e913e8e17d86c69f4317dc36b4f518dca3d427cfc5fb0e913e760d982369f3715fc387405584aa121402a4f998e9217ec3a34f978ae21c2243cc48510f220627cac5fb0cf93e4e35787469f13206c12181d29ea30d5c3994f3f90ba1a3a787c46308213bbe2fc82369d8f0954335487d84aa121443e4a678a46299a75ac72d0d593a9e218840e9553005c5544e8189d62ec2627c6171e1d2f2e2758bca989b0bec2918f3e988306340c7814c987717dc3a54c2f917e1b2246fc73511be21143364c298cf617d47974bfd8ea60bec2918bfd0d8d183e3078f2e982f0bf41734abf89d62afa606c0cd063a0a02605c189030a13b40784c05860e14c409b4bff8bea1d2a5f9c5130b3e174a5efc0630b212f5e18486930dad2f4e13080c4979f135426b83ac978710a420746278c4e1a3a5ddc343054d2ede207848708212eae38886fa97471d9c2958101072204ca5cbc58308892e4e32c848b0cf92dbe1078f81087a2c6e31f8ea70c812c662de8746947710ac2054a3986ca069c76381a49093121c62c84b31d0212c2407c4cb07851f7626084a286fb1e4c3e6421598ce16b4207413986aa0c6c407816e80cf14ec2f285dd042a126c09c856914720df40c7818d12721f740c7819300ce10f4209818d049e305c6148c0b178e186451d800101261124202884910b613b42524a3b831e093c5e3818d0292000c188800d1d6a2fca49cc0cd1ea11f760c9818f00ca063c0c6893903f2083c51d8149019a1f7251dc939041e07e41888329181a0e8c1ce83a7072a2f7c7c4828917751f766068c1117be1f745db49398bde17942208938947304e47c549af9dca216209cc139080e24e45b5824f0272112410a853b1dbe13b45e349398326063c03347dd89820a2462645078542069209cc1391845086e1888272827f064c0c683a7072a025c049800d046d04e62068413042a126c2f585dd0326063c1ca853b0bee086c02381ff171e30ec5b78507027e17e42fa874b0fba13bc25288591d061e6c73e89af005a17bc1d3867b09de28e40c9818f0c8a313c5ff8a41057e2a2c4578249127204e44ef4a39831a064458c8a3901ce26aa4d7c18d03222c6c51d80e7135d1f765e78bd31f261f7209fc3a3072a04fa5b7c5f7042a126c2f585dd031a06445b785f718760e541d18b93031a063c29d85f50ace05241888c41072e30ba5c9c0c90bf20b825b7c5030225086e10a8193031a14ec5b58eef012e024c10f800d04352dae5d58b968437002c7c9839507460b9c24d85eb0bba140c5e184a510b23a0c73e8b6b180a2e8c5eb821b03612dae0c9819107962dbc5b58019003623ca5b7c19314822e4c5b7821b003224e25e1c49b0bd61774281839507460b9c0c98f93094a2164741879b1cfa06b45c98bc316de086c1e58939002e03d27c9c4eb09da2f5a7c8c67b0c252eae0208baa8437064c0c6818f0322086a7c7c4ed057222ea75ac4ed05723ad210dc9670092086a777c193031a3bba7c6c701098a0a4c3474215842a158c60e4215842a3e2e60b804517553e264528272842b08540c9818f00ce0df210ac2151e8e307261ac28904e52dd63658698842b08541becb970086305a10ac00d000a2dd410a843d18210856000818f031a05240c9806506fa0852423c61f108d08562f785e5088207e4209818d031e0e741d38395183a305c10a8c29187a18641958c411e1e30d42698f8785421a72787c70111192dd62098193031e17bc2f283af0882110c03281f9041e3c3c3e78223076a0f545ba4f0f87460e741d3839517be3c3c52d8b7486c716a41b1816e9f0b0d4c1c64f839d1a3a741db80d703350c7e18f86f884b7123412d4f81841e069a7bfc3d518313df60b98683018e3dee0a485878b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x6140c480eea19b17e472150cb8bee37426b1c6e109823d4c42d912b1d42187c88e47e78bea3892371c74f0ea21ba2370d08d0dc641fc6b187e70dc243262fe8d268dc30ae46a28d1f21961b8485347e7a0fe1f9c8664d638bf617fc3718d271a82347c30d90a68dc71b8c84646e78f423bac86446e3a0fe1b9c2fe84ed0bfe433430d8d63057a1b8a866c4ed07fe17cc41b8ebf20361294224853b0822355c6ad82bd218d1b9e86686e71a4d44ce1e790108dcf13b415c86e70bf63514371c6e110b2217c3af87fd0d5a1b8c13a46e7a2621b9a866cd27219a44c62fb8d3ca19b1b9c3f3c61b1a811b9e8668d448dc313bc25286e70dc21f9c13a512f89d61282896c53b1d4d44ae276888718a226ba894c82d10be3f1a893c5ff1a8944962fd8d44a2471b2c34b511fa23e34f2890c1e91f59447e2fc8d26a23b38942fa90e0a23717e46be5119889243f288bc4ed0a86113476f439f889a0e7a88ac7110c7540fe74e903ea227104c32043e39d4e10c410783e2a2230994061510f8b6a1d0a886c71117561be474f910b87261d62884c61d1b01441e30e8e0aa20b187c6c346998e221a62881cf811f5a3aa614281c31d5144060638d84a1ab0ddc3a546998d3a1a647f390d4a1ff0af427788b8a18f186c8634d65818e3592858c71121622eaa87ec4c1081a1044209853b1d9543ee388869ca1f30aec75850f7808232d287ac0c71af93b2e76587dca1e7031c6bf50cb8572432a878c11d01e943be75f8b9ea1db076c0d150eb9bb6186c6ea50e98c36328a873c76304e11f4e3c687d2a1cb38ec30d8e34a1c7388c30f8e3aa1c338bc30d8e28a1bf17b472650dd83863eb286dc4bf1d75436630d8d86a1af360430e9080a1ab14bc26d437d86fa066a869c4c11d79434671180d11c05433e00090468f9b1f3482a50cd89de0aec75787b10be63a845fb87a11dd63afc2f482871516290425286ad0b3a01e43728138a197216442f8e7d0ffa06bc5888b2a9b23031c0668d90a1932a2c03c8a40a18f3a842f48eb4a18b031c6b650c3808a33926eec0cd1bb943060638d66a17f031c6c050bd8c2e394a85dcf0702e2016447150b98d961a6a62bc15f18ad35260668d48a16f03347074e65819a399285ac0cd1cbd39860668e60a1671a6c34c871309b53c661468f18988b31140d750a79d72429a858c6f7215f0dac3a550ad8b1e111a855c04519ed42a615281a6a14f0ae45fb8b11035d42961848e7aa14718647174d13819a344a6c5c0cd1b1542866e780cb1ad9427e19d82aaa13b0a345fb443f886e10fa84dc11d01c1426684a8e26a0f3186483c50978ace3a9a7e0cfc10075425630e8e46a12718742f950918ace103a235c61b08d5423e30c8d38944f289c207508d819a34d2845c4ef11153f1e1dc8fc70945422630a8dd4a10f0af475a50858986128a6c5c0c71b1536360638d8c988713b462143ff89da17cc41b8ebf20360ffc25250839a22032c69d5081818e35e283fc0c71a2141f66c180cb1c6d41ee6bb80cb1c2941e630a8e28a0ef13044455075897e222a6ccc0cf018e3662839c1870312036a497cec7125e0492838c837202141be25f84c51a7541b61448d3883ef07f40fb4aef88922bba835c0cf1a7541a60648d768feb03340638d748ec71e343fa46eb8c2e1d8c3754d5d89823572833c7ad11ad41962618f52a0c707443f288a2a0c30a2c1448d42a0bf374c0fe8cb8a0bb0334702505b8a5a14c461b4b999732415282cc4b52039415e2b38410a0ab0a240cd505385120ae4828c1c9209f2e640cd504d8a761f163e2868ea09313ac8245031a0623862825c4ed106e3afc7ec901aa0932cac7eec7f71fba1fea823c0b1006d411671e86151c7d410e0588064a08311244d74d5d897e3572689c0c71a2540fe142819aa07b03c407b82ed024d40ee41c885f1fb540e615d824c9dbb13b476e9010a06f046c07050359c1240ce30a8e0a8c4f12fc145862697172e2c77350318c2a386a1bec37d01c140be14680e0a05b0f7c1df48c391862efa762c3d51d8940ae1ea84bf202540a61ea90278982404a7dfc0b100023efa812c3d507913efe61b8fbf0075408e2ea85e108cd40868068036a03f1854719501d87aa3f5a80dc4ed079940666c086151afd26be27689af1ea5405e25f84c11a8540562248fd69d7b17cc75e8ebaa0270edc7b4901189da0f2a807c4c119a53f767418fdca01b04bc09985350075402e29284da887f10fc1d65009882626f2803c619104524de032893700d5401630e8a469fa73f4c67a442f868a0d0c217839b068a0d0c0618064a007149427150018386066a764cf5307aa3b227ffccf50c3233ea375c7010dd51f2e0ce863310c21f2a596c36d15d518c616c8f568c4f18c459686269d673acc25043e3828201aa0efc7590df102f60ef80bd07c600ea217c06b09260192212c425085d3ff667a8ffb8c3a33f273fc411176e39fa7fcc5d50bae138a7fbc5e10bce138a7fac0091e8d3fce180813297df12bc259858109c51f365f787cc86c70d8c02c88c08423084410482ae91b7236c3474ff18c32208c4634fef85aa05a27f6c0d104fd3fae1ea83b69fd313ac44543fb8be6088c75d83fb07713f9e2c08589081d3f9620a84049fc70a2c5954fe18eee20bc1e544f989f212ba7efcb8f1d4e112429d8ede9fbb) (ReplayFast.packedGroup 6 0x25a60658ec281b70acc01380db18111b6e0138c0905660a1406dcbb50312061c87380da8c570d140b04027976a0acc013828520e61e3c3cd8189030a04140778bc483070d1478a40f39d0e2ea2013c2e901a206240c3818b030a223c61f80f30306051c4ae88f9004e000a0c1c189030e060c0c581850d0a37dc634862b0a4a23944ae86db021a16dc2c580b9075903ce5da82e90eca2f140c481850566050c3428df709ca12d407987990f1a3112268c4d109611b6e0c4818712d225b436d896ea28f0d7c0b751458ce63a9281cc4eb2071450e2ff85089ee3034425990031bed39fe16781c09bef03442584deb9fce39fa6f2c29905923fb2694cf71180a044a0cbc0c9032d305e5758c1705d12c965928de51bd6130c6944b259bee2c946964df7898a13046fb5141819a052489fc36f050544ee197913aa27b00340e04807900e238a89dc2f10e9944e600782d503813e0e13480c0947328e414040238eee07247c18022a257000482584aea23709c43fb8e831f6d446634e86970a660c2436a51038ce243f631f863b21a70d2c2c58724a18b134c25744e189c2103a73fc5251cfd402e2c084a7201542d62c085250b560eb2825d04b0785425620a8dd2a11b2edc7a18410a0ef0a24693476b8ed6109c2e08410a0970f143b584b0a00f04547b885310b760eb2441d0071105188e31183b4a07b386c1128dcaa04f07f40ce5001844a382a7e3c04119e139867308caa8487090c276903b1dd61ff45854fa38e023cfa046c08d02a1090e12184ed1f46190c7e3903b05721e8477587fd01ea03dc89a81b1035e09c417b835f00f20914143822907522eb43a64fc79f460ae4276824d08c640ec87e87a11dd603dc0d88163043e02640028c78848713b415c822720761e8477587fd01ea03dc89a81b1035e09c413a82f702c60d7c1228311065e2f8440d8151048614ec0e98edd87aa3b727d1c4ed0572089c1268fa31f8d09361ea81c904993f1e7e384ed057240ec3d08eeb01ee06c403c8cfc9f8f13b415c87e320761ff4138828919a53e8e27682b90006001481d87fd04e20a2463c4879831621e243ec75510f901563aa805497a30e845e840fd8ea203f2765c619212902f600480bc9d6711dc7d14c37800a30da754c0b1000a00ea740c04119fd39be64c8e678bee3282732c4c118f139860208cd29be3069c75481a29b231c4437b4d8d8c2a33ea689c2b92205243e0f481a4910f243c42b4227844e37c2406c4eb2009089e113825d89822032113c22704ba4202406c88707f51286388864084bb0974113880d1b2213ac68984c10942216474191190799203612e82270bee03346c6425d84ba089c2fc90f484bb089c862825d1be2130411387d121ea1b862fb910084bb203411390c10dc217fc6f884c1044e0004144912921fa3b4c3fe9055033a09c413985f90bfa434c0e181f905660c4485f81c10c2a2e2412e90f30dfa101c31f480d901a089c862480d844e43046f884c10dc2089c36c8289225243f462487971da61ff422480e301c24154138827317620ccc17b82b709ce0c6c092857b101937c6113907e9bbb17dc6c24d63a23635b26afd01521f934ae71685f71c4931c631d86570ded302e87e844909823a02586c5ff1c59289e6e888bb8bee3762457c5f51a7921be41a88390ff2217e7758b0c84df0aec7578bf71dee39f413747d189d6358a326cd410c2a34fa325c413144d0d8e37f8362897717dc6a244b7a26235121c0c85f105a12fc7e3436383f21902113c4ed044e0d8c2608f5310b239f425b89af070222bc1fe90b50bee39942fa85f91cc237743268a40896f0d8c260912a86c74234113c4ed0702302c6ab82270982409c4d78f5322560f4c42c885f18e21e6c3af87fd09760af445d8362844f0e046ab8c0b09da1b841138d5b057a1f441c08d57044e192c69585f910dd089e3258c0b09da1b8436c912b209612fc25b87fb1162357c15e8b410d5a1aac138835705ea1b2419782269abf357c2fc8d328c970e046ab8c0b09da1b8415c864b1be21f4625a84bf0fa1355e20084031d591f466ad8d531ab217d43e88e671aad37c64d784011a71192e15c8c0b070213b482587db116206c46a28d3d0d5a17d43258d4098170e0427685f70bfe44c426088af22560ff46388dee90df0e044d784011aa50e06276907707010d8e15e86ad0d5609c407b82f500f60d8c36444bb9be217e4737438189da1b8436c83ff11163a842f984bb096e1e7442d88371816129480d90110b3211d41ea854710de21a43d68059103a40f41c0807b02dd39c614290009ccf18543888d549be717e471247d18d3a1a5c14286c104e21f443554d639ac6128442c885f1cfa1ff41378b2a910f13044434d4990120c6a443c40307fa3b2a370c0c70dc2361c3708df31a92130406684ed110e222c89583fd1ccd37ce75984c11ea6216c63889af0dc23a8489584011be617e47384227844e0c6a759c6e11a8d2c2e15c8b0a988b061c759426f850a09bc6224eb3831203726b1c4eb1d663a8a370d1391ac61b842608fcf210144e60638d630dc2434c30d90bf0bea35f2638c4c11ea6217c3fe88591cfa1e6c74184ed00020ae41e581b1035e03d413880f7135e0f3c1ea821f00fa070c08d82850512058c224803d034a02646385137834a069c0eb820aa26b)) (q (ReplayFast.packedGroup 6 0x1d4c0768a8d00e6247c01780c1148a011c17c81590f66020c3dc8f25071a2fcc3638245152a1a843518a8717122a8a039c75300de2a3c1aa8185065a01cc2418a8710663c140ac809f0f4e0be411a8a44977b11ec4198f0502b2011c02b89858182247a069c0d31306035454b40d381b2034c4c24b7185c22dc41734abd830a11e403a85a707e129561b48180941303e4590497d892607fa4bdc537061a1b4a4b8c6a90e65039e4b880e712fa03b44bd40e781ce03a452a4971942225c40758a088e1f06242918850852f1d5414b46b18d6216d438747ab890a1eaa55dc0e902491c3e5ff8e7a8ae315c43874ab7844a340a2f7cc67178617bc5184ab589960eb2558c5ef081d2abe2158966955b07bc5814aab857e13d407a4a8b89a62a2a418c83102e12aa60b9810e95130ae415d8d1a943f35cc2758d6e943b0f540114a19887a0f123eac19d0faa0eda2a7c54f081d24ae8378e15098634da494d0171c39249e6ac82891cc5249632187349037213c40d49238b3211cc1c4492181861d5e3ab8089011628623abca1d010e2a22278c2491f090bce28785e70312139417980d301aa2a6c54b8a91153a165c29787550ba620fc54f87b90f5a3c9417d81591f66011c49184f502490bce28785e709e20bcc00987571576249c3aa80c3018a011c43a85a30b3e287c0448ab48eaf004c28785e70312165c49287570ba6011c3dc80c507562aa449049258eaa2af42978ab7093a2ef4067814e85e7143c0c489250b2e0bcc2e9838701410bce3dc87ad0756049c1798a8e924b143c54d82f301411eae12a80ac89e3143c0c4875305f6249409387ab0af622fc41f8597155a13c47d949258ea61b04272850f0bce004c491804710ea1d5c2d1859f143e249c55a80890185248e0c48013018a249449189270ae6165c494875310663c140ab80d31522005c48f49299562005c4954927955a005c493492392522abc24289229253005c2408928924b2aac00b892482230c1c097406782220464298806698ab002c0b98110831b002c0c64c4182960cfc1954c238b6216dc3424c1183623bd407b4be38c362f8a4abc7f710b2255a4b9c4eb0fee1fec7418ebf12e52fa62438bd387b20f025e7c4d316f924761e08435123917b62f690a321bd2f1e2278bb096fb2df4257496d86760aba01cc03912d92df601c904a96d700e47904adb807237aa560c03921192a2e01c912a89c300e42704a41807242d23b5c0390ed528d601c9006945f00e489b443f807210fa4efc0391fa9109601c8424842300e4108499180722f3a105c039041525d601c8f6c909300e4424433d80720cf24b3c0391e4500a601c8028923b00e451a482180722b6a36fc0391239170601c85c08d8b00e4362463780721b7a2f7c039145d17ae01c8f428bcb00e441043ad80720eb2157c039055d17761318f00874f2a2c5f48a40872b0b6414141ff80c22f4a0c9c1a3034a0f041e186370c2617dc297869306121b4a0c7c20704ce068a0c6c1730ee204fe0888067860204da01ccc23031e00e40c981ff16d606340c78067029600040c983a7072a024c048813f08c63bba1d1c96713bd0e765c486f685c741e484c419183de406a01ccc41073a45ac6088bc718aa17ac2ee83a30bde0e542f28001044e14144ba85f700720b8c1f48b7d07aa06424bac39d22d6264460845e592ea0e7660885e50bde0e745608442a2df18542f9516d8c2e17ca1cec39d212204fa1cec39d188306340c780cd00ce052a1cec39d072a0cac0338c40958b128c1e484b5158945ae067916a92e725cc5814975831a063c4ba814aa2d706340c78563029545a62728fc4978f31545e341ff83fe04fa01cc1930071459674e8bbe9e9f3d3c0d74f6389823d8a774c1c903353b9677481ae9d572934537807f14293156033818d031e45924bac56712e9222644487f68f9b0a243e64b059dca1fda518c429078128b60078002919b13944664991844e31524bac18d031e0e741ca8eaa832306340c88a2d132225d4076899e945b28c458280e9145928c607580e71461459e2f48ea0a2cb031c0a5413f827e17d4611413f8bba17bc09f4039832200e430680368ed33d142628768a2c7115c1e64f8b8bea11b261ec01b11e130763048696958306340c78ac100ce30f462085eb0bba06341ce85ef072a3e2a560cac1183a000a560c0010bd617740c685ef00ce2b0260ec22718393e2e19580cd158104fe233813f1f15251e4a386c6a2c3162426e515f83ae0a640d2515d8bf2326289fc0d106d244fa56fcadf0501456e3c6909a8db7078c36d5159a29e04ca8abce85079545562d786848a971c8c394854b0b1637da8a9c50b17dd195622b86549e771c8c79d84d10e4d45462fc8db2a29f14ac29884aea29b373c8a5c5f91c610f9e1e283e6a29309940624f218a4a162c1d645c58b4a1d3c12a86451e410fd61e084da87130fd42b7883310d6151a1bfc5d107120dfc2e288df8c8a237a460c7e5118144ce14082dea1cf098410941418282000a7c1c49d0a892e161b282e6947312647c14027804e25be0828bc492db0a8451c479984be2e1236dc2610345009e0138c1b05662ed489a87990f3a1e3441a8c45096a130460780dba2660f0a013c2b3004e302436d80db12d22f145da828917ba1c1c0d28bf1038644d43ce87d9035d) (ReplayFast.packedGroup 6 0x5540758a9d151a18447ba81f51e022a1c0d4864306a6091c115402b869a0d2c1a389d1030e0d04547832d073600d44c1802b0a1e14cc29385c7153e2a643a982fb0142004c06280c3008e056c3d980830f7215ec1c18a1b010e02245438a9506a613c42cf838d153a174c1228473148a2a4c30886351651028617d80a080570d1c1a58035130600c41a689d106820cb41cd83ad00561c34062806f002600cc52282f703da05ac06941ed93a202840ab85170f5e2a64400847e82d70d2c1a3839b005603140198a4500261c340028031075a00d44c18341069a0e641c781ed05d20fa427183bb0ec22a4c36b8a9f0ea6148c263821502d611cc23e8a95153a119432e416b948a0bdc037859513a2061c40e85d310021eb423f812515320394075816b1519131e24d8595069a0d2c1a389d1030e0e6c3908f2f0db2155c54e8a9b08fa2c221f4c34705ee00c41d68595069a0d2c4e8818707361a0438e869109a62a7c22387530a462a4c36488bf10a211cc23e8a95153a119433d41ed85ee00c41d6859506960d1c1cd84db1e6a0eec3b086810e3a1a445498f2f153e2a743a9852308fa1c3c617402b80620d1c1a5803513060d344e8832d008e0fa4009802b0066291417b81ed152e000c0678beb00d50fa601a839b018600c41d6806f008e16541a3834b13060d344e88341151e0cb40358815152e034c28e815b0f5e1ecc400886308fe2a641f483af087a13242638681093a1c8454d86ef0b622a8c50d835702dd11fe2ca8a8f0b6e286c04fc35502dd00d61cc8535013d00c61a6834b068e27441cc832d0736177c2c7871b0b16161454985470f661ed4782857b0ede00c404f89d1152e260c01a806b018900d600980330aea2912018c9d1152600c454d8a97030e01b448f805708fe00d44c18cb3171a1474419853f0a8232c45ec8cae806b04dc0098035015e0944522403181a604dc5c180130062291448f805708fe0944057454782b2055c02b80d3123e027e01881368103022c1a5834701b2020454a8341151e0d541a689d1030e0cb43de87c31e0a23840ac81571712151c54885c7075a163c2c58a93152e015c04f891e8b8f14b429a80d28a8f0cb4045834b068e0d344e887bd1e0a0564023805901b2020454a8753030e0e6c28f85d3090611ec240891f15262a74060858f0c6a19ec231844481170d2c1a380d901022a541a08a8f06aa0d344e88753030e0cb41cd856b0b8e15e42b98a97153616b452083ad153214c42968983152203a417d816d0f7e20042bd874d1576004c00b801b123e2914061808b150e09245c98a9c81b30d2c1a08347151e0d541a689d1071e176406c857d0ae62a4c54d84930922121c48f8a9d152a01d40b787c1108a2704321864515461bbc3a440d988e20d2c1a08347069a27443a98187073208d42a38801103a147c28a852315222a644c1848f052a0364549454788e2178454783550ea6061c0b785471e0a20cc28f851515222a642e08497152a01d448f4547951e0d540b7832d0082056211ac753030e0cb454b851b1066174c782805902ae01cc069408186960d041a38a8f06aa0d344e88753030e0cb41cd80811532261411a87af1e0a2364400886902de01bc03a891f0186004c2a38a970a36059c419898308ea00c4548454786960d041a38a8f06aa29045b58a9b0b6a2a8c229c6e50e6a114c2a34985868e0d2c0408a99069a27442bc8d590a4a2a5a11ac3470696020454c8341151e0d541a689d10ea6061c1cc832d02ae08d454b80d30a360a5403980e5013e2af448f4235868e0d2c0408a9906822a3c1aa834d13a21d4c1cc832d0b1629042928b6b153616d455182350a46260c14a80e509fa28e211ac34b06820d1c54786e506aa0d344e88187065a0e6c4c289230e6a2a4c3218645153a18d433d408186960d041a38a8f06aa0d344e88753030e0cb41cd85151bd61ef440080591e0a35cc0ac8bf3103a011c548847908ee11cc48f8a9d1526031411a86350b1e02026b9c34706960d344e88579152e35642968d729ab30d2c1a3834d13a215cc54d856b1ab20eb26f5c16f02da01bc03a80e9123e260c06180311ae70f1c5484985830e23744708f050f8621440ac816f08f2011c03789849ab30d2c1a08347151e0d542d585af15322a8c28a86a31ab23c2447087c302da039407680e9151a3fcc4c14d5986960d041a3834d13a21d4c0c3839b0c86191454e867b0c6a2a4c2be8473103a2ff4400807313052e262ca85b90b5a16cc5518a9b15321b943518732947305b43de8f0510021d4c0c3815909b628e440e851f0a462a444c183bb026e2a4c0188057123d28e623a847315220eec549497b8d221b4a06cc0e506960d041a38a8f06aa05b43de8f0500b220042f384710bc20d344e88187065a15f40ac8057123e126424b848d153a2a4454a875517e6207454c851f0a422a7c4c1869112f613fc26e409f865a1ef47828159008e0164400834b068e036425a80d307320e6c04f8133026e00c454885191712174c3aa8a9d049e28e25c4c34b068e0e6c238847b09022a4c54e82358b1e18d45948aa7088d027e2f385370a6a14ac0628a9f15222a640178753148a2fcc17c8a950e9a096c1228a8680e72a3c1aa818507320cb41cd816d02de03940378133025e318414a85e70a1e14d454f8a991522))) (q (q (ReplayFast.packedGroup 6 0x17dc2fc8b71151a1a9417786c700aa22fc792891f10a20a5c2d285a9150e1d5c11e416d8a1e061c294853703d903162fa834b068e00ac5488051153a12040188035069a27440c3832d018a2a7c0b68aa300b20eb428785290a6e14bc0f6ca9901a616840b7c5d30f72055a02cc03506960d1c0158a91069a27441a08a8f065a0e6c2c7858b0b0a2a4c54b8a9b0a3201620b6c38f0e921d2c38d86cd075903162fa834b068e00c41c7809f18762a8a04fc34b068e00ac548851f006200d41a689d106822a3c196839b013e0eb42c785851526016454d409f86960d1c0aa8a9706822a3c1ab802b1522147c0288a9d090200d41a689d1030e0cb41cd85df02b62a64295898301a603142d285a9152a286c04f8a8d0d4a05ae7638167916e3c140ab40c585f6061c41f8a6710ea15ec12a8047024e247c00980c482b71684351885111c222fc39986c30db21a04390415586960d1c0158a9100a22a7424080310b162dac1d68a990a6216843518bfd1305020e321834b068e00ac5488051153a12040188035069a27441a08a8f07320cb41cd83ad0b1e162c5498a970762146402c8aa30cc22a1c7d588a10106204c1d583d701a6004c09b4135952e143c54789d115362a4454e8481030e260c06982f307562a643da8f050a5221144198a9f13823eac2ce8167123e004c490412386960d1c0158a9100a22a742408031069a27441a0832d07362dac54c853105e6260a052ca970a3212040c3859910a2174c45087b90fde27041d58159148a247c0698047005e4522028c03106960d1c0288aa30cae0292053c101052902961cd838f0e921c6433d405187360d2c1a380511526028631a8c2880a300c409183ad014a0d2c1a380a1153e00ac548834d13a20cb420980510b5216942d08a1b152a2a645b5852b152e260c06983b1013e2a3435283bd1a9d027e0868089123e005c0b3405186960d1c0158a9108f600c409183ad06822a3c1ab80a1153e147c01a834d13a2061c19685d3103a1ee446c80510c863c1c3518a9916d614ac069815680a3027c1a6834b068e27440c38031006a00ac54880a1153e147c23d881d11b2104c09183ad06822a3c1ab839b0cf618840288f070d46029a028c34b068e0d344e88187006a00ac548851f08f62104427872d17fa260c2988a9700a2107a04fc34d06960d1c4e88187006200d40158a9101422a7c28f847b103a23642098123075a0d04547835707361ccc39a86a30c862a6433d8b6b0a561c6454b80d3077a0ec46a8405988f6061c37289230b362ef454a85d300de1ee402c809f02b2286c02b8089123d048e1a58341068e2a3c1ab802b1522028454f851f006a0d344e881870736163c38f8585152619ec54d847b0c861b942cd89da814b17dc05240a795322dac2958a97077a034c1d88d4c814b0e6c7ca40a187320e6c301867d1e5e1c742fd86d081031b3c1d64035868e0d2c3aa874f0ea62a745518a9f0c060e6c32b867c80630d2c1a3802b15220d344e88341151e0cb41cd80311526020401a874f154616f42d7814c8103175c2ea834b068e0e6428c851f0a26148454b8a9f1532260c348897b0dae140427d81350ec2136201ac47b0b2a061c5de85d300de016404f8a1b0b6216f42dd8a9b15462a54372838880630d1c1a58341151e0d344e885d70b2a17540158a91030e0cb41cd8031123e00d450d83550102238c05080a50ba611d42408a95153a17ac2d6863515462a6c33d86e5124902961a3834b07361d543a98a9d153e18d43018f2e8143175c2ca834b06820d1c54783990a32147c2898a97153e2a644bd85ab0b6a1a8454d8aa30dca1cca040c32d07361ee402c8159013e011c03780c0806b061c0504031868e0d2c1a08a8f069a27440158a91030e0e641968483006200d44c185210102286c050c5b10b7a16ec2db8a9b15462a5454c86e50e9e0d5c5f98811063502062eb85950baa0d540408075152a17ac2d98aa315321d3c0748bcc810305bc3e088010ede20741c580ac806b0d341a5834713a20d04547802b15220e6401884830b2a061c1cd80a1143601cc01a87c101021dbc54f87ab015a2a7412886350c1e2912050c5d70b2a16c42de85b718d62a6c5518a99151a1b943a783570a2622544b840358906175c2ca85d5030e01d40398a95100217ac2d98aa315321d3c289881c8063175c0098017026e260a015c32d068e0d2c1a0834d13a200c4015891f006a0284024815881432a3c1d685950f5e236440088690142029450d835500ea05b454a85c10bd616b454c8aa315361b9439984ef0a8902962ca85b10b7a16ec54d8aa3152a0d5c22940a18f5e21a440088d90f722a3c4e88595030e11fc54c809f143616c42de85bb15362a8c54a874f06ae1b9439984790a8a13a42e94035868e0d2c015891f00620d344e8832d07360e3c2eb850f0a66149c29a85c7153e2a644c182fb014201bc01a876d024e011c02b87a915261dbc3d58a9d0c6a3cbc1ee84468143055c3d9857b02460e0c0728181143500d61a3834b0a6a260c2998a9f05f61d4c2938a99069a27442e3850f030e0d045478399065a0e6c0378035014a029c0ab87b301063c142bd838d10660e0c1a9859f14362a1c0478a94806b14d44c18015148a004c2998a9f05f6149c54c85c70a1e056c3d787b30f6a0ea42bd876f0246) (ReplayFast.packedGroup 6 0xcb41cc89d100aa2a5c2bc85e708e2061c069813300a22a7424a848b09222a441df8a95152601b41d8808300ae2e6c01a85d280a3034c1cc85e7026e004c099838f065a015454b857908e2061c3aa805900ae2a4c247848715222a54041881d100201cc50d810100a1020e2cf85a71532040450d405984aa2a5c2bc8471015e1e14782815880ab2a5c2bc85e70a32146c2888a91153e2a642478489092e12543588a93152a247c54e8aa30c8a151c3da8845138100c601585e706960d1c1cc8031153a12542488a9100aa147c2908a9f13061a444bd8c5f022d01561a6834b068e27440158031153a1244549857d0932247c02b848b152a125454885e70bc20cb401a885300aa0ebc09d83c715362a6425383f480ab0cb41a3834b069a2744015847100622a7424c891f09222a4c02b857d0bce1254548803509162a542f081871fee136c3488a9f0ea6174c5f985991532129c54d40358f720562018c02b06960d1c01a848f090e2a4454a803100a30f1c54c403186960d1c0188a9b005600d42438a950b32123c5488493123e0d344e885730eaa179c2ec84710bc2061c1c78055153e147c428881d114221a44e086430c8a2a8c3a486d90e2a014202ac34b06820d1c547834d13a200c454d8055075600ac01a8487152a1664249891f0ae61d542f384710bc2061c1cc832d071e1a444bd86b109ba1a8455184a909fe0d5c32291590b8a3cf4090898280ab0d2c1a38031153600ac01a8487152a16642478a91069a27442b987550bce11c40c38341151e0e641c787af1e0a2364419851f153e25ec35886a11ea22a8a01ac34b068e0d344e88031153615cc0158471065a0e3c54980350b2e16642ce8a99152a286c2468489123e2a4402b825502b230cc3da806f0ede1d9c0578017130500d61a5834715260d344e88031153615cc3aa802b08e2061c1968055153e036450d8035123e015c02c81591e522a6201ac38f068e0d2c1a689d1005617643aa8031153600d45518187092e12345488a950a3e248c36c8f9880b31d540c3805702b230cc782806f10662e8c291898280ab00ac2f383990d221b5c2f385e117a6138a01ac34b06820d1c547834d13a200c454d85730056179c2f0839906ae1b942cd8035153e1a444bd86a10e66237443580518a8a126c26e40358b360d2c1a08347151e1b941ab834d13a215cc3aa802b08e2061c1cc80d9143600d447088510e1e14544c180a7153100d639987350d461a94322864715322a3454a8a87011e0432018c02b0bce17841a6834b068e27441a08a8f00622a7c01a86d90e321c543778aa306ae0154549857d00a22a6425384dc80ab11c42498487123e2a5412a85a511bd00d61a5834700622a7c01580350926247c12a8487152a1764238834d13a2061c1a08a8f07320cb41c78f9915460d5c2d2864501b23c0c50d82ef05f20bec5468a45130603fc0dd8a09226500d61a58347006200ac2ec834d13a20e3c549857d006a01547cc8aa3094e00ac2f385d90a060d2c1a385fb06822a3c1ab8031153e00ac238834d13a2061c196839b071e17fc35e8237151a2a1c177864704923c0a02ac71d06960d1c54f802b0bb20e3c54c80511f322a8a028c5150eaa00ac23885e1069a0d2c1a389d1030e0d04547835702b500d61a586650056178431f8720806300ac2f38399006900ae1a3834b069a27441cc802b0af22a5c0188a9f0a5e00d63488fa112f500c61a58341068e00c4551834d13a200ac2b98a9b0af22a5c520857d1526172c2df856b065a0e6c1c7808b143616c41d6852d0a62260c01a80a1153900d617d8a9115321a8c54783571f66313445a82550492236448f8a871e0e021c7b3403180560e3c1a58347069a27442b98a9b0b5e1bbc7cc402b869a0d2c1a389d106822a3c196838f00562a44018803500a22a7402a8aa300b20eb438d858b0b0a1d2454d86430106029454a405986960d1c02a8aa300562a440288a9d090200c41a689d106820cb41cd838f00b214a429b8a9913060bcc3778f9280b30d2c1a38059152e143c02a8aa300562a440288a9d090200c401a834d13a2061c1c78a9f013e21442e9881d117e22843dc8869018a2a6409187490e8e190c350866d070a1b1a091c34b068e1b643778f83153503161a6834b068e27441a08a8f065a0e3c295898301a60eac06286ef1535027e1a5834700aa2a8c018838f013e190c3a4874b0dde2a6c2cb86b71531027e1a583470056014454f805900aa2a8c0188035069a27441a0832d07360e3c04f8a990a56260c06980c50dde2a6c2cc8134818b1d1c350816a813f0d2c1a3838f0b2e168c54d8a1b0dde3e7c58c405986960d1c02a8aa300562a440288a9d090200c41c78b6b0a5e048c2988a99153e1bbc4c187490e8e190c3508c2517fa09242cf8a870cc22a5202ac34b068e00c402c83ad00aa14bc0aa8a9e80ab00c402c83ad0a1e01541a5834700562a440288a9d090200d41a689d106820cb40b68a9f013e188438c80c50b422a64295898301a6358439787311d8e22f433340c58c42061c1cd838f10a208d443c88a1123e199c43286430c8a2a1c3ab823a80ab0d2c1a3802b1522014454e8481006200d41a689d1030e0d041cc832d07360e3c2fa80c50c421c6438f8749075a2a8c28780550a5e05b202aca8f06ae2a4454e8481153e)) (q (ReplayFast.packedGroup 6 0x30e272802f07d2303a04ac0cf0ac612c202dc83d182900be0128c1b005e016c0028ba9008201145ca8c1500bf158c091405b804a3d1c60d402f96e6009460d8189030e062c01784b5176a03743c787930f2a1de400f83cf00b62e540208043175230542b18f0f178630b440b8c2680b7316c7b78c27182a18642f9402f804a306c0178bc501962df2017c189030a0f0c1e7802f22ae03c2017c02518361394013c0cf095d00960c48027178a00940c280f10f3a20d480883cf0f3621641df8c0f13e23d4a013c0c7077e303c001800b175200bc25a8026805f00941df8c0f175201140208c15172a17bc2158c27212230fc30b888a804f01140208c151da22e52012c4eb187217fc5da818917e2009c5b9802517ba07240c5801d0ef61e4c2758c3909da2f141f69072804f13b44b74025804a13b45e284e5077e303c0c4818703160f0c1e084b500be001c5da80950692016c0d28027078e23f40178960804f009c1a480070b1206240c3818b030a030c47288f911fe03e42438a348187009c1a48189030e00bc03084930226258c044878280b707e42098189030e062c142819f01be00ec3c880610f02016c5ca4095963a308202fc025077e303c1e183c10b122fc42768bc509ca06240c58b73059a0fe40d181a7050a301408980c3176a18ac04a8f6f086a017c0bb83c70ee211a447740c38312061c0c588e512c2124c13283c7018602244b143f9877e303c1e183c10b1213b45e284e50312061c0c5818512fa0fe447288f911fa0f1c61088ff17d216ec29883ac87f3018c3b88b9500822ea2166c4eb187213b45e282b305b20b741668c091be2082c5ca8041049e2ea21fac7f9158d00961df8c0f004a0f8461043ed850a0a247d28c08804b0f3c5f883bf181e0fb401283dd18410fb65b981c303922f740d28285176a02560c4818b20e6007c3bc878e804b0f3c0c48b73031600943be87db09d630e42768bc5012a002c5d48ba70bf630b204ac3cf03122dcc0c580250eee20bc1e484490efa1f6c0d6821f09d630e42fb85fb07de30b424b8457012a2ea21f4c18903160f547f0801e877f2ed426083bf0f2620a41dc8413077e1e3442b879709821ec425183f90a76103c60a43bf898231121ddcef304310eae275878b079a2ec43438b6884072e4481240318a3e00c44608202875310c4320438d857a446a1c5c4930c7d0e266f2820a870f034401c4385971e10c41078f4108c60fb431f43838f762bbc3b8437b855e082c1adc1e303450d5e15d87e286ab0b9c0ea82ae836706cc0db81a284fb1fcc1e641b386ea457c12b82af12ea082c40f802904fa06cc779434d853200a21a0c173018e0d0415786df15910d0611780b309e50cfe30d85f2867b0f0c2214335855e25d477f81a6865b16b424383ac85f70d940d381a505fe0cf217cc3e100790bd62fa8e3c85e726441dd855b081d0aa62fc8e3c852f09c43b1909a852b069c0d182850386426c50b8eda81f700b407d8b4084ef158c2158421084e132c1d68247049316ec41e424782a2052c19f8590847b158c27042358c121d6a115c4191dcd07b624683ac83773a9c5c785ad086228c47d483c50a5a3cb41d6417184ee2ba209ac135035905be4648f691dcd05b60a58a55029d05ae5ac83b682cf187c72b415b87360e84154415987aa07243114157882642420aac83704460f2462883b482771a3409bc85d110104d603b8020824f158425841238856103a090c68515b637da08bc5a112e103fe13382ff055d0366082818081a706242bc80d5066903163ba801920c502be2d4807f0c9e42ea053ceb300fe0d7c41840a5864a1bf41b88282814315fc19c8158813f0d6c2d38170802f005c17685210249022e26783c4810f0724041c2bb173100e601c8afe80e72e1c1c3838b00db1434093405986723e6a02bc5a508ea214202ac1870afe2e84334405184ce1844780403587ba0f0a018c2f50d9100ae1a58347069a0e64196838f13a2061c01584710bce00c454b857900aa00d448f8499092e12342498a9d15222a545498755076201440698133026e020c009870480a30d2c1a3802b006a247c0188a9709322a743aa838f065a0e641a689d100aa15e4238818702de0d2c1a3802b006a247c2468a95092e2a441a689d100622a5c2bc85d907320cb41c785a50b3e16645518a9915361bbc3588c690e8e2a7c54686a105de059c7d94035806200ac1a3834b069a27441a08a8f07320cb41c7803500a2170c02c8a91091e122424a8a93152a2a7402b85a50b3e166412a8aa315322a6c37786b118d22a7c54682ef06a221c202cc38f065a0e641a6834706960d040158031006a01444e88a970af211c403681570f661ed4792884f00e62a5424380591526015c1d88045083501ce01585d9068e0d2c1cc838f0b4a167c2cc85a715462a6454d8a1b0dde1ac40868747153e2a3435082ef1f6501b61c7832d07320d341a3834b06822a3c0158031006a01442e185d908e227440c3806f00b22a542d2859f0b322a8c54c8a9b0dde1ac46348749153e2a3432182ef06a201b454e84910cb62a4c5438057048e21c2036c2551e050166243848b15262a7402b8c2b06f501464e8805513a22a5c2bc8471030e014454e875502dd014604d8a9713a212542488a91077e2a4c03683b100ae32b201ac09b071e) (q (ReplayFast.packedGroup 6 0x188434086d906320d240f98cda880f095438886970d9e18ec211842d075a0cce2ad841083e70e8c603851709e20ccc0f980d5044a292a18cccd9143e301a12ac7110c7643ec34b830904aa1b5488c84070632415c359450d84be3caa074c9f501d22d3a039c1890b3e196c5008af10af2035403b807281d315d4833866880db15e406a806d12862cdc59c8b2f15a628cc3a8835f01d22af2036c75500da24c449e890b08ee0d7c03f89410312167c07483f080db094c17b80151446121403644c991fa27b44f389eb13de13244f4431986520c62264c4850b3e1a2a18cc7110c7616ec87d8f870d2e09548528407061219d436a850f0bce177c88c830d0d021bec2b3831887af268c06a8b3483e70ccc0f9891114ca29845318a5f0afe19aa0f9c3d70992120c3a8805900aa234c42281f314f6167c53643d7922e244c2ee891a8667271c4e288fb1392272c4e6859f08ea062c32d4319869209b431183430c421b647ab837102e2179410882af0c8617f422190e704820b9c1d7803f01ca0ccc1eb818b0632271c4e289c9139618444e64319899202a419c80591196234c4048845063207cc06a897e8633297452583530631132653b8a7d14de2a042bc866a87af23ec47489151236035426443338a1a0f5c0c483330aee1d5430788ff11fa241c48089030b3e1aba307c0d5129a25244a8893f0b3e183a2bbc90501aa253a199c2f7002a04943d187a50f5220242e4884503e60ccc24489f5078e27fa244c66901aa2d4a199cb2715a60ccc4f643d78a0a0f5c24480191346267c4d0899b0aee19ae2cf887c8a0b23cc47288ef11da177447b43d787ae26ac4d9896b1352269c4d087510aee19a42cf85c90a090f5e242866b112e2284404881307ae26644c3896106670d4c1998318880f19d43888255223243ec34b83090daa18ec35886fb080e1acc32f8ae91ead1ace87d85bb06861c4434b83090786199c10782a68d6319d4388869721f60c2412a86d50bae0dac32f874a8ceb1c4434b90fb0612095436a91190cea18ea357c4750d1519d66c887110df243ec2dd86970612159c36f83c30412199a12ac71121f616ec1a18697061219d4157873d064e1be2062c25501891a8e3578a7314a6283c07686a28d5f1a9439988dd11c217243e1866d14fa296450a8eab14de03b404f46a594fe2a145388a83139e14443a8847700a91a8e53c8a0f149602bc534469f8e763642348cc7308ae323a33ac7110d2e19d435786f88d17144432d46758b76081c388869721f60d0c18486748d0f146402a467586520a9a336c5770e11196e3a885770cb5199e2ef85e708851986131867c8cbb0d0c1078211064a0a9a32dc8330b921c22282c18b0a26141232bc5d50b0642c2323c0ed014d188e1ba8028818b0bac0d580c481031c4413186df055e1bec37c873f0e821cf42a980810bce19d436a4081810219f2308c7510aee1c242cf84751741180e38886f9028e36422e9c5830b560eb22e5cd9117561d044b643a38f1223bc473807f11d503ae1d189b901da03ac4ae44c98aee13243ff87088a1b31f42868d1e8b87442c33e45bb8e2218f434b86030b861bec37c86af0b75170e19484a121f61c4434b863d0b860cec3018309054e172c79385d30ce61b7a307c47500a917762cf84750ea201522e9c583092219f41338fad0ace110a2e5c4a10b061c4431e84910b8f157c1d645c58cae1be22e1c3091b222eac1b5833b055e19dc33986af0daa175c85845bb8e2218f47988657221916c622b861b03de0f322cec28b03fa229474b459b958617ca2bec2d909fe0b5e7f686851f8a0b5c2fb8bd6853f0a6c14f82ae8ae715945c0888f06522cea2b5c28b11b63a5a1b1c4291e6628c2078c0f106c6155e6258f448a8f1d8455383e1163a243c0f48061007e0c1c59045459f5a0f8c34f8f408a833e9c4c883c48a6f20b476988251cfa06bc5d9819a8a6b09641b68f9c86170c2c097452b8aba28ea294c1e907c2064a290c7110e26111213ec27d0bb5147e27a82bf0fc5146e38883c10942177431d45158e2218f2286c1c91a5d13c62788d1a88a7114c68c8d950982366a229c4531a2e13146c94453898612fc68a42c38d520d7417680eb08a6201c16144538d52114a282c483106514064ee89f70d5227f2278c4eb1a2d13a619086f889c70a241498d8e89b31acc3788282815f0d7c05744c7848a00545b144a98b3e1684538430d8a6e0c3436a436186c20d741ac8a4e891b122461e893e8913006400a899c88ff072464c447d968a0682239c28b110221743454465925624a471b445386ba1cda20fc49904d230a220dc0cd00710fe62ec85e70a090fb62e083c087d3010c63643bf88420eb2179cbd51ede3b4424482f285af2bac35f85fb17bd0b3622b89ae84371cb4650419f89a612c20b5c215132211746334123906e424a07cd0e9193903ce26783ac81e3130c14988a881bf083c21b84a081bb0b5c7ab40c381c6054c10d814e80b745bc22b883a805f1174206401f81be009460d805b16e6030c0c4818b005e303c1ea801f0ef220940b5405b804a306c06780dd0892009460d805b008a03ca06ecbb501be03740788ba881bb009460d8041008a2e5460a89df0ac630fc7538c270c2e17cc41b8795079a311427280dc81e33a1c06fc025019e306a06ec4b50959) (ReplayFast.packedGroup 6 0x1bb43c3824504a224ca02ac0eb013d00661d1805700aa094400c88d30cda01644b2405785da25e44d98995135a263407685a7014d015628288f30a2223c200ac71121f61a5c1848255224617e42fa82e10c1218ec36780e701a616ec30580170686188434086d9005202bc054834901fa0054317836b0dea2ffc4ba82af0b2a2eec120827b0d8a318401f805700aa0e8c03a884500321e1c47a407591a621b40bf89b103fe26b42b68f8280331dbc42280ad0f0e00644d0405580ae025c0c48055020201d4176817f11a621143c380e9169101d634880750f0e061c0d580aa80eb228444c81650b9202b4263817f00ea2892080c5770f0e22642e4817f02020bb202bc5d10b9e17340e885050c1e015402b890083a3120c2428479165d005607e90fb0e221a5c18485bb015218ec1a182550d9e448c07380d3005202bc2fc85f505c2182430580170d023644062801508e2171a02bc5d101aa1324240847501d10156246801b01aa132200ac349061200a41a186210db20154129878700ae228c44c87e50b92051c1d182f71eae0a9c0ca81d3091a006c00a866d1289015602a8251048a15dc47540c598c23b8c6314055830e0154055c0c513ad015617581ab00aa27fc4fa8a0312d6193c1614055815623443f081d1091a03544d589b3134e167c02a418793262c4c06a89e081fb1c4434b82550d9e448c2fa833d06323642062cae501aa262a055c48900b226ca02bc75501fa1e1c0c388a11132172402c82ed03fe0f5c10480d50af2015c4db409f813e02ac4f789071402276406289e2867b16d485740a984aa17d4388912301520cf41b0cd910b6a42c219ec0a90e221a5c12a86cf22460c662d58b810a05082628e8519134507fe59a8b53162a25440628ae681fb19bc44b88a1113223640b285c903fe19b407e82ec83ff240424680ac81fb28144f1835d0b4a191439a40ab8e1219b42df89fb13e6275405389ba813f232c4698801108a1e1c4fa89e1137e241403a809e81531c4434b90fb061216ec1a1863b04aa1b3c89180e701a600a405785f90bea0b8431086810db202ac0ff84710bb210dc85886f5028603f405485010cda234c42286df048219bc50189e10d5227fa054c7110c761a5c12a86cf2246039c06990fb061216ec1a18029015e02ac3108681015103f6388863b0d2e0954367912301ce034c87d83090b760d0c05785f50632025c2fc86210d0203f40208cd681fb03f46688cbb1952089422b89d283ff1c4431d81ff04aa448c07386970d9e171a0ffc7110c761a5c12a86cf2246039c87d83090b760eb430485cb04120cf46c887110c761a5c12a86cf2246039c560417f9f2e19b402c89f880ab061c3a880550d16144c59940af892609840ff806101820eb4157817f000a0262055d0fb0e221a5c18485bb0052095489185f90bea0b84304863b0d9e039c069860b002e188417680af075a165405540af8c421c4431d869704aa1b3c89180e701a643ec2dd860b002e182418485f90bea0b8401482ed0bb242c418c86f5012e01dc5ab8af1163e28f45b080ed0d5202ba03bc07702010bb65988b0f15c2252c0628b4e8157095438886970c1202ac59c83c716ad02ae388869704aa448c304863b0d9e039c069860b002e188408083c3015501de176864900ee3352080c945078e254a055c2530202225c42a80ab05db2bb41e38ad4815711dc324807708b202ac1f9850e83171bec2d786f8820311dc33740e78bea195a069c487065a17ac6c840178e221a5c12a86cf224618ec87d85bb06860c2431086810db2039c2fa85f90c120b840f986f91b2200a40a185d30b5611c4249850b01ca062c0808369055e090400b836114ee2a145328a59139a26043a7851905da29bc2d280d286c319b402c89c8802f2344469857b108a19bc531897f1232005c52b41f397021dca0c5c18b0b7e07cc44c85c90e1229bc2d38a1483e707cc2d38913103229b20f9ca1310ca281a0c5c18b138e297c4898a6d14d229bc2bf851910f1062e0f9818b150229340538a1483e7283c52580a714e9062e0c5866d0cb6232c28c8801141629247bb891081cf095438886970c12101c38890fb0d2e0c2412a91230bf217d4170863b0b76188434086d90632039c238849303e6188c0c5836114d628445308a7314fa169c221436186c2167c2d18a0c86c30d843458a6f078e29921b0ca53141e292c534864714e9062e0c2818b121107ce073847103e609542fa83190e2243ec34b8309224617e417085bb0c421a0436c86f90052050c1b0837f09521a8c1b2875109e21aa44e18a510d0e294a278c6a514f10dfe5358a7f14c229cc53e8a7b06fe1694221c5190cb5039e12a85f50632039c0f987110c76448c32b90fb0d2e0c2436785bb075a16bc37c865d08850d9654286a914b1039e38890fb0d2e0c2412a91230bf217d4170863b0b762a9c4be80e683e709542fa83190e2218ec891865721f61a5c18485f905c216ec6c88bab21620dac2ec85cb042209842218aa701cf318c07381f286330954317860285c305c4574836505c107ce12a85f90e22448c2dd869721f60c2431086d9022613c437c8d9102862e0401481f3012e336a0f9c06f03e60c62014c367005107ce34081f28a1f011c22144f1970243ec3888697061216ec3118097022609542fc91230c76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dae7f78e712271015619880548ecf032c74445a5819616923b1c2250bb5008e1ea9025004620ba3adc4eb148d1d660f790248eaf0af45fb4753887a1a9a11ec4ed04791d46338863c8e9f2b2c2f9474b85162fda3a3ce8320491d0641b802c8e6f089477c471f85661c7a39ac43507811cce22681908a470a147d240738a4601ca398c61f0e5f13ac11e472787aa220a391c4b50a7637da1fdc3fb07fa100c766472183921faa38fc28520a11c7627688b88e37456c42b45cd89d6173238ac43d134917962f28eb4891b3c6c2464713a0e245ba387c1f916791c3627588c88e1312d47f446f5989e1c0420989b50d1d1bc627682b911711b9643787d1142e2c0a277c4ef057e43c477a8b5c813f1f1c04f46dd883226f236bc3d51f851b560e48ef7110239f474e81af17663ba2364c8231d891b1e27a8fb71d0a43c2362c1c905ed00a60ec8009178200a40e046c391920e9477446bd823a2aaa17dcfed05f60ba21efc6191d410f6e1ef83da8d67103c5db90ac8d63111c22284d309962b0457146af857e01e2352cc4102a11a8e2f381328d233dec0a8468b85723b92343c5b90e8519d66c885b921610e9e27780011d061e6c73e83cd08920e9a337c20f16790d36596834c8cdb43f424ac49514610d2e75b8bc3069618fa1f6c4cf0ac61a141f68a3a86d311741b4434b86963ec2296ccf5044a3732293c52d0a4e3f12335c5d50bae1372334c1ff081d1976265902c88b71034207845b03fd04fe09f811880cf002c033465b904212aa323c69b0c8e1a5a32bc00b0db9194e3428fc50ab22ad2324c4cb03fd173e63285cf0e4d191e1a387268c8b2d1410cc343043118ee26984aa8c5f1fec49d4623834e3c4c84f46118856033c123460f800e00f2305c2630c2503ce29280f284bf097c44d4603875a17ae26788d48bcb22c42eec79f21e10f6e1ed83ac805700ac39445d395ae1dac7dd43bf884e0efa2e8cb6b0df516ae2d585b30811173e1a381a68b9310cc2e445cd9116285c55645cb89a600522e4c3db078110e621c808a8b7f10cc5e945bb898a169e79f88808b4b0eb441084fd0965167e8b78457175d128e44384a28b2b31d42c1c04118d915fe2528ed921e115e62c484da8aef0a0c19d827e8aeb07f466145579c761c0471b45559c66185c71d41ff8aaa07fa2a5c42d08460eb2297c4c51379147667b824319b5145e6c18e0d0486375a1adc35b055d0206652808119c514460ea81d7055d143e0ea81d7145e0a94157416b88520d8c5e183c51e5a05ac26e40a3882a18ca050c66901460282286c43500d114161e19161078114068088a171ea513c606889de83d70bfc0f544c98a5e3f12263c8810f623a74775819b095306bc14282b31fd9125e0d88449043e1eea246c29f078d122630f8cc0890b03442a5834712b5120e2728770830737dc06782e90306053a240c593029d11e606789de88ef13ac81d447189da03da22cc3d517f51156346844386a2101e177894687f3018457a42ff85fe0c147f6407b88623d6a03cc079182201f4747407980f220e403d83cc80f33bac03c81b087af1c6431e43c792b609fc16282ae87471134016439585061bec140834705fa0aba1c5cbb7081e10b41d6437f9da23dbc5ea8fe70a5a0da623083ac86cb371c2fc8da2861336ec17cc5f71b6509d61b28db3019a031c1b480010bee17e413a8da91b8635ac6928dc109da0ae481d87a11dd603d487881af02360be464342758bf203340638369000213ac13a8dbf1ad234846cf82bf20761e847758aab21e206bc08d8c8505f3070c17c427589d617e42fa836906fe36846b28da51a3a0af481d89730f4209d4138830901ea0cbc4ab80d70ebe2ec4166908708aa04e21bfc0c709d60aec81d8eeb0362359c3fe8ea3057609c41978eeb16be0bc41a982450f4244d468f8be121e23e221b4c22706cb033c6d841eb83d60aba1aec2271b610d5608d8c36869f0c4407d4349a10e22c43af879f0673255c07a432d80561c8a18cc42b1eb50c2627782bd01ed0bde3e3905485db230c84242c38f6e194a153c4c3111509de0668e0084ab41a4700425385764142128c6190f6109060af8440847b150c3f64209a07a33ca0ffc549075907ce25a801508c9035606a81e703c60aba0e9c28105f609fa0e8c4bf178d06ae17f8354831b031c0c641899636069a0c3c4c30aad05fe067823c82cb033c13b41418c323f9208bc32322810406182850c81fb031c62a40ed86ba045a075c583065903a6064839481cf16f486a40d5854a1c745ba405198b610f41078fad00a218fa019c49700664442062c3f9148102a674180a9079502be2fc8e16815b089c70940ab844e372a054ce7d0f3603d400d81ae814f378c2fc8e6a813f07f452d408183fa33ea03bc499071501d62608fe880e70ae415d892e80db118c82b405985721f3202bc1c3173101566a4874c8033011470140158b76005487d83430e221a5c1848080802f0dd41b386f8802b1c4434b825522461b3c00a86f903e61c4487d86970612095489185f90bea0b8431d80e70d9e00540c583ad0df611c437c8759069e16ec1a180d30c4602bc31786090c16005c31086d9018a025c340803f022600440a0801903120bdc02a805705da07fc10480d500da01dc00d895500e62d5a02bc751067219a446988d7108a) (ReplayFast.packedGroup 6 0x214418d8e890ffe072438f8d351aea13bc3c747ff86363a24743885503523244640888f1eae0ca42fa87ff1d960ffa42ac04b192a1c7c70143fd88020ff45664853959e0aba0acc04b192e388c69d828900460fdc0ac4851992e1c7c70248198e4e31e23ffc2fd0bea17dc17087ff1031213e7f88e089093157c0bd814a80ab0a244408ea117ee3a743fc82b7056a41540ce8273038a01521becd3b0c32100471981f306fa0f3c7eb437d986e3aa408d81c306f9094e64a827520da094a422c6f7067a1bea420ce87063520ee11782ae90433a1c64048099d0e32523b4c0451c4510960208cc08637109467c84250ed2012c41c882105761b6475787b10fd62fdc77581c5050e06c41a9831b003e2eb44044821904233d2201c40308023b8241cc5f71a011096022804b084a3892419c0451c4910960258769084a0114412c04b04e91096022882521f21092404c809227520c62698b80904b1f643fc906d165520862fa8ffa900f011470947698ed21ca4403481f82e2207638888198e320ac2403c45d0ed31da44038813808a33c2408c711002d201e2fa8769008a1ef467b804500960ca47fe8cfd089a064477b8cdb1d0603a452184eb1a011ffe38885f715d11da602587691c061ef62b28573111e3d5c19486fb05fa0ac438c84848ed3012c67a804b1c06012c711804b1eae0ca42fa82b31c521f8c27684eb0e6f35e40748e2c8e53011467c46b192e62caa2c2c5f51c0d145e2fa910889c717dc72844ab8df21614394445d80963892223c5f505c510962fa8e2887cb1b5464c42758bee38b202bc61d0e6d012e025827513be015a044c56118ba10443588427095617041e1407987ba3dba02bc04b09c636c2025c56720ae42443de841300f2112428b84e300961094215824f1c2a35ec56682b91c62325c0028e8701620f9483580570075012e03c90570ace42443de84e308ba118428b8cc3009638545e18e33049e07f46bd82b9115a2e747188e37039226445538c96809701e482b856721221ef4271851704da06a41d78e31088e38dc145804b018e17dc6bd82ad08ca137c17282b915f1012e71b828b075e330c209826d048e34ec156846509be02243b4804b1269145e03c84e320ae42442b3808d0f7a381203cc47909c633dc27187ff212210ac70a84e30a2e4244209905708922b347188c97020a35ec15c807909ea1e42400c5f71c611ffe27190572122159c3d287bd819e21223d2ccf70ef70104661451782123812271c4e320ae424422484130856145c3bd808d049e36b41138e870f7a090c5668c7e8ef7145c2719091085636b408485170ef6089c28b90910826415c22480e50f491ef65668c848f4b2b343de477b9b56090c6b3451789c6424421590570892425c3d2806d049e145c6bb8e190ef6386a28bd091049e023420990570892089c5668e870a2d1e96848842b20ae112408487a50ffe33cc6bb8e0109da0ae403c47ff8ffe20041218cdb0bee17d46c28d81044a2f2a400ccf11aea13b403c87ad857e1e3a3d2d0910856425c08287a5192607243d687e58bea385a3d6c1a9041240c477c47a5a122104c82b8449159a31d464d8c991cce13ac02d87878bea327228bcc9104863202271c78709c6415c848806d089236dc28b84291b6a093c30a81911acd145e2718787011a36ac84885671b5a089c12187a51acd138e3c384e32122093c2149057089201b428b8cc7199232d43bdc6150321145e27190910852085c82b84490f0e0234036824f0a2e17dc71e81fd1c0e35f415c88a71a79145e24d81a905ca142428b81fd0f5a1dec27682b915491dee688877b1b091eb66ba90330321145e7048e4b0f5a34fa1d5c2bb0755138e3c3808d20ae11242b3909109c634dc70082890a2e091c0638d77057213b47ee82708a2f058c0b98d77057213b4747408d819a0232271d0910ace1e1c113808d048e05cc209849b03521ffc22384650a2e0ee4621882d1a22138c769819d0fca32d23ffce07048635f23f2c49b08ca145c1c08c43009e1e5c68884e301c502362b3905706520234083471f911e1c7c7ab47a582e6091a3c3c7e50f4a42442148ca5198e1e1c66247f39eb220ba3c3c5f7199a13ac02d87868f4b1e943f2d0910fca10a40208cfb19f217dc68087c322de17d467e47e5a122415c24385670fca01046798243044e336c67c824702ee3e2a3f2cfc70213159c82b80cd02121f923f7ce0f0fdb17dc70347e5819a0ca43f285b90df91f967ab8329119e0542084c5671eae0ca4001810902a11f867e483d520291f3638b8f348f8f17cc3e1cebf106e13ac7ed47c187aa05523dfc4c11a3d1ef66b38ec319051ee62fb8dba8f6b0a7c33985148a9f1e7c55544258a9e1034208855b0849153e2308369084a153a3d9c0cb13bd1ebe1138e168f5b0a2482447ab88522f0c633853b08922b123d4cbc318ce14ec2248ee08f4b32fc6558c0b0f4733142fb8ccc8f2317dc71c478f8bee383a3c5c5fb19991e262fd8e1e8f0f17d466446b18842162421485610d611e162fb8e1e826b072481283d502690dfe25a84bf002a33fa017c42b005e0dfa3c0c6150f611dee15d88a68eeb3b4c89446b39ede10ac5588bd48ba7174c31d4447976e10442fb85f50cea1acc22386fb0dee17541b58bfe8ee718742e6476f8c3a1cca3b6c85b10ed)) (q (ReplayFast.packedGroup 6 0x20d43ce8f57056621da477c16911de36ba3adc61d11e6359c88b8dbd01ba1d6c6dd48f38bfe36ec1cf889d1b7923c627f84b28edf031428585b7029502a60b4876f015221560678daf008a3a1c67140a98ede033c0b4876f11e2359c6418daf089a2f3c6dc804519c6000c0068d9d1b66203c68f82b904da0a3408e893b055a04c414b87f7131e12d405483c501d62152478cdaf019623be0228e8919c51dbe6d881691b5e1dbc6b381691b5e23bc0228ce291df03948608e8891db010c65b48eb8852317226bc4d509ae2644199c369066505a68a8816891d313ac75a416982d2239646d88b388522f620b4c1691b5636746db804b11aa36cc68f8dbd1b6a23946dc819f1b6222cc3dc48e785724044276808291670aec275827d1d6a338c45888b30ebe20dc3cf8eeb12ae0f340d88aab0892087c3dd8d66833f033c2b1819e91cb1c04146881717ee21cc15c82bb0d1e238c6b38dbb096a39e46d848e389863c620b4d15102d114ae1e78f6e82d336cc2fb81688537118429541699b6e04840468dbb11aa02340668d9d1a3e36f46d8872d09d60a9c6dc827d19c63a1c64181690bca359a0b4c16905661ab445888b3106e3bac24b83cc82d3002c0b980cd02d21dc4087829b16cd09f622b822504f91d8e22b876291bf115c5b648dd89d6016a46dc16b0bdd23662148ad691af13046af44038852172420183c491ab36f430d8db68cbb17cc75f84ed1fb2064222dc65d08b5234e2608ba491a32de432b48cf89ca0b643b848cb87aa2e921f6c42b07da3b42461c3690a961032460c1550be510ee21d8c56917f010c65548bd8c3e328a45bc4c11f9d22d66da80251c9922b630c8e0890bf1ff442f48a78c3238ca452c61d1ba9228e71688a18086333244dc043197122660218cbe912f0e8411b45e5857e179244ac2bf218d12262448cce908307f46ce4825904a0a2442044d189a238920b3c1671c55221e5a585651702400c38b88449107099c74f487d83c2068a314c6291c1121e6321861d21c121de8788d1e90eb185c8534871808232e2437cb4b0aca0d82436cd39051a38aa435d08f1aa921a62ff8d008e87443c8aa87428243158c0904865844a186c77c48638c36340a42ac4e50959214615f8be2821b0a0c086814c90830a346d348259a3a0a2c69847ff9d7243e23f8c6191c311e663f58b1117ed1e1e15d8df086a706943cc81a685e307e46274229848a0d4c19782f104511b0e30f8e208d171b5463a46698c3a187c72946118c3e39622e7c22508d5028e38080a28b1f0b141678385055e0d1c0b8458980860114652454f808a33ca2a2c56516960ca47ab8f5f0df9117622e87bc89a3187c72244858c3e376a22ec8930aca0ca424286fa8807132c334434b88520d2a1cac0a507290d361a682e887e310841e243c78b1e173a1d3c5630c210e1678d83c685df10a4320408b884e022a062c4a7018904262a28384811b02340844025832a0092078c4c301e10b8617e82e0830b06141f8407385de01ca19cc0cf0a9a134218dc0cf0baa057c2a6816c815b18541be4083906a3a0c3ce8338804b02b4012831b0106033c69e827703922e6412782b91af9045627f8e79022a12d481b401d823a0072056c3a7015910067438c92874f1ef4041412d9d0e325a041c083004a38c2041c0830e3e04b401290f4874b0054715437d89da1c4c50b888a825b020c012831b0e3e04b213bce87193105660589020825b3a246be40b980863312056c0251c0d020e22e8025817202b4041831b025a009406780c720d635ec15c8b990386072464b83e11d5201560218cc2804b02e40568083018e1c7c01286d920fe2f242018054825b0c6c04180ad017209dc0678043018e00048358e151af6330c1448159057202c482781c306fa433c810909d025a318418390b31c6d08a63f8822884ef02b40418227018e1c7c6bb42758c3a386a05cc0b901063d740668082817302e404185f7216d02e604185f5015a02e406680d3a20e173205cc083044e09da056c0ad074a020a056c04b04ea034c13680b90106012c05689730d623f8c49340d3904a020c02590d101061004350831b0096034c55384b5225e21641d38d8a8803020c02580ad21a102e604180b9074b012c0678e22817320940258083017202b483686b08173020c02580b921a1094e08e854e817302e4041804b0bee034e64a81c91a72380c71680c909de35e205cc253010617d4000831b009606a43b08aa707c2162426a80c71f823efc05c80b7132211142af817b01a62eac04c8327046d094e02580ad0107020c5a584e50f7a159418d804b08023a1c0cf85f504a60e9436181c9049e1e1c15c868b173211346a047879a22145c36246c3a00a1e1a1d2cd351922383470581c9177e0e94521425384a6380a200c08316962e0427287bd0636012c3ff8851108210040e4824f0d860ae41268b991a6d1b0e6bb8d1105121b0a200c01f09ca1b6463c8b771cce0aec144805504e210045824851896a38047438f6b192120260218cbc8fff12d47098d391c060a2462488088807100c6ee471f9aae0ffa041c0830e3e0c6c7438d3b192e07245cc82b91d1235ea041c71f0636012c00f8e8704a61ffc0e48e8910a2355c2fb8d1101063612428c6c507fe34423ffc6d918f22ddc02a85f70806328238fc31b1d0e) (ReplayFast.packedGroup 6 0x244e2038e4488e7010401581a9199e101c2fe8cc8880f1c0430b828b08ae167c02d81911d362fdc239851309d60c54203459d8082332c03c8e408057159c8488bc3084e10ac4898cff19f63294040828b0b3a00ac18886fa92274244215877b0ace2f0c15490910856010449585fd122524ae8b787c30f4524a64948c7482af17f40ab4929955e160a492c19d03fa31b2491c5fd19f924862fc8cf8923f42e4712491d8bfa38a248dc5fd1ca524662fe8732922f0f5464a491588ae237c8128e1e9227010466449118bfe4332485c5fb1941242627585ff1941241e30a865c920b13b402d4033806601a2282c4d31da110ee124816c80f301e42828ed107b210ec79a49018ce211b247fc00f17f123f62ff886e91e7172438882ee8edb10a4848476b94860f2c64e83d51c351d766a587d718f51cce2fc8e3e8bb711342ed414982e605222e7d0d91b01123647e8e0a88df396430d8e50881f395c30d8e4e873b391430d8e3e870b05a4017422d901e180a0a0c46f11e500be017914a81a7459c356402f805e0334069402f8bfa00bc069814104590b1613a8e12845b034c2ff802f045a0b8c1628e511c5a1ccc44e8d84858b00bc069822d05c63a842758f5706520acc3b6422d81a617fc8a8802f0bf2390c11685f9208908b627585f9001a17fc32e85f311023afc74e822d091a0e142c782850aee066c0e181c1094a14ec20784110eba0e72116c22d0ed635f20a0c5ff058903c629d80f081a7452c2fe88ab044e050470088ff0bfe173c70780d31c0523fe81a82271c0217fc2e68e0e8b9f089c46d8e00828322ac05485cf044e00bc47f8e1b1c2611340a080c703e626bc6bb4141844e384c30e80c7028123fe2ff8901018e435c38f8e2d11fe34e2481c8bf1a71240606d9081217e1dcc88045cf915600bc2ff82270b9e387c4808227018e415c0f990411aed240611390310f8d173e0b585ff0bf2173a0c5c0150e22062c4c840db89da17cc445883701b513a61278d7c893b1c6427443a5896a12fc1d241418be6212c399844d1aee35fc0a09005093a3f4247bce51193a1c3470d46618666230a177c2ef0cc23ada478d01f1c691dd614484c10eea06723a2cc9b0c2a32722e7d0450be61f0c721402f805e452a0bcc4b51fd500be45580cd005e05e445582271c26388411380c71aee445c1a4c5fd1c3505e62fe8179005e23e4455834907fe23e42e790be8693420427685ff11ed036e25a80da82f300bc47c88ab1ca638bc0638d8709da0df44d28e4d008610f4667402f9156033445585fd044e00bc70d8e011c42089c0638d371aee13b41a48744805f00bc0bc47458bfe387a343c5ff199905e62ff88ab018e45442fe8227120205e43438e1b1c3e380469b8d7709d60d22343c0c70a1205ac47886871992331c3a28cb491e339446c28e4b0e8b186c1be46878d0e23cc2e64687842e1cb42758687157207f470446878e5a085c2758ab911e207f41a490f282f31a1c0bc8744920322ac0639151044e351c7108e591c22361c47fc289057a25cc13842459c3609146bb48fd8c36384247dc0b91c4923e633490e08ad3408c2b448f79c5238b47178d390692380a2bfc4ed0afd0b0e1618ef691eb455c87848f3a17a391a478cd3f03fa32aa0bcc00d02f123be0168e7291a325d431f45f182a217c40a5413f8baa177c281813e918b190c05448c18982422a162cf570652223c162881d15d1225606588f08b5b00bc04445698b5a15a227dc8d10f750cfe1ea86150f7105561ea8155067d03ce0678b7d099603cc25985590c0610d621a8bd281e713ec079891c910f12fc36e4877882a2b32423c44d22de212c0a042458c360642018c24500611ffe27a889486930af41a445cf889a0d762a18847146e3aea0abcc67042a0d2c24a846c8153055c06780a902ae0d746d6415782ae36da184c86f110d055e0ab83090f7a0be40ab83091b56277c6d7861d1b76173c6718db30bf21ffc6ce45cf9d0e02a40ab830913be36bc30e88768613173c6de83091ace13d46d985f9112a367243bcdad19061f5e1ea87b99dee3a0c1e58b5b1749173e6de81570f7215f46dd8e8919c6115c6d985f90b9e36723dccdbd1b56093c6718db322a236743dc858ba1f21f5c3b144f9899a13e21b0c4b309620d84422858b200521566fb8f0b0d091f8e1dc83cd0826112420547bf8ac612c425985250a1616cc41e475b87aa23020abcdb71b62055c6b384ed200a359c6d791511b3a36cc0258dbd0f7213b444a408fa0ae023c3a1429f853e09fa0abcec302ad1d0e8488567048d055e6db8db102ae359c0548dad19061efc7644157815236b4641815702471134091902482af36bc0548dad19060f543a19025105e3a0c7468ef711aa055c1da474388ae093c6714657a0ae424422484131599127e1ea88d289270acc24140eb892603ac32b40f387b203ca0b4c00d1e8d02a66db80a91b5603340b487431b62215424f4743893e05a46d780a91b563a1c671875b1b3a1d946b3911709da36f446287e2893f05a464188771b6202a46d58daf0f7a36f424f8d67008a338c4558d9d1b6617dc68f8dbb0bcb13d42f2449f90ee36c40548dab0f7a36f40b48daf089a15f46dd87430e5a45446ce824f047e338c11c849e90ef320c0b48daf089a02a46d588ef1ace445c276901b1b7a))) (q (q (ReplayFast.packedGroup 6 0x1d3c1d2419785aa2bac3428147032d0c7e18f807902fe01146bc431f8bfe433403c831f085e13d4334874e863f13d403c831f074a10be3de802a863f01e4090802a83df10bc606407980f207bc67b4245911e05741a389391ee60c7a0f7c1ef0ed201e6122847300f221a43988d0280f301e4239824510d217f4015889d101a337a03cc5ff048a34044918473048a01e430e88c119a511ce12281ef19e909162ff824503de155a1d2ce2f0b6238a2122c0450bfa13ac35081ef00f238a4239845711f20b8c1d28bb083df452c2fe84e700f207bc2ff80ad1a02403c7f441ef8bfe01e40f78e5109d6091464e83d51ec63502313c3d5194107be273804103de13ac86641ef88ae016c2d88edf1c9a44b4667407980f233cc0f78079100d07be03c8e1500f233cc2ff85fd00f2139c3128e1f1c3607bc46f46259c36186c71046118cba35da03cd14b0bfa01e22ced1051af1160e3088e2c8553361c30b8d7e80f317fc15480788aeb34042abc0451c5901e603c892088e71d3c2f9883708e50aa615490cc8a57010466642cd9c96185472842a9855217e42f782cd0a56197466e452b8056032451642a98bf2139c15487a902810aa62f988370551139e046802a895f22f464a42ef9d6e1254177445f8bea02a21d3c4f511122d020c0c0cf0ac620f45ec845f074e109c0b68181071e0582015c02b22a111ce7148e2d11be388a203ccc10c3a33221f3ce190c2e388205eccc70c2e333a056c86319f900ae49080790bfa05fc0568407017a00aa122c3e71c6902f61f3877b1c622e3c75380bd1e9102b620380ad00563fd40208e151c3632fc22b9097020a09147104407880e3fd40154459914e388a22ace2b123e38b220ec7f11c25101e2fe80ad0056452c20383e71c35101e0048457080e06444268105044e35da203d031044e000a1f3c22710990df60208cbc869322b47014331a20e380a056c02b1fea02b2166cd8d19f902b61668cf7015a0b3438f88ff19b50b3602280ad859a33dc166802b0bfa33d408285ef19f633f40568cda859b00ac19883490bfa002400186b306fa10f41e284b51c520b34840437d85c638a4840837d1c4d0d263598e2286630cc42f78424866317f43bd802b008204146638cb5120a332218ac5c914620d8c21482ef11e61f341f342ed9c22185c704402b80563bb20e7c5fd11f902062fb8cf880572484022802b01020bb40e7845702fe24720e7c5fd039e06a418a817f1c510c56067861b0b623a8444085f309ca1e4c3fc8e9d106e12cc25783c90ac612d43ae828920e630d482a819d04e203841a8831304960bac00d8b7b0fd10bb6176831508ae246a18ac1cf05da38bc06785630962388482c8ca285db11e46f941cf819e067c86284d309ca2e0471785b11239056e2b390570bfa17fc33a4081808a02040e78e230bfa38a4870815a839f17f40e74201900238e20e7c1cf0082080471a8c971986115c2f98837204a0f242958e148403073c10085ff008217cc41b82ed062a394422b891518063dba18acaad11be0f3c7b788f685db332446f8ccc8553390c46f8e3e8403328c64e89090b61073e0c38041039e080415485f705da1acc18a8b8f1d4e10c433884490a7618fc7708d4503f21dd470f4315862a0cb672c86171c950c5627583150c2e38641ea8f631a7d0c562758e2107aa3d8c6a342ed999e333430b84eb198e1ea465f83d50e1a20bc41a8e8d10b6192c1da42a98bf601046628e4309d63f7c10bce450c2e38f2100cca3121631b430b84eb1fbe326a0e7c1410bfe07345c78ea7089214ec770846e839b333c30d8cc8830f17f487241578bfe39dc30d8e74810300ac04081571be5056e22b81911af2420451641578bf217cc71887c3122102060408df282ab17ec71640818082424420990570ace17e42ff85fd0cea38f430a8e511992327471a84eb02de10ac70d402b924200ac03cc0451be500ae0bf802a809b0f5441e8bd90892104c5c5402b805601340d48cf718ea33fc0408cf2809b01e4026802b02ae056c0d48047030e325c1ea8e3b0516055471a81cd1c6610c423287d50e1e38c20e6ce3b039a20a44398f8d1a75073664b8ec51a75061e25f8081003e328c5bb838105163b4c3fe819d03363a5c510824b06620c541758ad110f61894100415b80563854015804d00f2055c649804705160fcc00f8e211826056c70c84311d4e14ec156846509be34dc76088a915fa061c1768331062a1c0c20e81cf039a206a0adc02b0352101c1a44157815e160c0d480811c76055471a80bf8bea38c2040c3d50516116425f902b0dae3d94416882909ce1ff44398e9708aa288203cce37009a01e405f8e49171e3a9c224853b1dc2020205fce570c2e1f1c040c5ff1ca901e60208cca809b00ac02680790102425c7198e19193617fc36b8e4a8103160c057804119861b5c3434079a122104c82b84490bfe01e40408acd1c2902063138e1f09d611945d840799926189c64b404d8056424420990570892327c5668e1c805705fc154802b02ae33ec0158157055233fc1458fcd1a061c0467c8079042e3294040832d0f962a84026815b017e24b2154c02b02ae0aa471989290056055c1548e370516155c7188079042e330c2ba809d065a24b4550815b017d0aa601581570552167401581a908e601e448985fd1c7d) (ReplayFast.packedGroup 6 0xae42768083085e1dd22eec8991c25172e0188e010062172c44c85dc8b9700c469b8e1511e6093c1fe8d768af315e465e85cb0af2199e02188e51c05172e2bc80311c0115e601886670d32172c2bc86f199861b943d14699997e005425a804311e6384c2ee86991c2a0a14352c24f0de235da333c0310cce32fc4728425049e32d43ba88371d7e14043558cc28ccf00c433385791c2d05560aa88f88af3010c35585788ccf00c433386a50d572a2c7a346a580861772333c667008615e2333ce150086384c2fb8e1f0f8e17d431245dd82fe384a2bcc8db0847388c2128d39049e35e41fec2b909da17743ba43b39956330c12e8cc0831b199c2bc41859a76090c68840679afa090c718403180ce31b40338031031a11e40c24067831a00c40338cbd084633041fe83b2884715844ef84110196112465a9025045720dc3ba4067831a00c40338d35045611e42c28330845708ac3648e091c1a381c2fa85f710dd019e1ea84790086109469c824f1696019c6bc418d831a108c29fc18507d231ba195c32b1ef9108e0c68031093e108a29ecd470c3e34e224fc8f9092f17d42684423819e1f5a1d9c7b10fae3bac3fe80cb161632d20c6c17f0061019e15c84e511e900c60188227129a00c41138e05192e089c48e80c71af500c601880671986325c0c683fd0cae388a0c6cc970d4a38cc4a583af03e60eca033c03100ce063463c84c107f6325446b89110bee302c650418d87aa108c26088d711ce265c1fd8fd709ca35e4224818c884732ac4a882431a221d0c0b98e6087670f5482b90910892104c8128f69076508ae411822a806300c464b83d51c0a34ec24b90e321ca155449e8f5b08c6108c27d8d7b057223d427a8200892f330c4a5875b192d0f467418e7d092e4092018c03100cf34d464884c107aa26243f7403192a613040188067095e0f54764901d132e167422484e5031b10940c685e709f5019e4a1893c8063254c2608031119631b2018c9530982246c018891700ce06160218c9480cf1a041ea8ec9132e26242728425008635e422a817300cd00c6020849f1946090c4a984c11236065424f8c8118ea05cc64c8ba507a60f440c286810bee32843e184eb05761f6c45888b90d5606c40188b5e830b2ddc26083af09be327c14690db213a28a429f853d056e061224fc49f12a732ac6a389530c2e187c30d8d3f1a723504121893d1a22118c7ad842309f5254e63c875b12a3010c69c494f87aa235a48dc91b129e438c2578425049e16748148d571a71253e142893d129e381464b90e50aaa1f047ad84630ff6108c13884fb057235ea4a7c93d1286130469a82431293093c68849439f921124231901d01f124f673087a509823f24224901d0b29246e48d893d1286381c488824f1c6234f44738d7c927b0a14127894912792536661894b8086388a4a4ce9904e20ae44a3ccb5008635e248bc3af08ca24e41fd89171749250e4a18d351c0a324426083d5128b26243c7494392360a142fb824f1286325c6bd820107aa0e324a1c24320923612352c8230d492506121893f9afe34446c38cb5098214ca443c3af08ca24e45d283d5110e326a49ecd351c0a32448148d74927334ec64b86c91c6d246e48d8424926b33dc67884771a01246e3ad8c971922246c63a4933808233ea352c22b0dba399464b42498a9e384a06cc5630d4a092406c493183463bcc3798036925f158c787492d9c0624ae64887271c111b0e3618e1292530aa488280851af11afe27f8e7917ae1afa491cc1f0fb5247e67082bf1a1d24763e087749237010423b87a2922b0f9c08486249227395c30b8e4892230f5464c488798da221c64f490984de38b2483c20f1f0219c475248bd9c560f8e0218cca810b22f41f18003171e02147a043579c02386c67983571c3d24162008cf291fb380c8538d7890bf384c2268e1a8703090c6c28d8310be0e0247bd0f719b523ce65f804119e5237e10581a2917b042445e48c192ea068a45ecb8f1e823d2c753410f82e6002c08748ad844e35ea454ce1b1c2a38644838d76914f389430c8e3c895712ac37e4091846605f404848899c9638b43938ca08cdf19bc711447790be11da39dc285121d19be70a8e330e4e325a0c7c43d041e3eb4789863f031e07d22ebc66f00a10cce2eb83328ab71f547024421a12210842ad846d20ad099e13381f48cdf10f4337455b8baa156c39d8ae290f721ac30c84590dca392a435ce230dca38b2434ccf70dca34021adc97506b5219647882cd0dca40d2431c72d160d1c961778f0107361c9240dc01919e10a0613f8b850501205e0228d02901b389c3f8c04519f510962c4842519e91f5606d8d748f9b069c3e5c1a506a6097c0a747758fb61fec58546f5902e219443981c3034a068c14281f90de91d768538d7a8ba703342e9418180be06020acc00502b1028e30b80a28e9f3c344354149818e0522075c5e701d51ace44d8dcc86330c64359470f800a411a381c00520b51a1e5e8802a870b0e14015464b832a00aa017c02f0055045606581148c8f130c7e745d386522b7a299c6170db9139e1138ec288e720dc217cebf0a010fc646c84d30ba60fc404581ff0c8e14cc7dd43a58852440c1e2431f819e2df216ac0a9032f17d46d940798a863ee2015c9210bfa00ac03c87bd02fe0c7c47c819709ca)) (q (ReplayFast.packedGroup 6 0x8be0d48f4700220344120822f053a0bea120c1431c2d08be204913f022e0c8c57582b306da0fd205ac38703523d1c0088de50842082c1c480690ac615341d9841308820acc05a806502ba090420482af043e08bc70b81b10fb620dc111831a831f175c0c7443b993e328c64d8fa3110110b669c83b5808a334a18dc3b9076a12d48b483d50ed63252174c249028724443dc405d921e07a458e8299007e082c02e811681770e1c08280d11d0e0c6c7b88de50842082c05d82e9053a0eea05dc31d02860abc05d8064884303441d5c2d30755102617d829906f50ff66fb8ff910a90fd62f387eb0386068c02e80970bea119a034c06b00d2057405982ae8767034414185770286214a1c4ce8b01a20e1c6fb8f711ff231642c68855071201aa120c15f00d209042208df7090e04f609e809684833fdc032824100d10d367a3850d0022180c27e865284b33d1c19183b30021018e17d8299053a03445be84cb0bd6018c157820b0166068c28682590c06194c61185b3012d018e17d83931602068c89f80d116fa132c08b832307ce0174031834d0c063ef404b43e7a27e0344191855902a10eee157820b10f90ece1688aea87570c8c1414295898a1a3a119c1e907762c7210cc52903d22c7448783e1154e191410c86930c15067e0f48b1d121e3bcc49886f3060e403206cc2e30bf621ea044c5fb0bea390a036c01d033e0a5406c811d00da02243ba88371d7e14043d24089820a23da036c8e501121dd441b8ebf0a02155403688f081132394082808900da406206cc01d052a067c06c817f020a0ecc1d581051d0e01b4119829687670f9c4a08554846722a412188f081b3007414a8105033e08cc23c80cf0ac62f645ed80d9085a091c1c78161087508ce0828233075723cc47b851d04861dea119c105000a3a1c14b82b90eea37c41118ebf041a081c1d5837d08c63c3c0a28099043e08cc0d882af0fb20fd478843aba12207cc2098f53077238521bec625044e439214bc8ad1aed0a5614a801d052e10921afc2e30bea229a14ac425003a2f6c14a8e251c2e0c2e69e82df84ba38c214ac01d033e2f6c4878285052a0b7c15c85dd12060ecc0218e2309821c7216fc5171af10a560638e86833f0074082819f214e23da0cfc295003a0b7c0028e87033e429c87a42df852a2394212801d052a0a5e5ed824f128e1dd441b8ebf0a02253214ac01d020a429c6bb8cb50082336c7438bdb115906f60218e24833f07a458e83e11de61bcc01d4089820a23941544031831a128200ec01d192200740188c9301120fa464a811d91ca067c06780948113007463680311926325c63c804118ea0206127808319010076040801d023a172c0de80890402022465e8e05008233c4036824f206a1f52100c16b052906f6199811d81020074018811d037a0804044829505be0a5c020893485bf17ec210429588520d8c51883c509ba19ac2f08f2d0e2e0fbc20489011d6d08060188081003a04740de85ad02d6080414a8d3b0dca351214bccc30dca333214ac5ad052a05ac0369057049e219422482971f1e1d7214bcd7b0756361214ace550dca38da100c5fb0bee390410084e91a76193406d420189d23e3c47890a6837b1094040801d12060ff41278b81117a06f44a34115801604520dec28d057212d414b411d8bba23cc69b8e1d051a11e423286a51c2903be1278d76812b022c2b187cd0c8a18ac311814e803b0204018801d1c02384469a8cbd040223941768e0922da0df43be879519e2093c6ba87d5052a38143228563019e1f2a00ec081006203bc0de88e5003a025447b80490396047473041cb999e0104681411d91ca04740208cc7017a1bd484e8cc905761e2a08eccfb1f9a04dc84e8cf70576158c44a8d0080933a04665401d810206a407282b91be219140d2835303860c2c5a181af071e0e643ed87d905be1df43fc801d1276351c43a8d3e803b350c665811d003a01244af409588462524146824f0552361c6bf88810e0204dc42e8d7b012a1a3a09bc617026e238a0dece1d1a6e23cc146824f1aee0ae47c782971c2a025625a809481d7118c7ad8f0f01d613ea077c081084a01bc12788bd128e0ae4481893b01de1ff443c87b081df0ae449d811d0fee1e6c73e90f101de06c40d785a306be072c0de9146884f010c7154423849e360a1d2c54321090da62148363074a28c41e2866d07dd02062e581a90102108c1998cbd0082259c7d38cf1084e1fb41b444238102172c2bc82ed197a0ccc0208cf1033e093c2ad4333997a08060218e028103172c2bc81a90102111421189671f4e109c1008473126a135c19983c3077e3c9c01a869b0d2e180433f82a50546118c78786ef0cc608cc41d44738ef61b942954369a0ae01b426b8369006a1802100c6a11f4e080402087a2840317dc3508201096e33e412784d71afa0f0c1e788e6884711141fec4250846093c45f804319860ff465a444589a62f3c56b83c3019602242f1848f172e1114290863b0bbe1a5c28586cb07dd053637e80e7029902062e587ef07e2172c378804110461b9404084730ee9020602088b101023402458c24f11333614437c5f71af9208e69d8cf7101b093c6bd8775023a1e7c55582008fdf172c35584250846093c45f8043199e330c65a85430e870ae42bf4699901a10be1278d7e8107) (q (ReplayFast.packedGroup 6 0x2b20a1cebd019a3a1c47940b5816a351c69b8d410c363af205ac0b50c4a253c07c40b59d7a02d44798fe91116233c70f40b59d7a184201ac109009201740a0803508ca02d4136888b02863a1c11384ed04a9050e44588f30eca13b449f40b580ba04240248141006a11944438fe91116386470e8e211c3e13b403485231aed00d602481410212050c01a80db029602d40afc1051b0d052e0828d82816b01240a08143006a042406d826d09861fd474381d3050a02d40348932828701240a081091a86351c69f8d410dea036c6698e8b1a2100d6066810900aa074c0a184c30069050e02a810903a60a1401a814b1946050c6c38e89039500d602e81a9006a39020a5c0b500d2326c0a18d7f1d1224ca084c0550212021402a814b021301740248e3521ca38ec02a826d0212239470a893920ba38c474381050bee33dc6bd88511c71042602e8cc31c66042423285331c29042602e8e351c6e38cc136905d03521bd467b8e871c6200d40e9404980aa0124557810902be06246a38d371a7e45b430b87c10cba31e43b28d10847b08f475e89131f6a0aa211ec9150c2106260af805500920424557805d08ca17ec0c18ebd18160cb20c1c9151fd2387a0afc055009204240a5caaf00ba119471d8e371c2a38cc2aa806912721cec7184049819a012474385f5198a010467c4113999a0104680404982be01240898d43022f31e436b91248227057c02480550bea244446b40498fca057c02a83690bf601246a38d3f1a8a185c2e6404980aa0da40af81171d12044c2fa8048822702f40208fcc80933a240868ea110b6072c0249085098614ec0a78113050a01a471e411780aa057c2fa8369042e06a4750885b00060044787853b1f7212942768d82820f17cc3e08c7c816710a417783c521a6062201ac29d018a0a6401a896722c220547938117055e078c30581a281470f0479a83c480f305d43484035819a04341e28035020e0efc2ae814b02f605dc008405580ba08f403c8e23044e00e40518055047a01e469c805d1c4602cc47c85ed120e3892059c4c11fd2222c27687371c4a02ec19181830775028e03c8c9500f238ac02e8e23047a34e42608ec90dae1b246bc8e2d0e6e23e42f68fa506460c7414c80b3055d01e611e80790146089c01c40a380f20174136905d007101e611e80a300ba01e423283fa84833fac64d40a380ba08f48718e3b1c6e09046618d3b1c6e028c49c852f082601143538cf68493426c3c988291d89028e0fc820f1c662bcc41380a28483017409e8d3a847b01e4710841b00ba38542328fcf1c2508be14c8f1083070a640f381a480f3106c0c1807916de17b4136822f1c5e34e47158e2709860a9c03484ed050a362c0e9422f830601e45b785ed045e08ce02280db1292334a117c18300f22dbc2f6822f1d16205c2a180451f7233fa117c18300f22dbc2f683ff1b06191c6c3418380f22dbc02e8e331c7609b43b4916d19ee1e7c7458d7b03064174096418380ba34ec35e8e311c7203340e980bb05320eac1bd40798836015602a80cd00f23254743842480f3015471580cd1a7201747118425049e35e40a1828503a5015602a80791a8e14f411e8949076901e61f180550086122403c8cce80ab017402a415f80ba02fa0a1c4c30e364192089c1a704be0692086c353068a031678a85910789017602e80c502170ca42b28182818b03440858b7d099e03142b181650d0a0f042e0840a818b042c17d8299017601740688b7d1e2a133c11781130b92194c086815f0189044e085822f017601740688b7d1e2a0bec14c84cf180a044c0a188fa845f042c17d828500ba03445be84b5070e02d402181ef83de38aa116c04519fd07be71780691c4d02d605a8cca82bf0c8c031414386b616fc19180c50ca5044e17d829901a22df4267810d0ca610cc0c4811312e9043612782fb053203445be84cb099e129c27e810d075a0c8c21989750311044e89f82d10225031606281828217048402e810b070e22f2085c1210216017470b84d11a7a3314712813d882e14ba085c121021602ec02e80d105f60a641ad913f06461a42085c2fb050a17d42fb80bb00ba03440d4813d096a37dc7e2858702160924262842c827b1a042f6813b0d8204f421d8bdb04662c740f4824904c62f9c3dc413d8bda17cc1118ea10f261f5c69b8ec5213603bc124410b8ab20bec14c80bb049e045c2858c17055e179c0a381e30db6119c0d18f39012d02ee14e8c0c816b333c0348cc68167081c8a240698e02185c2d34063855e25d443e405d81a206a402e8b7d0bd60bec265829d0532018c1dd913f064605442ac83db0e6a0eb2031c2fb05320a740688b7d099617ac0318259055e082c0d182650699018e17d8299053a018c1bd843507ce08b202ec387016603440348e87020a02ec1fe85630ab2454c293914f00ba1ca471240b386522e042b28b4b1fee3fe42e840699e8e0e1c06881a900d2093c0f78259081202d42b180b31f5a3e0410781c31602451447c814304123be205ac0d10d0a3dc4085815f029502ce2f682e880d303441c381a91e8e004405a806907fa15648a98fad038602141178929095e1b0c7bf858280d33e0414e8fad05fe083c04284210bf60e241d98069055e156429a843701662b3c233813c816b0e1c06880b507fa158c2ac85ed22a6) (ReplayFast.packedGroup 6 0x154032820f013601740c482750f0e1e2204dc05500ba015c01a80651f023eb418282ab068e119404d820f222626f204dc05500ba015c01a80651f023eb40c48d13060a0aac1a2833b1c2a35dc70e8fb90a76031c0a7406580ba015c232809b00ca017402b846511023a3408a88910fe1045602e854f00cb017402b846500ca026e22c83fb0839019602e80570312015444090a71d1a01947248e1d118e38da032cea10ff22204746878d08ca0a34139831100ca0edc579902f079e0d5412040659aee385451f8fb880af062402e80550936019469b809b1f5a083c68981c31a22420c7448cd300ae35042fd87871a89026e3a78d3f0e4e31e40228cd31d0e429c841406580ba01540238035013618847c08fad041e0a1418282ab06760d1c032861f0c3a190431e8413022a07bc0b385c51c9d07be26280a1877220b4414879710e6038c0508294822b09d42e286c280cb019411680551f0200d47d6830505560d14107806500ba153c2628bed1379026e032805d045a0d7c2f982230a9e2bcc3f8406580aa062402e8035035207bc7c08fad041e2d140e1830505560d141a3904300ca01ac580809b082608cc08a87870c3a18f42fb86711ca108ce70e8c9f07aa3d3c15c8422822b3e04142820f1a2637c43c382b30f6217cc3cb8223167e04520f7c35f0312126c85381ef1b0641f474441ef80ba17cc11187b10f2e062402a8035051a427415982bb0466052c0f74233822a1314579824083df126c0f78d991d0d07be3d88797022a13144888ba4822b387c08a8d76831300d47068d3500ba3804262805503de33c4227901d1922381c0f48fad031107be01a8e0d1a6a0174700805503123e047d6820f03860c14155834520860194648809b1d8a0f543bf4189806a383469a805d1c0213141a4862880bb06a402a813d006a0174701886d1a72062471180d903dd04f609e803283df38ac26181ef040b3a547dc8ea1062214ec43987c48313017402a8189040a00cc0e942058312017402a81a9027a074e3f382e2831301542f5803500ba380c7158d3910da0624019909d11fa0aec7168e79096a132c0f785a5086a38920c4c0350ece23f20b8d0a7008a041466d405d80aa01740198171076a081406c818903a63a84022879319ee33fc7dc84c3051a3a5429d80e30622031c5b2420580ba0154019820505c6186417a420580ba05c402a8189008a1e6415d80f31a01062602e872882e300d440d40339f5a083c21e803318b5017602a8035035204f402e8f0d1a6a429c1198d110ece34ea02ec1a900aa04f402e818901b205c40e98e8903a603943cc82bb0dc1074e3ae86e5214e37720b8c1a900aa04f402e824f02e1062602e81890352015409e876702e217d417190a71b0206f680284e5169505c645390a71af901760d48055027a00d402e8e050692093c3ea405d806a01543b38d7502e201747034171806a01540d4818f192238241ef879d02e106260c4805516de17b40de90a70f320acc34c842300aa2dbc2f681d3054e04dc27287711b0d074e02a8b6f0bda093c3ae41bd8ece01545b785ed214e360c6c38d7f051a01a425a831e831301545b780351c1a382470883df0f3a216c1d28e050ece35d45ed8c9102e31af470380f31c1d052e0f4890f1de63ebc387413d841e1d4c0c740b5820a338202ec9690a8d015601a806d197a34d47068e03003a381c10c85f51c020cc409e4035806a224c01a808d016a01540b8814b1f5a07a402e84651c2e38941fd8e30819308bc06481091646018a0b8c035016a01540668143045e02ec03181090352062202ac14b006a02d402e80551f023eb414e8299038605c423281bd03c60d6c19280cd1eae0e54159853b124606ba0dec0b504aa01520b8c055029601742328e3700ba325c70a8d3b016a3e0414c829d050a00d41248d7b1c6204241ad4055806a01542fb820480ab01540a581d300ba119401a8f57111e0ca412c81710b26053429d8ebb037a101a12cc03500aa052c02e84650c6217744a389112025074e2fa80b503a609567d681c31f020a1410780350296017423281a91602099469e8f5700ca0acc0a981af0fa6038a0e9c0350bf608120e5c0cd03a5052e05a805d11b602d40d4814b04aa14a430080b504aa00d406681ca84ab06a405a818f029600d4102c1a9019a10940e9c32916463df40c441cb845e2c8c03183250e7e029414186f906da3cb42e48e870abe11a41ed86630c6a0f020c1c2991ef209fa0a5c0cd006a02d40c181d3053225d40d181c300ba17ec2fb80511c623d5c31882b3035e1f6c41b8ebf0a02251a0a1c22f1646060c03140b5816a023401a40b5829600d405a81430bee02d20cfc1e902b200140cf418996463d5c44783290d220a641b782e6828717d405d814283070c941698282816b02d40a5c8930069050e7ab832916aa174a05ac035016a223a084c32505a221fa05acd3d006a3d5c47d8299035202d417185d30bf61cfc173834110663ffa05ac8fb00aa0a6401a8f57056603343f585f303863afc0d18e41210a0814105853b06de17c202ac05d1c6101262608fe90c4e2e9201ac41b006a015404280490282017405a84650212015475e810900ba02d4232803500aa060c2fb8e16816b015455780358212015402e8049006a239423280b502860df40e68e870082))))) (q (q (q (ReplayFast.packedGroup 6 0x222470f4083800a036406a80910bee03bc0228869049e020c3728e351af608ac1d140839c72020c6c240d98bea03560a580d501b1037e3888f811f5a083c06f863d0546099a06cc2df1c2d03560a58115000a03540b2805501b2385c71e8c99001638fa06ac14b022a001406a816597b61ca206ac0550352035470b8e3d0e4e32620a5c091000a03bc718808309d21ca2077c83100a9037e3888fad041e037c31e81e10cf903663888fad041e220c31e40d58e223e047d6820f0c7a0a8c33981f481230454002813b012200d47008189022a001409d8091006a380464883d501aa3814260894481ab32441ea804519e217d43b38e0b1aea11341e4882f0eee3b6c86e892a81631c441078750812301540d4813d0bea10d404880351922382c226804519e2093c6ba88311c0a406c41a879d0d7a1e3a048cb1d03d2243c55383e1162e041a02bcad709a60f1c1e182350d2d002e2268876800b00140058165022a015c58e820f0bda05c202bc729000b015408a800b018602c40028bdb00ae2c740f48091041605640be84f301260d9c2b4868280af002c5ed816501aa015c71d825d1c41015e71880570c3e3a843cc8fcf10b60acc2608b9f090635da06ace31010604146be400b82ca04540a580d90016035407788172156011467984c102cd03be02285f710d1035608a81650296036400580d5075e0f5439380ef0982239c4cb84e502ce39346c3820f1be20acc3b8416787aa150c78b84a310b20fdc3a340ef8cde083c3c3879081ab052c0b280d51c763884041824f1b0d03560a5811502ca036400580d51c2a150c3a180ee81ab04540b2814b01b2002c40686e5010617dc040cd8522023a22005c1ef00aa328c64b85430102324c26082271fe21f743e88c9b10ae32846898f811f5a03543c68c81050a0b74070800b02362aa206cc72902960c2c0a58e1702ca06a408a813d01b2429c274414b82ca04540b3814b03a607940f780450e4e33ec1078787107107be0228c7483cb052c0e9876703ca1c9c0f78d7f041e1e1c6ee41ef87aa0ae468986c70bee22220f2c4af214e32020e9c1d30ece153a0e9cc931aee1dd43cf86bd0f09059e0b2811500aa1aac0b387670e51059e70b8c990e4e38f46898d7c82cb045401a81650276059c0c4cb1d041e06244278e04831307a402a8afb006a206c0c2c76702b1059e0b2803502ce38446488e05098201147648f1719e235d442c8e8307a2124c46441678276059408a803502ce35d43b3881282cf00d464883d502ce3eb42fa81c31c163b6c226820282cf00d44964165806a04ec0b28e0081232c74105820f033e02c4002809082cb04540b285470ec22c740f483e1000e314a0b2c0351026052c01a8e111922381412785431aea1eb42bf414b835204f402a8ad709a60f1c60e83c2827700d4703413792ea42a40314115822a00d40368e02822b00d40368114822f00d40364115808600d465e41078d26184a061c1e515ed0286309841f007d026e25a806880e7033c2b18165095901761468227098a0ee4767882d0a761e5c3fe80c280af13b4877877480ab015401a80571a6a01b4042805d0c9a026c69d8aaf1a6e11940c282271fd2351476185f7020d017602b8055006a34d40368d43155e34dc02e8d3b030a089c761811680bb2abc69b8d43010a34fc02e8d4722da20dc3e08c7900e620f422483c91a7a0ec41788b1c80e745b43e08c7900d20a144878d3c80af015401a807300da02140508aaf022a04dc23280571c92387471b8e4f0c2a3af202bc13b00ae23c47c7822711ae406476183d50e8904ee1469031040a385209bc11500aa00d4039806d010a0284557849b0ac2277c7e58c5d176e104406585b90826112423681371c3a2b3464f814b1c8104de09b84c5137a0ee480c82230ee904de81890a720f5045602a803500e601b40508aaf00ba045470e8e37044e090c46b80031b060f540038c9e822b01cc050811500aa00d4036805d026e015402e85fb017e089c7618380826f17ec09b8c0b0c4e235a09bcc971c721f0415d862e822b015401a807300da0284557805d08ca38542fd87d11c3d028601a805500e601b40428aaf01361194050811512263af471b411580e6015401a806d010a2abc04d80a108ca015c2aa88d7047a089c1ea8ec3193604dc65140a19c42387470c81371c29026e0bf805480e7015401a8e0d013601cc042903501422abc70084c5022a3af47024115a0123172050c03500aa02147048e0d1c221c0409d8115014216ea09dc03500aa383464886c9022b2abc7004073813600d402a8cbd003a01cc23c8e05022a380408ec2271d0e3f1a08ace0511ca40d408a4073806a007404d8e0d00aa12340398e05023a130c75e8e0080e700d40398e01098a26f42098bd8823b32f4702866705da045608287d480bb3f2c2b0805c81430a144878e06813700d42c24073806a0472032c0351c01017632f841080af0a34032405580aa01747c080351f5a0c141558347168a015c01a8e03041e1e1c320863d1c5a10dc2fd85f70cf9017601a80571c0621b47158d3900ba384c0e98065898a220484e813b0d921e3403980e080af017402b846500ca34dc1fd8d3a80cb017402b8465006a015402380650c423e047d6820f050a0c1415583470136187c3208413022a02841fd8e36822b) (ReplayFast.packedGroup 6 0x68c0d2827902b23ce40e04055829617fc0a581710bfa005c166847911e240d41c2805520622abc086856720ae093c0a68449069e406202ac14b044e22aa00bc14b002e0e1201bc5f90739005e0a585fd029605c400b803722ba052a01bc085001207642fc8efb1782069401b8403085205ac17783c5121a1a547d7403783b206941428bc10bf20024042803700ca25640808119019208c489e82b306de0264224846100aa133400a848d0b9e09c43fb8e83005a055a08cc1d900ca2f042fc800902fa0704408839c820307644ac80650bfe2f042fc8009010a04040be81c104620dcc408890d06fa0c3409481190a0617542d584db0c721a5a080c00901923a1c0ad837c8193408448686a30f0500de0ec81a51df6021406481d900120aac18382fd03ba00dc12d9056819305fc0ec81a51df602141be802991561a1c155401782e2052c8af80170192040407c85f902ca141c0d282cf016600a41418aeb06f904062fe814a8193005c0a581d90bfa03e200bc171029617fc8af80850bf217f400b80c903aa061409781891e3a3c6c08082a101a2236c74f86d12286137c1f587170a7219842ca418983aa25d428887191d3d0616084889f1fde0cec28840c9829605c400b915f010a23040a58f1b000239fc1188594802f457c042800903b22f040b280c91cfe005c810863904b610320b8c14b02e2187448c417d9ef20b6c4ba41719be6052a0b2d15f12ea2f020a5c09319123754875861d0c2a37346e981651b9623ac0a541659baa18746e690eb02ca059e23c8dce82cb089c24d83af1baa18546e990eb03e63a1c6728457176213ac513414b88521d8418a413b92b225d40d181a7054a144209bcef71cfa3a4c5fb82290361045608a811d804a012208bc49b017d0456334861f0bea3912077c313050e09ca05fc5fb011217d405f809b115e037c0778e4305121ac2077c09b000a065a06fc5f5013600146d980bf013617ec2fa802501be13447128e430e5e391206fc5f501122abc66285f50bf6390c2fa8089017e026c01280410f52381c67c8217019a3a1c1f240d9800a347a044c7e50bea38c404480d9013617d406f8005004a36ca06fc4d1181634f206cc09b000a17d416a80250f8e39143988e2481ab00146d640c38bfa374204dc5fd012717d46e840919bce37d46978dfb044e37f455f84eb10b23a0c3868c8b1d0e33ac0e88c0b1bdd020e6ea8c891ba60cfc6e540758f821f6c3e781c909523ba2036c223106e158c3428df709ca12d43f1406781a207241ea8537076e12d47e284e5049a2324159882f207e3fb2030c42b08b5015646185490715012600282d4806b009400282f8803b0a1404d400580c2001400e8085006a0124036805500ce11dc2fa88f080cf17dc2fa82cc80ab018400280490bee00d400e808500da17d4166814113be15840658411203211243a087748093019c137805500ce024c03a8d451c7202441138ec3009101d60338005003a01540498aaf0185019e01a805500c234d470280671c0213047f4878e80cf00d4002801d00c23b447b784b5079e251202ac06700ea09bc033805500c217dc03a85f51ca20244680845712d21d64650405580aa001400e80610bee01d42fa8505093600d470f835719e6386c28f858b09ca41ec76b8e2080eb018400285f5006a33c4705900108ae024c707851f08d635d43d98e1080cf01d4137808300ea024c02a8005003a018403380c31c7202441138e888187001470a84771c3d01d601a8055000a007404180611a6a381404980671c1e01d470040938bee0182041c055003a018457d8005010a14143b3819f0bee020c1378091a14e3612041c0351a6a38046ba8c9107aa383c15f86c680db17d481a40679da210d414d899080c3001401a8e0700c2390c23b817f1c61018600285fb00da007404290450106001401a8e0700da38c40308e1709ce019a041c0351c0e126c8538d7d1b323b0a036c0050bf600740428aaf193241143ad8e1680c300745578004803b00d4036801c80af36441b58baa803b018401a801d00ae32f408e8e0480cb030c09b4061806a018465e86671c01018601a806d0106045c09d85f5006a007410c80650bee015c81a8e0500ea383a02bc13b006a001400e85f7020a033c3df4005800a34e402a8057022a083c7d680d500c2001402b8115041e035458e81a9027a17d447c8d371a8211343ac8c7880c3181c28a4057800a34e40028d3f01aa015c04880051a6e09443fe8819121e17dc1428b2b1a89015e048800501aa015c69d86e50975015e08a805515ae2f3c0028435101e17dc0658091151237c4030860309a62a2c02280570cb616cc2db809319a5015e57d805681ab001469e4091800a020e01a8d34800b024400280d501b1001608a8083041e02443c380051c5a17dc08a8083041e02443c380051c5a024408a8083041e3e040d480550bf6037c07784ff112a39e40658df105661afc69485af06ee1d22077c115010602440028d131af103660028e231c5a21ac3e884c11c25020e0488083000a0354223890881ab17dc0414091800a00d470140839c4a001608a8055000a035404187111f5a083c303863c8107045402a80d501b2020c2fb82e315f6024407781e9029609bc70f8e391fe2392a0a5c18502e103be06a80d9010617dc171809104de)) (q (ReplayFast.packedGroup 6 0x7cc7648d3a8043008468840ad818600240098200810f457c2fc8189118101c6026809d011a01c201cc8eb01a215840938ed7014a00e40c18ff71ff214945b589750a961902038c07b004201c42e785fd1ad901c604e8071010e002406188e520521892043c5fd00e2126c03d80bf21d501c604e804d010e04840c3406f834a069c1068510809b022403780ad0186002447285fd0c4a0134032807121c902b606180090eda11e482b84490cae00840618d771c2a07cc4d7406f8162022458680ad0112030c004806f079e0f5470980bd1c4901be88e86d91f6e20d42f4879d09ea02b40618e03071a0af41d3828501ee1ab41978f810b5210940378138817b076c0c940b1804235e2056c385011102766f98088811f01ec6e5408980f63734047808780f643ac01080c31ada02244388ce508c63c3c633883d0a76372c0438dce811301ec0618b8f08623a9c2248bd90a763ab46e7408780f600840048edd1ad901ee043802500f6019403d88ae810f036403dc04900f600840438025017e173a043c07b004a022400481c909de009407c80bf00f7009424f80ad013a009403d800900ea021a03dc0c318ce0fc41a584950cb201ea043c025010d02b600481c9004a00845cc82b902fe167204ec025091a002401285fb013a02b430f85f5021902b62fa8e5e813b030c04e8009004a004c05e409d804a123400481c9004217ec2fa8e5b013a362460c8e5c813b00240e4809d1efe383a04ec0211ae9022e25a80151649021e3f2862480f7030c5e1842907e2022c32481ff06960ef41ee872480f31c641554071898202c2010c02100e242440618567176e425c82b8479018e093c1238177017e11b2038c071001201e41c2809d00f60724049407b810e07e4004807103321f3c010807b018602b43e085ef19e502b604381f9001201c40cc87cf004201ec03c8385018602b43e085ef1b9502b604e80210186032421880ac8193030c010807b010e07e403885ef001206643e48e7d0ef23a0c0208135197d02b65ec80be813b01ec0388021001201e41c2808703f2030c05690eb14b61f2474187791cfa04d42f7862480f7008403c838500f643ac00480df00e301e416a402180f20b5404e80250012072404381f914b61f2473e81ad043e1de474180c3002603240758fd300e200841e78c5b026a1b0a075c09d0012037e0e4808703f2296c3e48e7d035a087c7418b9d05660e0a064c425025209844bb409d80f20e140ae8079070a024a043c07905aa032403c8087023a02741c2815c813b021c08e809a810f032404e800911f217f40a081150a7a021c0aa40c980f2030c06f80a90192319c2148bc3042a18fc2a8848b06c60eb2064c079013a037c0048385011e43ac31281c901920f54872903901f1037e0bf80be811f030c025876d011d03260268008813b027403c814b02ca123409090e511aa030c06f86250852085403280c90a82103a06fc0790296059404e8009091a048487283d511ae019204ec14b013a048406f409d80f2052c03d82d50bfa37242fd80090392030c6788e0f013a32f421880ea813b002404e816b1c0201341ea8e050fe62c0a0b5c0c3085203ae59e8e0680f7030c004801300f603aa0b2c04b08f202340178dc8829701e4061814b11f20cc44478f570c620b1c40f415d914a37320a5c07905aa125c012809a80f323fc03c40b18fc2002203cc0c3000a00240098079010a052c058408f811e0022058c0790186002400288e521d6023e32b8dca80f3023c0618005018e0024009814102ca01e4107818f1f023eb40f186df02d605741ad817502120544155853b0aca00542508dcf096a104c0588009058a0f54251416b829224da03cc165000a050404780c302d6081c10686df00f105ae0028141011e059406181a303c61b7c0d38079068a05240974079818e01e41ad4165800a37420acc5650bea0d820abc51b0866062a08cc5fd1d21023e002808f03ae079c6e8410f818e043a047c39907420e440618005018e3eb408c8157001e0b2c8af81c10bfa08ec047832a82af002400983a1072232e40ab82370252010467241578012004c0a5c0eb025d05062428dcc825f21c4672411981863eb408c80050d6504a63dd8f3712ed04661d08391001e0b2c0e085fd049e08ea086ce69010e39da061c0c30bea030c2fc835f0282012c8448dd28187085c1af804b01864112080c9590a1e237a078c4f50d5d03265e1842901e1012e002804a80ab01547fb84b080ab12c42598ff916d50026004811d093e05fc02a8089817e439202ac0c900aa0ebc0448065181603e623785f7073901966a0861b1a8d015602a8065019302fc47c406580aa019405f862480cb02fc0a0816b037602b402081cc80ab015447c814101f2100c3124055892e015430b80651936324c05ec8d906d101963f28061820a2f6c0c04055994638842018061017a01045ed8fcc802f032c27c40098296005c00485fd028100260a585fd02960154015801702e21d1400481d900ca40d400185ff1df62f040d282cd0192070479c8257155e08ec818837506ce089c37e856111e10326142800305660bf413887fb0f8623c462e80cb07f24082032c1d90a0e00240018efb034a09e413d81c1036612aa02ac01702e2052c00685fd0e8a0154278802f03b2457c45587651de6) (ReplayFast.packedGroup 6 0x1fe45598d6f049e430a037c02b070a01443b6806e80ef0af4086406f9bb213ac38a86b280c700ac1c2803500a2117c05f860080a3014400a84d5006a018c4c881ef0d3d014602a802b070a00d42fd85f7015200946eb8df51bc220940b283111a4e023c42e81770986413201ac05500560e143b686ab170215945a584b500de01442fb85fb0d6e00d405486fd0dee375c18886ff0ad63782037c11d04050146355802b00aa0ab45c084cb08722d2c067838517b6093c0bd850b02621dbc1728321064e17640b0843d18b6087430686050c120c3c058402b80ee00ac5c084cb1696159406786ab00aa17f42ff85f902d2014442287190b2605343118327040e18e403782af0a2208ec1e082fd0d0e07041f7800f0bb205b2015c02b00ef001411440638bc216fc21980a3017e146a015c5fd00ee22ac01580450bf2018c193815702aa216c3b68b0d1c56388c55f8d3880ef01542ff85f900c60c9c0ab839307220e3c028876d055603141158707034a05342198f1f036e157c0a28467012e1092031c5f900a217fc3b68055027601bc1428b45066a0e6478980c500c60c4403b81550ff209cc404407782aa1fe41398e0280c708ac0a6863903bd01560668055021617f478d8545010e00ba02ac055111e3d5c17e808d0652018c052881d0df20dc403b8091068618dc13182b1222a063400a40918c8218f42488ed480ef3d5c194888f05fa018c40e86f906e201540178077017e0b8203bc88f1eae0bf4108806300ee1ce43da849d056101de19480e9111e3d5c17e805500c600bc06680a9004a022c03b82af048a3a1c0fd407785fa0e6c15887110459018e0488005011a018c06e86b280c7015444984df019a2c8c4478f5705fa0ca407380ff0bfa17e478d858f15d21b4403189750a22142438b859302220fac0a685390abe0eb40df867900ee09aa07fc005011a37340e590c281cf0014046889d0d6502460668b231126001402a888f1eae0bf407380ff113a04241ad809081ff3eb402a80cd164600147ab81ab1e36022c05f80050c0244840fd40e7819a001402a832901d2050c06e808b03f5029602a888f1eae0bf419480cd17561bf437d80a509be1c5c38c82b100c604f40b08fad02a20d6c07f85bd11a210fc07380e909b21aec08883eb0a71039e05f80e6827b0ca4066814e80ab0ca406685730aca015437d410b84661ef409e810a8467223c7ab82fd065202fc11687110e3208c40468219056108c600282b0845b0b8435c86f88457028c1e2858115b108a63b68219827a1aca10bc4ed02b905ee5c08b4b02f6132c28542159c0e00142fc8dc8841723b482983e8840b0afc0cf40d981b234720fdcdcb191235b47648dce8283050484a8dca8197349c6ea8dcf0f021ff47698bf517e20a2482a816b04e60674175824b06a207ec8658dd903b235b485080cb1b9606f43f440cb8ece032c101cce5040301146e641f5a0be025483b819c8197032c7448ce500be21c20f9c4bf02e107be79685c683cf1304071407380e62f62068c0d1037905ee067855902f6054209bc84b01110026004813683cb002429741e3801219520f0c0090f8d0776004875a83b7002416141d980121d5a069c00901a5074e00487b883a3002432e41cd80120d720dec0090fad06ce0048ba4835b002436e41a780121b120cfc0090e41027e004809e8333002436a41938012131a0c8c0090b99063e00482f6831700244f24189801206420c3c0091559061600490748307002437141818012436a0bec009213905de0048fb882eb00244464171801226f20b5c00917ed05960048e9a82bb0024445415580123a820a5c00911090506004840482730024319413580121ba2094c0090ca1049e0048e92823f00243ac41178012234a06dc00901b5045684d879501110436004874a81f713141458ec5105a20a43cb87fd10e6426c070827304e21a3408f844281f300243d8401d85f600745be40eb8722225a06fc0090b35032600487ea8187002477c40bd80123d32058c2110c7d02b60eb851112ea0f5a04ec0091ec100de0048ef6805717fc0158cf7006e0dfc019c0091fd100ae67b8d010bf233cc004802b0e1200cc1e28429194e010c68340959d3a023e0048880811300242f9407180123af2010ccf90bee008467e85f519f100860048cf900e217e467280211dee3a0c73e89690112343c48f8ce1036213d4016864f01a502260388cf90bf233944b48d010ffe336a038c92100e2339203dca2b09921b4a038c00901a2001434582d480cb13d415e88f4809b002441540398ac6033c5e78bc300be0252010c0210bf200e468581bd08f233d201cc5fd004100de2fc8d0c8043047401080cb01a2336467380390ac22edc2088449009a11b42dc86fd062203ec01b8cee809b11242b0811d0bf6197c677834f0df900e608e80390bea33aa01cc11d004200e467780cb19b213d4674900519d900e608e80378bee33aa010c11d13be430c6744009804217f401080090c3a1cca010c00907e601ec049815c8013008408b80210bfa01ec6e78009013a013401c80d1024e3b5c25a84e51ed6027401c80c311d600842fe808e804301ec010803721d50086010809d009a0224278802e8043008401cc07100f6432403240218186027402680390186013404e80710012224c05680211a6e))) (q (q (ReplayFast.packedGroup 6 0x29421240878bee3962013c17f004d01560658dd2804f01540138c8900ef02641014055804e0184002814500920ae402a8065808a31e404c8cd2804f0184043807700121aac0098065057201240e48b99035e1f6c41b82230ed6139401381791a6d01963558dcb07aa349c0328a2680ef01840438077000a375c0738dcb1a4e0a3418f84b5022901de0a1810d1bae01dc44d8dd91a4e03ec6e880f31b95043615c811c810f01840288dcd0572021c0868dc502fa348a086c26d021a249c828411d833e0122043c06105721aac3f380a903922e647098f7f025501860a48d7904da01846bb80871ada00e41c2406180c207746404087800a359c03080871901018608e81491af23604030813d1aed04760ab83851ada04746c38013019a336c2c5889882af00146b14149829200146b68045014a336a0a4c3851ada05240a14087834e344200bc339002e1eec4bb81ed09fa15645a3406788361aac2fe80671b961aac0338dad0d02384c0638045016a021a033c0090bfa019c082813e80cf019c1278008829b039c02280b51911019e02280208013026c0cb85fd001205343f380670125054636786931f8a37dc2ac850a80cf019c0228021029f17d4067414d8d561f92004c7e70bfa026c0a185850c86024c00482b9029334440d38045019a336a004c01f00aa2ee406480450011026e002809a828b36bc6bc83851b9a0ae402a8d38828701246ce413f9b9a36bc0338c94827b00dc741883d17b2158c2248413079a2d340b8413b84d2126433d41318576015205ac099004100d60128e3b006a00940af4035806a0094717802500ae02240368e10806b026401280451a1200846828289006a02d2096ca1d011d04ae6a985f71ab5046e7e88723108d04660478e9d03fa10640d6819d0d1205d2088c2cf1ea903fe2ec85e701fd042e05380a2821302547a2410181323392000c00105010076000801c8107000404140ff8002454a07ec001120903d6000829e81d300040e940e7800206f206ec0010801035e000812c819f000413b40cd80022082063c001033103160008576817300048ac40b180023cea056c00109c102ae000884c814f00048a740a5800222aa051c00117dd02660008e86800700040014091800209fa045c11d156d01fe35580be80a300146e6403d801e1172018c66503b5000604580008037035c07a400180021ebc0284001811601442fc80ab0116024401882b9014606c40d780890386087c018805109da024415c8227000220dc3cf83cb203611c407a83cf0892058c03f811b0036026401e8c76814739f401b409180a2089c0668e010117014406d8030810f327c3558c9280a3033c0668e051a7600c402882b900aa01e603c8db080a301e41b2914b00a234b203cc005229901be0ca838480c74594047405d9802023a028d05d00a206540178dce80af0ae402a4051851200c401ac2b902d500c60638031019e01440668035000a35d46bc8bc9003e35ec08e8d671a22361c02b80bf1b0100d66bd80511af200d46b68d850bfa1dcc6c04057851203e40b5818f039a3f3c3fe82b5056e07142258451097a12e407787a680a3033c0284055851205aa028c86f1af607846c240358bfe35b2018c0cf052d00ae46280bf1b6d00563858fb11bed003e08e805500a20054018800f0bee00d46eb8057005637b4275849b0116057202bd091082612fc02e80331a6500d6007811d00a200542fb90570ace00d202ac00f0bf2015408e8dc880a317e40074031801e17e408e8030806b17d433a403182ce0052007c11d001e3742014c0051b55003e015800f019e0e1401a8029035200c405c80a68063089c4a64029801e17fc063815b0061003e02a802908f200bc0ad80510bfe425c2b38031001e120437d403188f242442099057089200ac018815510b6015c6c98453225e365a02bc0371d0607440168e6c806300dc0b88e8308a63574477402980560e1401a8029039e015c018402980aa0e1401a8079041a018c014870680c701bc04385ff00c5021e02a8385006a014436f80871d0e1a1a043c02b0bba119448881b280f301541c2808700a201e418886df03ae068414281550ff209cc7034087806a00ac0e7803080f317fc1c28bc100c70e1401a802b1146109403180371d0617744a389111f6d018e01a802b0d0605cc2b381490d22164c1068090801f003c01a86df064e0c8416581d70bfa01bc0e0823b1d0e1dc40878173025604fc28181611091014610381d508f900d602a820f1f5a3e0402890ed1e26075436f803505560e3c08c80ac806b3eb40ea820f21da018a00acdcd0d66021c03c8015096a0fec0518079006a373a03cc02b014a374403c8dce814b375c25f8033144d028e29d85650146375c0c08dce814700ac2b2808b0aa6005480584db0a62430c38180fd03f5021e0158dca806b00545a584cd006901e606785f702b1015e1c285f90e2200540e78207041e00ac0c6911512b225d436f80570df2154c39e873f0b86179c26d406f805617f42ff8308806300c400a40638e22040428a86f90e7e3a42028c055070a12847c086411e2601e201ac711175636442da86b7067a10fc638402b823a0144015838500c6375c00a84b5006a00cc6ec403580560e1401a8dce80c7018c02a802b070a1db46e68051006a01bc6ef8df902aa) (ReplayFast.packedGroup 6 0x33c0638dd080e700140528dd080c3018470b8e3f19f2003471e805b008a13940398e2480c3018471f80af1ba2001405480b71c4a01d411c8cf9044a02ec64c8105004e381c060c06d011102ee00283af002607241ea83eb03e2292203ac0611c7e02bc6e88005015202dc71280cb019e01d470340b7882a11340228acd0167033c67c40af9c7e01840528cf9015624442cf409d8c963392030c00d1c7901560068dd2808f011c030804300aa04642b1806f8092373202ac0610bf20152030c06116fd011e0238061896a06b2023c419013a018437f83d50832011c09c81f903fa01bc64c8db3000a2f046e8406f8bf217d40548005163a3222030c06116fe158c213406196fe010c02a869d050a01bc07c81f700c101be34e82850c8600e407c8ed3204e02a47c3821480c30b5400285f90136375202ac5631c49011e430814a802b001445a800d801a17f400a8093001b00540068dd10156011a006c015001a17e445d400d8bf2015400684f5002a35b4082804680ab005400785f91bb5003600a800d0bf23752006c047001a16c405a4047802a01546448015008e372c068800c80ab457402380e7015d011e02a80470bfa0184054405580de011e0068015116637346e885f51baa401444d84e50bd610d432940238402008200ac01501820acc00685f5006e39f40118005001a17d405480c7001e026465185f5193a17dc650824f0ffe0332018c0e910be0f2200bc6130bee0c0c56e80170003054400040238042011475880f4802b003401180150bd6316c1e78031086a194c27280de8063008c00a81bb000a00340598db2802b008c0068005002a02dc6d94015801a3fb4023803102961f7c00680050bea02a4063800f1fda031400a8285009a07e405d83a90cca015404c8c9d192a401422684e502520b5c10d40558352003401080451c5214b422b81da8063003400285f50152031c0078e5319460264010808b0176115c0184047800a00342fa80a9001e126c0238e211a8e031c01a8ca2808f003457585f50bee001405483111fda0a140c9804d018e07140238ca10132008402a8556808f052c77e8681008e18840838099193a1cb41cb8135066e2f942b8410782961f7c00680210ec6011407ac0551c51008e01180c081db1aac11840c1800a36cc00680b780aa02ce7128045018e033c0104023800a00342fa80c51fda003c060802305620c1c2fb8045008600846678cc9199a043c3ff8cb4804703040068aeb064603147f685f50166015401181eb0bee03d433b800d0bea003c074814b008a010c1e787df0042333c6648ccd0c2602dc2ed8151043e25da060c00d15d60c8c0628fed0bea02cc02a802303d60c440078e2f1c5203042fb80f51c5a19dc1cb80e90a760f3c0838df68183015469c800f001a03147f680b3000a00541588e2b074207941099112804700140d4800d027e0014054804318da3324655844d004502ee00285f501520a14007804d03f23a92059c055084a02cc02a800d0bea03147f6800f01761aac11883070bee043c0608e2f1c5234e47168c950bca35e2060c055001e22841f488bf0086251c66785e5199102ee02a85dc8167015405986ab0bb902ce0068aeb064603140f58055000a3fb415883a1060e02640068021100e172406083e1007d0216611814710a90186006806106460442030c00d0176457c4ba851103450156090800d801a015447f8026801b015400680610286009c0288767000a430a030c2d5000a0214065812e80ab00340148ef0801b01540308e070166382c0078e11001a33c4800845708d61e3a006c061001a380407683d501e7026464840ed80c200340748e0081671614030c00d00c21f9401385f501ce041464c406180aa003401c80cb004e039424d8e3f003e385c0768cf880ab06541c28dc9012601546e8400d801a100c0698e03008a0264678400d81660454030800d075e04740798045116634e408fc1a71929047645982028167018400686ab01650456030800d0d56032c059cdc900c734d46488e0d0392018a030c06f001b045403085ff001901860558114801b003c3558115070a047408f80b300c2000c00680451241047e2fc8114823b23fc08a40b386d202ca08ac8b3009208640a1410d85620002030c0611cbd03ee0028dc881ef00e46e440ef8132328a02fc1dd192100e6013824f00aa00140548039004e017c67e80451c5207740828c9c80bf017c00f802701ca126c07b80ed844a115c04480f9029602f406181db106e1ff43ef82bb056e0ad40e2875522c60f240f183d30b4213dc43388430dda238407780ec81ef009c67a81dd020a31d202fc027089a0114082811f18e9015601c85f91baa009c02a824f19c901560138055020a322202ac457023d00e606580d3007202a402a805f01e731d467981c90d5633fc0318cd280bf00e405480d300aa17e407986ab20c2011404780411d3a066c0e48c9500be31b2079c2090316324a02ac039015217e40798dcb1166126c02a40f38bf2080a069c105004d00e600285f904da372c06590c300720142065c767004f01842ff802680c301840138385019603cc15e84f5000607641428a2f034a06e40da80f901a6049c3d0872b062203dc0b1837881e709b40138385014a03cc01c857481e7009c0558e1f01ce3282065c02702fe)) (q (ReplayFast.packedGroup 6 0x85c276801a8017188482f800a805b000405f4029800200a46b681051912373c1ea81171a4d00a60008dcf1a4e009e2608216803b0004025876d00fe00bc054801d004e02346ef401d80960072013c2d5004e003c6e940278c4202346e4801d0047372c0108d26803b0bcc0fa40198002035c00ac01501323254127871f1901005600a8019003a3514010c4c100e100760008e38803300040f080d6802b000400a809916ee325c00f8017811213ac41b8ebf16060f3489784a50a3211d42cc856d0e09005604c8ca0801b447c0028d1f018e0192004c0011a75001e0828c78800300340038023001201140008105002a048400b4015802a001a000c007000200560bf80188003001c0228023000204842fd8d7901e2155a006c0d30012008c000800d18f204c4485400d8046002400081a7115d001e0048023000e00846788027020a334c0d38c748013002416a400b80aa375a004c09b0001001e00580070012032c6e4400980121a0400580990ece009c00a4009803a002c1278001004e0024706400b8ece000404c8007001a002c002831f05f612d41428d27005217d46b84029800a001c00080890f2a426c2fa8c8a8017002c011c00701260002005c0990016001c0118dbb01b2359c64182530111008e00080c7029d003600e800b0132008c014802d001a005c6d7402d9b5a387c6bb8205192500360008067001a0224073822318f2326c5798c9e805300740038dcd029a372a011c007000a007400080670132014400583fd0a76008c6ec84f51ad9008e003800d0112212c0a083f7191205bc6e5401d925e000200ac0630051002e2fd8000800f17f4000c0610bf2001c0008f57002a002c00080071fda007435582a1015200c400e86ab002a020a00ec0150016003400e80231b9a376c6eb802d1bfe37a40918c8c8047001c00280a9004600d200ec0150002001c7f6800d003a0a640548039018e327c651802d193500e60068ddb1bae00b46e9401d800e00040628fed001a03b41588ddb1bae00746e94035801a38bc713802d1c5500560058077001a001c00080c50162002c00280a9002a02640108239047e089422b8ae108ae00040038fed050a0034022804d03b618b47134015800e38a402280b48017001c00a86ab0016030470d400b8016012c00a803b000a018435580070bee02a424d803d004200e401f8e21006a351a01fc457044a001c23580c11c3d00e60068038807b002c00a803b0d56003404c80398072326a01dc005000e031c0544039800e324c036916e802b002c00280a90096001c01c803b00e6396406380ef006e1edc00380150f023bac010808b00b63ac435481e2807701842fb803b000e012c01c8e55006e1ffc3db8d830ec6021201dc007009600e4006802d006e1edc0398e4b0ffe1d8c0428d7e807300347238e531c9e00b600080071fda0a14575831100d21bac25a853b16fd002e6ea84791bb6001c00583ed010604146b68101011220dc003800108ae16c4272802d05ae3762005c00d1ba611e46ed8007008e32e43558dd7003a210469381090151001e0038061007200ec700800b1c06017c0308039005200947088e0b013204146788d7510a21e3a01dc061007200a40068e09004a38443558e0d00c634d4380808f154e0a4c42e8b50800f01d407b80608003018401c8007000201d46e4400b80c200e4705800d1c121054022844d19e22b3407940078002018401c803d01520acc0038105033e3242003c00100c201d42fb82e4800300f4003800b0152000403a82b3017a0224063806d01ba0822005c001000e01d40608dca8003001c03a8001007637340068dd31baa372c0058c8880770004003803d015200c600b80238046031c6494023801a039c64d811b1939005e0638c94800301d403b8007011220dc00083cf0061000603080170bee01d40118303020a0002011c061001a0acc06481c30c26028420f80a706023b8c09940178566003400380c90386022441b8061002e008c164857d016e02e4309813b007d008e03a803d012e001c030800d004603fc17383a106063e42011c007015e183a00bc3cf0a4e0f2c27280a2800f00f405480750566018400686ab012e008c00b857d058e01ec06380c9038605fc05683e1000e00ec20f8612815b32540228085849e008200bc0610bee1aac01e80a900ea025c0118025182e0b9c04283a105fe0c0c0758089106e05fc0568045002e0082056ce2d1c5e35e43ff8e28812f0e3c1c882d105a60432011c0610bee008a02ac0951e8a349a011c02300ea305c173808507420bfc18180eb02fe01d404488371b9a0114672801780c201d4006880f063e133c02a83d917d2005c20f809680ab0184006867b0ca6233430940238d5601d46eb803d01520034693810920be0fb47458022807b01d405d8005015a1aac6eb8055003a00f46ed40ad80c202ec0028075015a373420d80cd05f60a7420482d105a60ff429d800501a211346ea40d1801a001409b8140819b01d40028046815f040c08540ad8176106c0564047801a374c6e58047197102b605d8061019a07a4039822f00f601d40068765015a0b9c07f8393015d033603a80050107003404140bb80ea018401c80fa816f1ad436680a2815f07fc33d85270c2501d62fc806080e717dc030c06100e602a40658e07014a) (q (ReplayFast.packedGroup 6 0x2ac0828d6d09da37440c2890f1bae0a141508d271b92130487f88ba801700a400340018002000c03c40078002001c0058cc30002001c0018db1000a373c02080a519ed002e0008007000636c40028dcf1c2a029467b8045155e388a004c001000600aa003c0071c2e011c0018db3000a23fc6e84007800617e400380d51b95001e2fc8009001633940058003001a01bc38f8006801b093c0e88d6c8017000c02440098012000c557804500dd002600182d5000a21c2003c24f1ad9000e004804b0002004c0038003032a00bc0058025001a003c0088cbd199e33042c48155033e216c15982b9173e120c4a3401180020654017800b001e0724003801301f2023c02e8ed31dd63a341428a5b00a60ee4021801103e612d45af8454801f004c00780030a7d004e0008195005e0024003801b001e001c0ee81e11cdd003e000800f0012001c0ca802f0022006c00b8013000e000c655804119a634f42fb8014802f003c0088021000d00460048007000617740068332801f00240038003001e177407c8797120609741448cc1009a013c0f3400f8132001c004800311e600847304009802202640008195005e000c004800f0666002c481811f0002065401780030012003c199800b12060044021820b049e32d2008c00f00061092007c001002e00440ca802f0016001c004800301f200ec7698e61001e008c14481a71249003e08280db001e35d200bc031000d00460038031000202640ca802f00160024001801100460a2400b80f9034e3b4c4924017800202640ca802f0016002400880030046069c64d400f807e23da004c00f0002005c0ca802f0016009400c8009008638ba004c001002e0654017800b0012001c001801d1c5a00d489785f510b238a4212875f049e218c4a3401d808600660008017032a00bc0058007000600946678cc1199a0e7c05f8cc8802f000405f80090032138c0008007032a00bc0058c31000633241d7801f0f52391c04f8016803300040ca802f0016001c0018025003a333c0078ccd09d609f465280c700310076003800f0062001c0048003003a2a9c04c84b50066044a00ec001000e0654017800b002200740e4809f0082392c67d84ef085d007600380191942326c46e8c748023000c0168c78801f17dc004c001032a00bc0058003198a01040078cf8800f000471885f700020654017803d0015000e0008195005e002c0138009000635ec0828c970392067c0d3801d00b9000e0008007004e0654017803719ee000c07287691c62311c008403780020654017800b004e002412780d71af6072402c80c71c09009e0138001032a00bc00580370392001c06d8045155e32540828d78806f00040038195005e002c00f80390186009c0228037044a34e418c8d40804f001c013819101b617dc0408d008073001c01381910071009e0008195005e002c012801f1a7a009c0288e45006f00040c78195005e002c0a580370186032402e8efd1d060d64110807d05220a3c0c48b6d05822014401880b0e9a0c5c0c140518002001c0ca802f001611fc082804781b635f2013c001032a00bc0058027039202ca013c0011a7a063c0ca802f001633e4703800f818e033a003c007001e00040ca802f0016011c02880f90f2e023c0038027098205c42098055143a015c144804d01c607e40a9806a80af0414648405580020654017800b02aa216c3ee84c102e215bc08b847b02ba165c28980f90f2e007c5e48d75107e063c144857b034e071c09280e080a3001c023804b098201c4006404b801e001a013c027000f44c40034027804e003e0008195005e002c023801b001e384c06e854e804f009c023c0070002200201fc001032a00bc02b800a800f00040ca802f0016001c01ece3901f23b4c775803f007a325a01fc0010132041467b80f11af500f60e4819f1dd22d7c00ec2b3050a0244702400780020654017800b004a001c7108e59003a00347178e11008a0aec681819f01dd00760008195005e002c01280211a8d001e00e803d000e35140008195005e002c260803f025a328201fc105042e3612003c007004200040ca802f001603e469a803f18f202640828cd30dce344201fc001032a00bc063800a800f00040ca802f0016090c09882bb033e001c688403d80020654017800b001a00f47168e03026234e201ec731116e351200ec001032a00bc00e801301fa006c403401d80020654017801d001500ee4998cc6807300040ca802f001600940434035896a00347098001032a00bc00580c7192a2a9c712400d806a130400680331a55003612e800c806b003469c402d80020654017800b1956027c69f402380020654017800b197a324404f8e08803b324c0078d368037002c69b800f192604140e88d76801f069c0638e00801700740118dcd0036002c6e98dcb001e00b4693401d8046373400d800b1136374c50c800f096a0072011c0350046006a01ac00b1ba6006c018c155006e216c74187aa805b130400ecfcf1bb5006e0008dce801700046e7802d1baa002c6e6844d003606246b6401b80163734022801a801700040148dcb001600b46ea8dcf1ede0f3c389859f1ada006e127809c801700040168dd50052372c6e78621032a417c0fa8dc9001600746ed8d27012a02240aa819d0f3e17a41428091056623a46ec82d91ada) (ReplayFast.packedGroup 1 0x480050016000c00381b30006000400384c1030e449a001c003000e17e4488400380060b540028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32917 : (runProg 6 (evenMask 217) (s32917,get4 s32917 0) p32917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h52 h57 h66 h74 h77 h85 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s32917 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1119 u21 21),Z5188,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u5 Z1887 5),Z6436,(R u5 Z1887 5),(R u5 Z1887 5)⟩,⟨(R u115 (R Z2626 u99 99) 115),(R (R Z7633 u21 21) u85 85),(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩⟩,⟨⟨Z331,Z3765,Z331,Z331⟩,⟨(R (R Z1305 u81 81) u121 121),Z5413,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2047 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2946⟩,⟨⟨Z545,Z4761,Z545,Z545⟩,⟨(R u96 Z1445 96),Z5637,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2234,(R (R Z7116 u21 21) u85 85),Z2234,Z2234⟩,Z3163⟩,⟨⟨Z775,Z4950,Z775,Z775⟩,⟨(R u32 Z1631 32),(R Z6008 u52 52),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2375 112),(R (R Z7339 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3620,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1154,Z5221,Z1154,Z1154⟩,⟨Z1951,(R (R (R Z6469 u21 21) u52 52) u85 85),Z1951,Z1951⟩,⟨Z2734,(R (R Z7651 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨Z357,Z3831,Z357,Z357⟩,⟨Z1342,Z5441,Z1342,Z1342⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6827 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2999⟩,⟨⟨Z581,Z4802,Z581,Z581⟩,⟨(R u77 Z1502 77),Z5704,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2260 48),(R Z7204 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3205⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5017,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z6084,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z7491,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3430⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3656,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1201,Z5311,Z1201,Z1201⟩,⟨Z1971,(R (R Z6490 u21 21) u85 85),Z1971,Z1971⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z7675 u21 21) u52 52) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z403,Z3864,Z403,Z403⟩,⟨Z1383,Z5508,Z1383,Z1383⟩,⟨Z2145,(R (R Z6974 u21 21) u85 85),Z2145,Z2145⟩,Z3052⟩,⟨⟨(R u77 Z651 77),Z4862,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1549 96),Z5810,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2309,(R (R (R Z7234 u21 21) u74 74) u85 85),Z2309,Z2309⟩,Z3253⟩,⟨⟨(R Z983 u81 81),Z5072,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6224 u74 74),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2457 48),Z7520,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3464⟩⟩,⟨⟨⟨Z289,Z3708,Z289,Z289⟩,⟨(R u96 Z1241 96),Z5376,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,(R Z6668 u52 52),Z2018,Z2018⟩,⟨Z2833,Z7708,Z2833,Z2833⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3885,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1408,Z5564,Z1408,Z1408⟩,⟨(R Z2187 u74 74),Z7067,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3119⟩,⟨⟨(R Z723 u74 74),Z4911,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1581 32),Z5871,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,(R (R Z7282 u52 52) u74 74),Z2338,Z2338⟩,Z3320⟩,⟨⟨Z1027,Z5134,Z1027,Z1027⟩,⟨Z1860,(R (R Z6355 u21 21) u85 85),Z1860,Z1860⟩,⟨(R u112 Z2478 112),(R Z7582 u52 52),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,Z5196,Z1137,Z1137⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6449 u21 21) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u115 Z2662 115),(R (R Z7638 u21 21) u85 85),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z335,Z3773,Z335,Z335⟩,⟨Z1315,Z5423,Z1315,Z1315⟩,⟨(R u112 Z2061 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2965⟩,⟨⟨Z555,Z4768,Z555,Z555⟩,⟨(R u96 Z1452 96),Z5679,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2239 u99 99),Z7157,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3179⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4971,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1639 32),Z6024,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2385 112),Z7343,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3395⟩⟩,⟨⟨⟨Z173,Z3637,Z173,Z173⟩,⟨(R Z1172 u21 21),Z5240,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1956,(R (R Z6474 u21 21) u85 85),Z1956,Z1956⟩,⟨Z2744,(R (R Z7663 u21 21) u85 85),Z2744,Z2744⟩⟩,⟨⟨Z374,Z3848,Z374,Z374⟩,⟨Z1355,Z5454,Z1355,Z1355⟩,⟨Z2113,Z6899,Z2113,Z2113⟩,Z3018⟩,⟨⟨Z600,Z4809,Z600,Z600⟩,⟨(R u77 Z1511 77),Z5724,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2274 112),(R Z7217 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3210⟩,⟨⟨Z936,Z5038,Z936,Z936⟩,⟨(R u96 Z1656 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z7499,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3436⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3666,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1210 32),Z5330,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,Z6524,Z1977,Z1977⟩,⟨Z2797,(R (R Z7679 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z446 65),Z3869,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5526,Z1390,Z1390⟩,⟨Z2162,(R (R Z6978 u21 21) u85 85),Z2162,Z2162⟩,(R Z3078 u52 52)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4876,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1559 96),Z5819,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,(R Z7247 u74 74),Z2326,Z2326⟩,Z3261⟩,⟨⟨Z992,Z5081,Z992,Z992⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R Z6247 u21 21) u85 85),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2462 48),(R (R Z7567 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3733,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1247 96),Z5390,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2025 u99 99),Z6708,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z2862 u52 52),(R Z7722 u52 52),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z519,Z4735,Z519,Z519⟩,⟨Z1412,Z5573,Z1412,Z1412⟩,⟨Z2192,Z7099,Z2192,Z2192⟩,(R Z3127 u57 57)⟩,⟨⟨(R Z745 u13 13),Z4916,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1601 96),(R Z5964 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,Z7309,Z2342,Z2342⟩,Z3328⟩,⟨⟨Z1031,Z5150,Z1031,Z1031⟩,⟨(R Z1866 u99 99),Z6388,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2482 112),Z7592,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R Z139 u99 99),Z3596,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1141,Z5202,Z1141,Z1141⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6454 u21 21) u85 85),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2673,(R (R Z7642 u21 21) u85 85),Z2673,Z2673⟩⟩,⟨⟨(R Z347 u69 69),Z3820,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1324,Z5433,Z1324,Z1324⟩,⟨(R u112 Z2070 112),(R (R Z6818 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2984⟩,⟨⟨Z560,Z4789,Z560,Z560⟩,⟨Z1466,Z5686,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3189⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4992,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1644 96),Z6040,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z7351,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3415⟩⟩,⟨⟨⟨Z185,Z3644,Z185,Z185⟩,⟨Z1191,Z5271,Z1191,Z1191⟩,⟨Z1960,(R (R Z6479 u21 21) u85 85),Z1960,Z1960⟩,⟨Z2754,(R (R (R Z7667 u21 21) u52 52) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z380,Z3856,Z380,Z380⟩,⟨(R Z1359 u74 74),Z5470,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6910 u74 74),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3031⟩,⟨⟨(R Z613 u74 74),Z4816,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1521 32),Z5766,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R Z7224 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3225⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5049,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z6152,Z1723,Z1723⟩,⟨(R u112 Z2431 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u5 Z256 5),Z3677,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u32 Z1218 32),Z5353,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1991,(R Z6608 u52 52),Z1991,Z1991⟩,⟨(R Z2808 u51 51),(R (R Z7683 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u65 Z452 65),Z3876,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,Z5543,Z1398,Z1398⟩,⟨Z2168,Z7032,Z2168,Z2168⟩,Z3100⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4887,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u32 Z1573 32),Z5834,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u77 Z2330 77),(R Z7256 u74 74),(R u77 Z2330 77),(R u77 Z2330 77)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z1014 u52 52),Z5089,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u35 Z1819 35),Z6276,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u48 Z2469 48),(R (R (R Z7572 u21 21) u52 52) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3496⟩⟩,⟨⟨⟨(R u5 Z303 5),Z3756,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5396,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2030,Z6734,Z2030,Z2030⟩,⟨Z2867,(R Z7807 u52 52),Z2867,Z2867⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4744,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5582,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u35 Z2206 35),(R (R Z7107 u21 21) u85 85),(R u35 Z2206 35),(R u35 Z2206 35)⟩,Z3135⟩,⟨⟨Z749,Z4921,Z749,Z749⟩,⟨(R u96 Z1605 96),Z5980,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),(R Z7326 u52 52),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3337⟩,⟨⟨Z1038,Z5164,Z1038,Z1038⟩,⟨Z1870,(R (R Z6401 u21 21) u85 85),Z1870,Z1870⟩,⟨(R u112 Z2487 112),Z7610,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨Z160,Z3616,Z160,Z160⟩,⟨(R Z1145 u85 85),Z5208,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1943,(R (R Z6464 u21 21) u85 85),Z1943,Z1943⟩,⟨(R u49 Z2687 49),(R (R Z7647 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z352 u69 69),Z3827,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1335,Z5437,Z1335,Z1335⟩,⟨(R u112 Z2076 112),(R (R (R Z6823 u21 21) u52 52) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z564,Z4795,Z564,Z564⟩,⟨(R Z1489 u13 13),Z5694,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2253 48),(R Z7185 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3193⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5002,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),(R Z7377 u52 52),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3422⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3651,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1197 u85 85),Z5299,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1967,(R (R Z6485 u21 21) u85 85),Z1967,Z1967⟩,⟨Z2780,(R (R Z7671 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨Z386,Z3860,Z386,Z386⟩,⟨Z1374,Z5498,Z1374,Z1374⟩,⟨Z2140,(R (R Z6959 u21 21) u85 85),Z2140,Z2140⟩,(R u115 Z3043 115)⟩,⟨⟨(R u77 Z645 77),Z4843,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1535 32),Z5784,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2292,Z2292⟩,Z3248⟩,⟨⟨Z970,Z5061,Z970,Z970⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6187 u21 21) u74 74) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z7509 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3458⟩⟩,⟨⟨⟨Z267,Z3699,Z267,Z267⟩,⟨(R u96 Z1232 96),Z5361,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2001,Z6640,Z2001,Z2001⟩,⟨(R u115 Z2819 115),(R (R Z7687 u21 21) u85 85),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨Z1402,Z5559,Z1402,Z1402⟩,⟨Z2183,Z7055,Z2183,Z2183⟩,Z3105⟩,⟨⟨(R Z695 u13 13),Z4902,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1577 32),Z5859,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u77 Z2334 77),(R Z7269 u74 74),(R u77 Z2334 77),(R u77 Z2334 77)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1018,Z5113,Z1018,Z1018⟩,⟨Z1856,Z6288,Z1856,Z1856⟩,⟨(R u112 Z2474 112),(R (R Z7576 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u5 Z314 5),Z3761,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1283,Z5402,Z1283,Z1283⟩,⟨(R u48 Z2039 48),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2882⟩,⟨⟨Z539,Z4751,Z539,Z539⟩,⟨(R u32 Z1431 32),Z5591,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,(R (R (R Z7112 u21 21) u52 52) u85 85),Z2219,Z2219⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R u77 Z764 77),Z4935,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1624,Z5988,Z1624,Z1624⟩,⟨(R u48 Z2361 48),(R (R Z7335 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3352⟩,⟨⟨Z1095,Z5173,Z1095,Z1095⟩,⟨Z1879,Z6412,Z1879,Z1879⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7616,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3572,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1121,Z5189,Z1121,Z1121⟩,⟨(R u5 Z1891 5),Z6440,(R u5 Z1891 5),(R u5 Z1891 5)⟩,⟨(R u115 Z2659 115),(R (R Z7635 u21 21) u85 85),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z332,Z3767,Z332,Z332⟩,⟨(R (R Z1306 u81 81) u121 121),Z5414,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2048 48),(R (R Z6794 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2958⟩,⟨⟨Z548,Z4762,Z548,Z548⟩,⟨(R u96 Z1446 96),Z5649,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2236 u99 99),(R (R Z7117 u21 21) u85 85),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3164⟩,⟨⟨Z777,Z4953,Z777,Z777⟩,⟨(R u32 Z1633 32),Z6012,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),(R (R Z7340 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3392⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3632,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1155,Z5225,Z1155,Z1155⟩,⟨Z1953,(R (R (R Z6470 u21 21) u52 52) u85 85),Z1953,Z1953⟩,⟨Z2736,(R (R Z7660 u21 21) u85 85),Z2736,Z2736⟩⟩,⟨⟨Z359,Z3832,Z359,Z359⟩,⟨Z1348,Z5442,Z1348,Z1348⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6828 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3005⟩,⟨⟨Z588,Z4803,Z588,Z588⟩,⟨(R u77 Z1504 77),Z5706,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2261 48),(R Z7207 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3206⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5019,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z6094,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z7494,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3432⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3658,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1203 32),Z5312,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1972,(R (R Z6492 u21 21) u85 85),Z1972,Z1972⟩,⟨Z2787,(R (R (R Z7676 u21 21) u52 52) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z404,Z3866,Z404,Z404⟩,⟨Z1385,Z5513,Z1385,Z1385⟩,⟨Z2146,(R (R Z6975 u21 21) u85 85),Z2146,Z2146⟩,(R Z3073 u52 52)⟩,⟨⟨(R u77 Z654 77),Z4864,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1556 96),Z5813,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,(R (R (R Z7235 u21 21) u74 74) u85 85),Z2312,Z2312⟩,Z3258⟩,⟨⟨Z989,Z5076,Z989,Z989⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6242,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2459 48),Z7529,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3465⟩⟩,⟨⟨⟨Z293,Z3710,Z293,Z293⟩,⟨(R u96 Z1242 96),Z5378,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2019,Z6680,Z2019,Z2019⟩,⟨(R Z2837 u117 117),Z7709,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3886,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1409,Z5565,Z1409,Z1409⟩,⟨(R Z2188 u74 74),(R (R Z7083 u21 21) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3120⟩,⟨⟨Z724,Z4913,Z724,Z724⟩,⟨(R u32 Z1582 32),Z5934,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u77 Z2339 77),(R Z7288 u74 74),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3322⟩,⟨⟨Z1028,Z5136,Z1028,Z1028⟩,⟨Z1863,(R (R Z6356 u21 21) u85 85),Z1863,Z1863⟩,⟨(R u112 Z2479 112),Z7589,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z5198,Z1138,Z1138⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6450 u21 21) u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u115 Z2663 115),(R (R Z7639 u21 21) u85 85),(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨Z336,Z3774,Z336,Z336⟩,⟨Z1316,Z5430,Z1316,Z1316⟩,⟨(R u112 Z2064 112),(R Z6812 u52 52),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z556,Z4774,Z556,Z556⟩,⟨(R u96 Z1456 96),Z5681,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u99 99),(R Z7159 u52 52),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3181⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4975,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1640 32),Z6028,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2386 112),Z7345,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3397⟩⟩,⟨⟨⟨Z174,Z3639,Z174,Z174⟩,⟨Z1173,Z5246,Z1173,Z1173⟩,⟨Z1957,(R (R Z6476 u21 21) u85 85),Z1957,Z1957⟩,⟨Z2748,(R (R Z7664 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z377,Z3852,Z377,Z377⟩,⟨(R Z1356 u74 74),Z5467,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z601,Z4810,Z601,Z601⟩,⟨(R Z1514 u85 85),Z5749,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2275 112),(R Z7219 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3211⟩,⟨⟨Z941,Z5043,Z941,Z941⟩,⟨(R u96 Z1657 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),(R (R Z7501 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u5 Z250 5),Z3668,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨(R u32 Z1212 32),Z5333,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1980,(R Z6548 u52 52),Z1980,Z1980⟩,⟨Z2802,(R (R Z7680 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z447 65),Z3873,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5529,Z1394,Z1394⟩,⟨Z2164,(R (R Z6979 u21 21) u85 85),Z2164,Z2164⟩,Z3080⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4881,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1560 96),Z5824,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,(R Z7249 u74 74),Z2327,Z2327⟩,Z3262⟩,⟨⟨Z995,Z5082,Z995,Z995⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R Z6248 u21 21) u85 85),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2463 48),(R (R Z7568 u21 21) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3735,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1250,Z5391,Z1250,Z1250⟩,⟨(R Z2026 u99 99),Z6712,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2864,(R Z7742 u52 52),Z2864,Z2864⟩⟩,⟨⟨Z522,Z4737,Z522,Z522⟩,⟨(R u32 Z1418 32),Z5574,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u35 Z2203 35),(R Z7101 u52 52),(R u35 Z2203 35),(R u35 Z2203 35)⟩,(R Z3130 u57 57)⟩,⟨⟨(R Z746 u13 13),Z4917,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1602 96),Z5966,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,Z7318,Z2348,Z2348⟩,Z3331⟩,⟨⟨Z1034,Z5151,Z1034,Z1034⟩,⟨(R Z1867 u99 99),Z6396,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u112 Z2483 112),Z7594,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨(R Z1142 u85 85),Z5204,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1924,(R (R Z6455 u21 21) u85 85),Z1924,Z1924⟩,⟨(R Z2680 u114 114),(R (R Z7644 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z348 u69 69),Z3821,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1327,Z5434,Z1327,Z1327⟩,⟨(R u112 Z2071 112),(R (R Z6819 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2988⟩,⟨⟨Z561,Z4791,Z561,Z561⟩,⟨Z1473,Z5689,Z1473,Z1473⟩,⟨(R u48 Z2247 48),(R Z7177 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3190⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4998,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1645 96),Z6050,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z7355,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3417⟩⟩,⟨⟨⟨Z186,Z3645,Z186,Z186⟩,⟨Z1194,Z5273,Z1194,Z1194⟩,⟨Z1962,(R (R Z6480 u21 21) u85 85),Z1962,Z1962⟩,⟨(R Z2759 u50 50),(R (R Z7668 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z382,Z3857,Z382,Z382⟩,⟨Z1360,Z5480,Z1360,Z1360⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6916 u74 74),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3032⟩,⟨⟨(R Z614 u74 74),Z4822,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1522 32),Z5770,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),(R Z7225 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3234⟩,⟨⟨Z967,Z5052,Z967,Z967⟩,⟨(R (R Z1734 u2 2) u33 33),Z6156,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2432 112),(R (R (R Z7506 u21 21) u52 52) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3679,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u32 Z1219 32),Z5356,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1993,Z6616,Z1993,Z1993⟩,⟨(R Z2810 u51 51),(R (R Z7684 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z471,Z3877,Z471,Z471⟩,⟨Z1399,Z5547,Z1399,Z1399⟩,⟨Z2170,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2170,Z2170⟩,Z3101⟩,⟨⟨Z671,Z4892,Z671,Z671⟩,⟨(R u32 Z1574 32),Z5848,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2331 77),(R (R Z7266 u52 52) u74 74),(R u77 Z2331 77),(R u77 Z2331 77)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z1015 u52 52),Z5107,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u35 Z1820 35),Z6278,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u48 Z2471 48),(R (R Z7573 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3498⟩⟩,⟨⟨⟨Z308,Z3758,Z308,Z308⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5397,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z6735,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2870,(R Z7821 u52 52),Z2870,Z2870⟩⟩,⟨⟨(R Z535 u9 9),Z4745,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1425 32),Z5583,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2208,(R (R Z7108 u21 21) u85 85),Z2208,Z2208⟩,Z3141⟩,⟨⟨(R u77 Z761 77),Z4923,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1606 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z7330,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3339⟩,⟨⟨Z1039,Z5165,Z1039,Z1039⟩,⟨Z1871,(R (R Z6402 u21 21) u85 85),Z1871,Z1871⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7611,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨Z161,Z3617,Z161,Z161⟩,⟨(R Z1146 u85 85),Z5209,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1946,(R (R Z6465 u21 21) u85 85),Z1946,Z1946⟩,⟨(R u49 Z2692 49),(R (R Z7648 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z353,Z3828,Z353,Z353⟩,⟨Z1337,Z5438,Z1337,Z1337⟩,⟨Z2083,(R (R Z6824 u21 21) u85 85),Z2083,Z2083⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨Z565,Z4797,Z565,Z565⟩,⟨(R (R Z1490 u13 13) u21 21),Z5697,(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u48 Z2254 48),(R Z7186 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3194⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5013,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z6063,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z7380,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3424⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3652,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1198 u85 85),Z5302,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1968,(R (R Z6486 u21 21) u85 85),Z1968,Z1968⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7672 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,⟨Z1375,Z5499,Z1375,Z1375⟩,⟨Z2141,Z6969,Z2141,Z2141⟩,Z3044⟩,⟨⟨(R u77 Z647 77),Z4848,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1546 96),Z5785,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2295,Z2295⟩,Z3249⟩,⟨⟨(R u115 Z971 115),Z5066,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1749,(R (R (R Z6188 u21 21) u74 74) u85 85),Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R (R Z7510 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3460⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3703,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R u96 Z1235 96),Z5362,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2006,(R Z6656 u52 52),Z2006,Z2006⟩,⟨Z2822,(R Z7691 u52 52),Z2822,Z2822⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3881,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1403,Z5560,Z1403,Z1403⟩,⟨(R Z2184 u74 74),(R (R Z7056 u21 21) u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3108⟩,⟨⟨Z697,Z4903,Z697,Z697⟩,⟨(R u32 Z1578 32),Z5861,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,(R Z7270 u74 74),Z2335,Z2335⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1019,Z5126,Z1019,Z1019⟩,⟨Z1857,Z6352,Z1857,Z1857⟩,⟨(R u112 Z2475 112),(R (R Z7577 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u5 Z315 5),Z3762,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1286,Z5404,Z1286,Z1286⟩,⟨(R u48 Z2041 48),(R Z6756 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2890⟩,⟨⟨Z541,Z4752,Z541,Z541⟩,⟨(R u32 Z1432 32),Z5597,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,(R (R Z7113 u21 21) u85 85),Z2227,Z2227⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R u77 Z765 77),Z4940,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1627 32),Z5999,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),(R (R Z7336 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3355⟩,⟨⟨Z1113,Z5174,Z1113,Z1113⟩,⟨(R u5 Z1880 5),(R Z6428 u52 52),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z7620 u52 52),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3574,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,Z5192,Z1133,Z1133⟩,⟨(R Z1892 u33 33),Z6442,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u115 Z2660 115),(R (R Z7636 u21 21) u85 85),(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z333,Z3769,Z333,Z333⟩,⟨Z1307,Z5417,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z6795,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2959⟩,⟨⟨Z550,Z4764,Z550,Z550⟩,⟨(R u96 Z1450 96),Z5666,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2237 u99 99),Z7127,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3165⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4959,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z6016,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),(R (R Z7341 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3393⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3633,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1167,Z5233,Z1167,Z1167⟩,⟨Z1954,(R (R (R Z6472 u21 21) u52 52) u85 85),Z1954,Z1954⟩,⟨Z2742,(R (R (R Z7661 u21 21) u52 52) u85 85),Z2742,Z2742⟩⟩,⟨⟨Z365,Z3842,Z365,Z365⟩,⟨Z1351,Z5448,Z1351,Z1351⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6889 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3006⟩,⟨⟨Z590,Z4807,Z590,Z590⟩,⟨Z1505,Z5707,Z1505,Z1505⟩,⟨(R u112 Z2269 112),(R Z7213 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3207⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5028,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z6108,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z7497,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3433⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3660,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1206 32),Z5314,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1974,(R Z6512 u52 52),Z1974,Z1974⟩,⟨Z2795,(R (R (R Z7677 u21 21) u52 52) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z405,Z3867,Z405,Z405⟩,⟨Z1388,Z5520,Z1388,Z1388⟩,⟨Z2156,(R (R (R Z6976 u21 21) u52 52) u85 85),Z2156,Z2156⟩,Z3075⟩,⟨⟨(R u77 Z657 77),Z4866,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1557 96),Z5815,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2318 u13 13),(R (R (R Z7236 u21 21) u74 74) u85 85),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3259⟩,⟨⟨Z990,Z5078,Z990,Z990⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6245 u21 21) u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2460 48),Z7543,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3467⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3722,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),Z5380,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2023,Z6692,Z2023,Z2023⟩,⟨Z2840,Z7710,Z2840,Z2840⟩⟩,⟨⟨Z512,Z4733,Z512,Z512⟩,⟨Z1410,Z5568,Z1410,Z1410⟩,⟨Z2189,(R (R Z7095 u21 21) u85 85),Z2189,Z2189⟩,Z3121⟩,⟨⟨Z741,Z4914,Z741,Z741⟩,⟨(R u96 Z1599 96),Z5956,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2340 77),Z7307,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3324⟩,⟨⟨Z1029,Z5137,Z1029,Z1029⟩,⟨Z1864,(R Z6380 u52 52),Z1864,Z1864⟩,⟨(R u112 Z2480 112),Z7590,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3593,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z5200,Z1139,Z1139⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6452 u21 21) u85 85),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u115 Z2664 115),(R (R Z7640 u21 21) u85 85),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z344,Z3810,Z344,Z344⟩,⟨Z1317,Z5431,Z1317,Z1317⟩,⟨(R u112 Z2065 112),Z6813,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z557,Z4778,Z557,Z557⟩,⟨(R u96 Z1458 96),Z5683,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2241 u99 99),(R Z7161 u52 52),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3182⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4977,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1642 32),(R Z6035 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),(R Z7347 u52 52),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3412⟩⟩,⟨⟨⟨Z177,Z3641,Z177,Z177⟩,⟨Z1180,Z5248,Z1180,Z1180⟩,⟨Z1958,(R (R Z6477 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2749,(R (R Z7665 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z378,Z3854,Z378,Z378⟩,⟨(R Z1357 u74 74),Z5468,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2131 u97 97),(R Z6907 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z611,Z4811,Z611,Z611⟩,⟨Z1519,Z5760,Z1519,Z1519⟩,⟨(R u112 Z2279 112),(R Z7220 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3222⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5045,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1658 96),(R (R Z6123 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3439⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3672,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u32 Z1215 32),Z5338,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u35 Z1989 35),Z6552,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2803,(R (R Z7681 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z3874,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1396,Z5531,Z1396,Z1396⟩,⟨Z2165,(R (R Z6980 u21 21) u85 85),Z2165,Z2165⟩,Z3086⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4883,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1561 96),Z5827,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2328 77),(R Z7253 u74 74),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3264⟩,⟨⟨Z1001,Z5086,Z1001,Z1001⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R Z6272 u52 52),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2465 48),(R (R Z7570 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3493⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3738,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1254,Z5393,Z1254,Z1254⟩,⟨(R Z2028 u99 99),(R (R Z6719 u21 21) u85 85),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R Z2865 u52 52),Z7752,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z531,Z4741,Z531,Z531⟩,⟨(R u32 Z1419 32),Z5575,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u35 Z2204 35),Z7103,(R u35 Z2204 35),(R u35 Z2204 35)⟩,(R Z3131 u57 57)⟩,⟨⟨(R Z747 u13 13),Z4919,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1603 96),Z5968,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R (R Z7320 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3333⟩,⟨⟨Z1036,Z5153,Z1036,Z1036⟩,⟨(R Z1868 u99 99),Z6398,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u112 Z2484 112),Z7595,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨Z158,Z3614,Z158,Z158⟩,⟨(R Z1143 u85 85),Z5206,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1930,(R (R Z6461 u21 21) u85 85),Z1930,Z1930⟩,⟨(R u49 Z2682 49),(R (R Z7645 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u69 69),Z3823,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1329,Z5435,Z1329,Z1329⟩,⟨(R u112 Z2073 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2991⟩,⟨⟨Z562,Z4792,Z562,Z562⟩,⟨Z1479,Z5691,Z1479,Z1479⟩,⟨(R u48 Z2248 48),(R Z7178 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3191⟩,⟨⟨Z883,Z5000,Z883,Z883⟩,⟨(R u96 Z1646 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z7359,Z2401,Z2401⟩,Z3418⟩⟩,⟨⟨⟨Z187,Z3647,Z187,Z187⟩,⟨(R Z1195 u85 85),Z5284,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1963,(R (R Z6482 u21 21) u85 85),Z1963,Z1963⟩,⟨Z2774,(R (R Z7669 u21 21) u85 85),Z2774,Z2774⟩⟩,⟨⟨Z383,Z3858,Z383,Z383⟩,⟨Z1362,Z5483,Z1362,Z1362⟩,⟨Z2136,(R (R Z6920 u21 21) u85 85),Z2136,Z2136⟩,Z3035⟩,⟨⟨Z616,Z4831,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5772,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z7227 u21 21) u74 74) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3235⟩,⟨⟨Z968,Z5053,Z968,Z968⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6185 u21 21) u74 74) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R (R Z7507 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3455⟩⟩,⟨⟨⟨Z261,Z3680,Z261,Z261⟩,⟨(R u32 Z1221 32),Z5357,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u35 Z1994 35),(R Z6630 u52 52),(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨(R Z2813 u51 51),(R (R Z7685 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,⟨Z1400,Z5549,Z1400,Z1400⟩,⟨Z2176,(R Z7049 u74 74),Z2176,Z2176⟩,Z3103⟩,⟨⟨(R Z692 u13 13),Z4899,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u32 Z1575 32),Z5849,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2332,(R Z7267 u74 74),Z2332,Z2332⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1016,Z5108,Z1016,Z1016⟩,⟨(R u35 Z1822 35),Z6284,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u112 Z2472 112),(R (R Z7574 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3500⟩⟩,⟨⟨⟨Z309,Z3759,Z309,Z309⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5399,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2878,(R Z7838 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4747,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5585,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u35 Z2209 35),(R (R Z7110 u21 21) u85 85),(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z3147⟩,⟨⟨(R u77 Z762 77),Z4927,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1607 96),(R (R Z5982 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),(R (R Z7332 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3341⟩,⟨⟨Z1040,Z5168,Z1040,Z1040⟩,⟨Z1873,(R (R Z6403 u21 21) u85 85),Z1873,Z1873⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z7612 u52 52),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3618,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1147,Z5214,Z1147,Z1147⟩,⟨Z1949,(R (R Z6466 u21 21) u85 85),Z1949,Z1949⟩,⟨(R u49 Z2693 49),(R (R Z7649 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z354,Z3829,Z354,Z354⟩,⟨Z1338,Z5439,Z1338,Z1338⟩,⟨Z2084,(R (R Z6825 u21 21) u85 85),Z2084,Z2084⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z567,Z4798,Z567,Z567⟩,⟨(R u77 Z1498 77),Z5701,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2255 48),(R Z7202 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3202⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5014,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z6076,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),(R (R Z7489 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3427⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3653,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1199,Z5308,Z1199,Z1199⟩,⟨Z1969,(R (R Z6488 u21 21) u85 85),Z1969,Z1969⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z7673 u21 21) u52 52) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z392,Z3862,Z392,Z392⟩,⟨Z1376,Z5503,Z1376,Z1376⟩,⟨Z2143,(R (R Z6971 u21 21) u85 85),Z2143,Z2143⟩,(R u115 Z3045 115)⟩,⟨⟨(R u77 Z648 77),Z4860,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1547 96),Z5801,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2301,(R (R (R (R Z7232 u21 21) u52 52) u74 74) u85 85),Z2301,Z2301⟩,Z3250⟩,⟨⟨(R u115 Z972 115),Z5067,(R u115 Z972 115),(R u115 Z972 115)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6207 u74 74),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2437 112),(R (R Z7511 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3462⟩⟩,⟨⟨⟨Z287,Z3704,Z287,Z287⟩,⟨(R u96 Z1236 96),Z5366,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2007,(R Z6660 u52 52),Z2007,Z2007⟩,⟨Z2823,Z7695,Z2823,Z2823⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3882,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1405,Z5561,Z1405,Z1405⟩,⟨(R Z2185 u74 74),(R Z7062 u52 52),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3109⟩,⟨⟨(R u77 Z705 77),Z4904,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1579 32),Z5865,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u77 Z2336 77),(R (R Z7280 u52 52) u74 74),(R u77 Z2336 77),(R u77 Z2336 77)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1023,Z5131,Z1023,Z1023⟩,⟨Z1858,(R (R Z6353 u21 21) u85 85),Z1858,Z1858⟩,⟨(R u112 Z2476 112),Z7580,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u5 Z316 5),Z3763,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5406,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2044 48),(R (R Z6758 u52 52) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2891⟩,⟨⟨Z542,Z4758,Z542,Z542⟩,⟨(R u96 Z1440 96),Z5618,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,(R (R Z7114 u21 21) u85 85),Z2228,Z2228⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z767,Z4946,Z767,Z767⟩,⟨(R u32 Z1629 32),Z6002,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7337 u21 21) u52 52) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3357⟩,⟨⟨Z1114,Z5177,Z1114,Z1114⟩,⟨(R u5 Z1881 5),Z6432,(R u5 Z1881 5),(R u5 Z1881 5)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7621 u52 52),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z116 65),Z3579,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,Z5194,Z1134,Z1134⟩,⟨Z1899,Z6448,Z1899,Z1899⟩,⟨(R u115 Z2661 115),(R (R (R Z7637 u21 21) u52 52) u85 85),(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨Z334,Z3771,Z334,Z334⟩,⟨Z1312,Z5418,Z1312,Z1312⟩,⟨(R u112 Z2058 112),Z6804,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2962⟩,⟨⟨Z551,Z4766,Z551,Z551⟩,⟨(R u96 Z1451 96),Z5671,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,(R Z7146 u52 52),Z2238,Z2238⟩,Z3177⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4969,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1638 32),Z6020,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),(R (R Z7342 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3394⟩⟩,⟨⟨⟨Z172,Z3635,Z172,Z172⟩,⟨Z1168,Z5234,Z1168,Z1168⟩,⟨Z1955,(R (R Z6473 u21 21) u85 85),Z1955,Z1955⟩,⟨Z2743,(R (R Z7662 u21 21) u85 85),Z2743,Z2743⟩⟩,⟨⟨Z366,Z3847,Z366,Z366⟩,⟨(R Z1354 u74 74),Z5453,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2110,(R Z6895 u52 52),Z2110,Z2110⟩,Z3009⟩,⟨⟨Z591,Z4808,Z591,Z591⟩,⟨(R u77 Z1508 77),Z5713,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2273 112),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3208⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5032,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z6120,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z7498,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3434⟩⟩,⟨⟨⟨Z247,Z3665,Z247,Z247⟩,⟨(R u32 Z1209 32),Z5328,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1976,Z6516,Z1976,Z1976⟩,⟨Z2796,(R (R Z7678 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3868,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1389,Z5524,Z1389,Z1389⟩,⟨Z2158,(R (R Z6977 u21 21) u85 85),Z2158,Z2158⟩,(R Z3077 u52 52)⟩,⟨⟨(R u77 Z660 77),Z4875,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1558 96),Z5816,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2319 u13 13),(R (R (R Z7237 u21 21) u74 74) u85 85),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3260⟩,⟨⟨Z991,Z5080,Z991,Z991⟩,⟨(R u35 Z1770 35),(R (R Z6246 u21 21) u85 85),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u48 Z2461 48),(R Z7546 u52 52),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3724,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1245 96),Z5389,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2024 u99 99),Z6704,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2861 u52 52),Z7711,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z518,Z4734,Z518,Z518⟩,⟨Z1411,Z5570,Z1411,Z1411⟩,⟨(R u35 Z2191 35),Z7096,(R u35 Z2191 35),(R u35 Z2191 35)⟩,Z3125⟩,⟨⟨Z742,Z4915,Z742,Z742⟩,⟨(R u96 Z1600 96),Z5960,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2341 77),(R (R Z7308 u21 21) u85 85),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3326⟩,⟨⟨Z1030,Z5149,Z1030,Z1030⟩,⟨(R Z1865 u99 99),Z6384,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2481 112),(R Z7591 u52 52),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3595,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,Z5201,Z1140,Z1140⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6453 u21 21) u85 85),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2672,(R (R Z7641 u21 21) u85 85),Z2672,Z2672⟩⟩,⟨⟨Z346,Z3813,Z346,Z346⟩,⟨Z1321,Z5432,Z1321,Z1321⟩,⟨(R u112 Z2067 112),Z6814,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z559,Z4783,Z559,Z559⟩,⟨Z1463,Z5685,Z1463,Z1463⟩,⟨Z2242,Z7172,Z2242,Z2242⟩,Z3184⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4983,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1643 96),(R Z6036 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z7350,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3413⟩⟩,⟨⟨⟨Z184,Z3642,Z184,Z184⟩,⟨Z1184,Z5269,Z1184,Z1184⟩,⟨Z1959,(R (R Z6478 u21 21) u85 85),Z1959,Z1959⟩,⟨Z2750,(R (R Z7666 u21 21) u85 85),Z2750,Z2750⟩⟩,⟨⟨Z379,Z3855,Z379,Z379⟩,⟨(R Z1358 u74 74),Z5469,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6909 u74 74),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,(R u115 Z3030 115)⟩,⟨⟨(R Z612 u74 74),Z4812,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1520 32),Z5764,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),(R (R Z7221 u52 52) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3223⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5046,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1712,(R (R Z6124 u21 21) u85 85),Z1712,Z1712⟩,⟨(R u112 Z2430 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3451⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3675,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u32 Z1216 32),Z5339,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u35 Z1990 35),Z6554,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2807,(R (R Z7682 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3875,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1397,Z5534,Z1397,Z1397⟩,⟨Z2167,(R (R Z6981 u21 21) u85 85),Z2167,Z2167⟩,Z3092⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4885,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1572,Z5833,Z1572,Z1572⟩,⟨Z2329,(R Z7255 u74 74),Z2329,Z2329⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1003,Z5087,Z1003,Z1003⟩,⟨Z1818,Z6274,Z1818,Z1818⟩,⟨(R u48 Z2468 48),(R (R Z7571 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3495⟩⟩,⟨⟨⟨Z300,Z3741,Z300,Z300⟩,⟨Z1255,Z5395,Z1255,Z1255⟩,⟨(R Z2029 u99 99),Z6723,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z2866 u52 52),(R Z7806 u52 52),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4743,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5576,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,Z7105,Z2205,Z2205⟩,Z3134⟩,⟨⟨(R Z748 u13 13),Z4920,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1604 96),Z5978,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z7325,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3335⟩,⟨⟨Z1037,Z5155,Z1037,Z1037⟩,⟨(R Z1869 u99 99),Z6400,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u112 Z2485 112),(R Z7606 u52 52),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨Z159,Z3615,Z159,Z159⟩,⟨(R Z1144 u85 85),Z5207,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1931,(R (R Z6462 u21 21) u85 85),Z1931,Z1931⟩,⟨(R u49 Z2686 49),(R (R (R Z7646 u21 21) u52 52) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z350 u69 69),Z3826,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1333,Z5436,Z1333,Z1333⟩,⟨(R u112 Z2074 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨Z563,Z4793,Z563,Z563⟩,⟨(R (R Z1487 u13 13) u21 21),Z5692,(R (R Z1487 u13 13) u21 21),(R (R Z1487 u13 13) u21 21)⟩,⟨(R u48 Z2249 48),(R Z7181 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3192⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5001,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1647 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z7360,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3420⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3649,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1196 u85 85),Z5297,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1966,(R (R Z6484 u21 21) u85 85),Z1966,Z1966⟩,⟨Z2776,(R (R Z7670 u21 21) u85 85),Z2776,Z2776⟩⟩,⟨⟨Z385,Z3859,Z385,Z385⟩,⟨Z1371,Z5490,Z1371,Z1371⟩,⟨Z2138,(R (R Z6947 u21 21) u85 85),Z2138,Z2138⟩,(R u115 Z3042 115)⟩,⟨⟨(R Z617 u74 74),Z4837,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),Z5775,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3236⟩,⟨⟨(R u115 Z969 115),Z5056,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z6186 u21 21) u74 74) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z7508 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3456⟩⟩,⟨⟨⟨Z262,Z3697,Z262,Z262⟩,⟨(R u96 Z1229 96),Z5359,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u35 Z1996 35),(R Z6632 u52 52),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u115 Z2818 115),(R (R Z7686 u21 21) u85 85),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨Z1401,Z5558,Z1401,Z1401⟩,⟨Z2179,(R Z7051 u74 74),Z2179,Z2179⟩,Z3104⟩,⟨⟨(R Z694 u13 13),Z4900,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1576 32),Z5858,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2333,(R Z7268 u74 74),Z2333,Z2333⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1017,Z5111,Z1017,Z1017⟩,⟨(R Z1844 u52 52),Z6286,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2473 112),(R (R Z7575 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3501⟩⟩,⟨⟨⟨Z310,Z3760,Z310,Z310⟩,⟨Z1281,Z5401,Z1281,Z1281⟩,⟨(R u48 Z2038 48),Z6738,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2879,(R Z7842 u52 52),Z2879,Z2879⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4749,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5586,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2212,(R (R Z7111 u21 21) u85 85),Z2212,Z2212⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R u77 Z763 77),Z4929,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1608 96),(R (R Z5983 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R (R Z7333 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3351⟩,⟨⟨Z1041,Z5172,Z1041,Z1041⟩,⟨(R u5 Z1875 5),(R (R Z6404 u21 21) u85 85),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z7615,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3619,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1148,Z5217,Z1148,Z1148⟩,⟨Z1950,(R (R Z6468 u21 21) u85 85),Z1950,Z1950⟩,⟨(R u49 Z2698 49),(R (R Z7650 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z356,Z3830,Z356,Z356⟩,⟨Z1340,Z5440,Z1340,Z1340⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6826 u21 21) u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R Z2998 u114 114)⟩,⟨⟨Z580,Z4800,Z580,Z580⟩,⟨Z1499,Z5703,Z1499,Z1499⟩,⟨(R u48 Z2259 48),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3204⟩,⟨⟨Z920,Z5015,Z920,Z920⟩,⟨(R u96 Z1651 96),(R Z6080 u52 52),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z7490,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3428⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3654,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1200 u85 85),Z5309,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1970,(R (R Z6489 u21 21) u85 85),Z1970,Z1970⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z7674 u21 21) u52 52) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z400,Z3863,Z400,Z400⟩,⟨Z1380,Z5505,Z1380,Z1380⟩,⟨Z2144,(R (R Z6972 u21 21) u85 85),Z2144,Z2144⟩,(R Z3048 u121 121)⟩,⟨⟨(R u77 Z650 77),Z4861,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1548 96),Z5806,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2307,(R (R (R Z7233 u21 21) u74 74) u85 85),Z2307,Z2307⟩,Z3252⟩,⟨⟨(R u115 Z980 115),Z5069,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6216 u74 74),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2456 48),Z7512,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3463⟩⟩,⟨⟨⟨Z288,Z3706,Z288,Z288⟩,⟨(R u96 Z1238 96),Z5374,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2017,(R Z6664 u52 52),Z2017,Z2017⟩,⟨(R u115 Z2830 115),(R Z7706 u52 52),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R Z482 u9 9),Z3884,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1407,Z5563,Z1407,Z1407⟩,⟨(R Z2186 u74 74),Z7064,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3115⟩,⟨⟨(R u77 Z706 77),Z4909,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1580 32),Z5870,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2337 77),(R (R Z7281 u52 52) u74 74),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3318⟩,⟨⟨Z1025,Z5132,Z1025,Z1025⟩,⟨Z1859,(R (R Z6354 u21 21) u85 85),Z1859,Z1859⟩,⟨(R u112 Z2477 112),Z7581,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3509⟩⟩,⟨⟨⟨Z320,Z3764,Z320,Z320⟩,⟨(R (R Z1304 u81 81) u121 121),Z5407,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2045 48),Z6765,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2892⟩,⟨⟨Z544,Z4760,Z544,Z544⟩,⟨(R u96 Z1444 96),Z5624,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,(R (R Z7115 u21 21) u85 85),Z2231,Z2231⟩,Z3158⟩,⟨⟨Z770,Z4948,Z770,Z770⟩,⟨(R u32 Z1630 32),Z6004,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2364 48),(R (R Z7338 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3359⟩,⟨⟨(R Z1116 u21 21),Z5179,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u5 Z1886 5),Z6434,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7623,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32917 ok32917)
