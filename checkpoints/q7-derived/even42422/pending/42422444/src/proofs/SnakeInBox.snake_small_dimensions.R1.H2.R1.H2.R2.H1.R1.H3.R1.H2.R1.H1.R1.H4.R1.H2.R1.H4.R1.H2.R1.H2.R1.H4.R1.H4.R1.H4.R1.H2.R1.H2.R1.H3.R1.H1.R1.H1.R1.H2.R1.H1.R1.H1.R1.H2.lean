import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s28276 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 11879686289) (lf 8855211866882985787432) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125265038) (lf 8781289765007005958152) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936101522781667380) (lf 135251071254566) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 113810124955787) (lf 1116982328389730334) (lf 113810124955787) (lf 113810124955787)) (node (lf 67624059232307) (lf 8855274923874838855732) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076798002144061571270) (lf 1098955282677268492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138004481663163) (lf 945866977925742642) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 6107160603) (lf 1144021519950659638) (lf 6107160603) (lf 6107160603)) (node (lf 1564849) (lf 1157502079175065608) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 8781695092272004923406) (lf 14967070927) (lf 14967070927)) (lf 3522841)) (node (node (lf 57727112241189) (lf 6641602569237720039448) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874766004360) (lf 127550328438817) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16846250187) (lf 1098987168514752532) (lf 16846250187) (lf 16846250187)) (lf 3408215))) (node (node (node (lf 11342520453) (lf 1080953530431176720) (lf 11342520453) (lf 11342520453)) (node (lf 64324987412517) (lf 7600869300864496861228) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712273) (lf 1098953083654012936) (lf 1712273) (lf 1712273)) (node (lf 69827109511255) (lf 9224416963235979001894) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697059469) (lf 1134999476013858856) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094124077) (lf 8043708259921224646714) (lf 4094124077) (lf 4094124077)) (node (lf 1777817) (lf 1098955282677383180) (lf 1777817) (lf 1777817)) (node (lf 2089087) (lf 1108019656671526962) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736280084) (lf 1117004868713644108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 882794047046451212) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 1107970178647539732) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260709)) (node (node (lf 1044936280432255142) (lf 7527046286976412385308) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8634058123378647646346) (lf 17248632906) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856700463) (lf 1126034055449444372) (lf 62129856700463) (lf 62129856700463)) (lf 3162467))) (node (node (node (lf 42334217707533) (lf 981874339165716504) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 9371783753541599313964) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 111059801817096) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 135253084520516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 679987) (lf 810743601377476654) (lf 679987) (lf 679987)) (node (lf 12684992669) (lf 8855401037858544992332) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 9224065669270903930894) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105473) (lf 9076897078030818508882) (lf 2105473) (lf 2105473))) (node (node (lf 10671579279) (lf 1080981569252753494) (lf 10671579279) (lf 10671579279)) (node (lf 125907840311429) (lf 1157532865903755278) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 945847186716147732) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 26941189316623) (lf 9298113862040845713436) (lf 26941189316623) (lf 26941189316623)) (node (lf 114362968260804) (lf 1157559257807093828) (lf 114362968260804) (lf 114362968260804)) (node (lf 1974385) (lf 8781559990880253329434) (lf 1974385) (lf 1974385)) (lf 3441009))) (node (node (node (lf 112711552835717) (lf 1116982328255512604) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825639449) (lf 9372026947921477763116) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856315822150) (lf 5682236762817187397644) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827377979507) (lf 134155988795496) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 1253401) (lf 954862087988478004) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 9298239993616737894484) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 115458251046926) (lf 6241820701) (lf 6241820701)) (lf 3383707)) (node (node (lf 29140078370853) (lf 6862891436130552741904) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027382921) (lf 127550328414228) (lf 14027382921) (lf 14027382921)) (node (lf 136904835899561) (lf 108856349179924) (lf 136904835899561) (lf 136904835899561)) (lf 3162439)) (node (node (lf 1450033) (lf 8043618172535514284062) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 1157555961688080488) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255365235) (lf 135247849472036) (lf 8255365235) (lf 8255365235)) (lf 3506553)))) (node (node (node (node (lf 106663500660868) (lf 734173610343907344) (lf 106663500660868) (lf 106663500660868)) (node (lf 16174686353) (lf 8855392010868080934952) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 74770146295816) (lf 7583965263) (lf 7583965263)) (node (lf 136905641205973) (lf 1044926379994791974) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 927837190414786698) (lf 783718705078321192) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11585104751533025091634) (lf 8855392017465150701620) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401625) (lf 9224119711366920847372) (lf 5973401625) (lf 5973401625)) (node (lf 1135045110511911098) (lf 1126010965704917042) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 120407194837147) (lf 963872585778118714) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548465) (lf 1157516372826439688) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 9076897040647423164430) (lf 17114587351) (lf 17114587351)) (lf 3473693)) (node (node (lf 57727112224777) (lf 8855274908481676066840) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486246156383649867) (lf 141303753916452) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8389484589) (lf 1098989367538040852) (lf 8389484589) (lf 8389484589)) (lf 3391835))) (node (node (node (lf 11342651529) (lf 734172511369134104) (lf 11342651529) (lf 11342651529)) (node (lf 93091568025198314593222676) (lf 8855247897879028072492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 747672308289945608) (lf 5839167571) (lf 5839167571)) (node (lf 13798705064518622036022) (lf 13556596786) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 97316510998665) (lf 878300894926897196) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074909) (lf 8855392020763685584954) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 78067741655054) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711704186634616894) (lf 9076870049835984470086) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 87971467575436) (lf 963883580894396494) (lf 87971467575436) (lf 87971467575436)) (node (lf 178126521466949) (lf 945844441829752844) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826977) (lf 3355738132) (lf 1826977) (lf 1826977)) (lf 3211559)) (node (node (lf 1044936280432255112) (lf 6862999529118679597084) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5167996997) (lf 17248977012) (lf 5167996997) (lf 5167996997)) (node (lf 13503584176538449985582) (lf 9076545766473557393434) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3309923))) (node (node (node (lf 95117487743115) (lf 1144003925751349272) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577405111) (lf 9150503889449974857772) (lf 16577405111) (lf 16577405111)) (node (lf 102762974726248130400632852) (lf 134149546344456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554793) (lf 127556637229126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190542357) (lf 927837191689322542) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 9150666036628746534988) (lf 1564735) (lf 1564735)) (node (lf 138003407855771) (lf 909805195020763150) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056881) (lf 9076870068527682142312) (lf 1056881) (lf 1056881))) (node (node (lf 14966579343) (lf 1080983768276009050) (lf 14966579343) (lf 14966579343)) (node (lf 179226167328839) (lf 1157555955648282638) (lf 179226167328839) (lf 179226167328839)) (node (lf 16443580645) (lf 1125991174495322132) (lf 16443580645) (lf 16443580645)) (lf 3408193)) (node (node (lf 11142328850567662002190) (lf 9298140883638609985564) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1695823) (lf 1157552660871446598) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 1071947978161569828) (lf 132507192074449) (lf 132507192074449)) (lf 3539313))) (node (node (node (lf 7527046280383705464964) (lf 774708756708950046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120639513) (lf 8043618181331607306286) (lf 8120639513) (lf 8120639513)) (node (lf 14564384967) (lf 8781289767206029213708) (lf 14564384967) (lf 14564384967)) (node (lf 69827243499579) (lf 137454926381166) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107194376) (lf 1116991674574110772) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 9372026971011221946454) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 135249460641806) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 1368103) (lf 8043492064049366286352) (lf 1368103) (lf 1368103)) (node (lf 15638077637) (lf 141303753916436) (lf 15638077637) (lf 15638077637)) (node (lf 16175145129) (lf 130849266090004) (lf 16175145129) (lf 16175145129)) (lf 3342663)) (node (node (lf 7583703087) (lf 9371783745845017919518) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717255) (lf 1157562558757945448) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 1098987168514752548) (lf 8255332403) (lf 8255332403)) (lf 3244411)))) (node (node (node (node (lf 107761535877253) (lf 810737552788455440) (lf 107761535877253) (lf 107761535877253)) (node (lf 3959857203) (lf 6641611587432091074604) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 1107960283042840584) (lf 14027448525) (lf 14027448525)) (node (lf 134705544077493) (lf 1125991174495420454) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44531361882121) (lf 837761900606865448) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001528610971) (lf 9372080995515052818484) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 111060070252556) (lf 14564384981) (lf 14564384981)) (node (lf 8389615709) (lf 1108000964973576242) (lf 8389615709) (lf 8389615709))) (node (node (lf 981871590655615114) (lf 1116994973108994106) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1515681) (lf 1157560353292206088) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 10334978068) (lf 17114587295) (lf 17114587295)) (lf 3408159)) (node (node (lf 97318121824393) (lf 9372080980121890029592) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813212455051) (lf 1157552658723962918) (lf 113813212455051) (lf 113813212455051)) (node (lf 7583932461) (lf 1071972167417741332) (lf 7583932461) (lf 7583932461)) (lf 3318163))) (node (node (node (lf 13624254603) (lf 810737553325326360) (lf 13624254603) (lf 13624254603)) (node (lf 16376070325) (lf 7600878308063751618604) (lf 16376070325) (lf 16376070325)) (node (lf 7718264915) (lf 8560036922513145774088) (lf 7718264915) (lf 7718264915)) (node (lf 140204310192311) (lf 16375513138) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850316) (lf 927836092177694764) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 9371927876426256826426) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 882783596853755918) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889951) (lf 9076843030437243453514) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 34636696870927) (lf 1144027565989544014) (lf 34636696870927) (lf 34636696870927)) (node (lf 14295867589) (lf 1157562552583929868) (lf 14295867589) (lf 14295867589)) (node (lf 2105553) (lf 115454224138260) (lf 2105553) (lf 2105553)) (lf 3424553)) (node (node (lf 3020201997) (lf 8855274910680699322396) (lf 3020201997) (lf 3020201997)) (node (lf 5436448837) (lf 141300800766002) (lf 5436448837) (lf 5436448837)) (node (lf 140203773485263) (lf 108861986488346) (lf 140203773485263) (lf 140203773485263)) (lf 3309929))) (node (node (node (lf 112711552835723) (lf 783715955829489692) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577388711) (lf 9298086849239174463532) (lf 16577388711) (lf 16577388711)) (node (lf 1098997070630109380) (lf 1098953083654127624) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641238713) (lf 134153975529546) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429708441) (lf 1080959579020197934) (lf 14429708441) (lf 14429708441)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331868826) (lf 7305658328797149446158) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105585)) (node (node (lf 270365) (lf 1117024659922944112) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 17247272980) (lf 179226167328839) (lf 179226167328839)) (node (lf 1908841) (lf 13556596756) (lf 1908841) (lf 1908841)) (lf 3522881)) (node (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 1157555959674814538) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731804336) (lf 13288128548) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3211639))) (node (node (node (lf 1171471) (lf 837759151492251678) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 8855364992568851546158) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 76969169551372) (lf 14967038163) (lf 14967038163)) (node (lf 114248139087094465260372026) (lf 909834881834975282) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1269787) (lf 927841589735833654) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 9372063014101892137072) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 1044913185855258638) (lf 6376087583) (lf 6376087583)) (lf 3457297)) (node (node (lf 161631833489447) (lf 8043618164838932889616) (lf 161631833489447) (lf 161631833489447)) (node (lf 15637979273) (lf 141297579343898) (lf 15637979273) (lf 15637979273)) (node (lf 909419) (lf 891820483057057812) (lf 909419) (lf 909419)) (lf 3293515)) (node (node (lf 3288670225) (lf 8855419026968287068190) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 1157560360539963508) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415253) (lf 1099005860212703268) (lf 68727329415253) (lf 68727329415253)) (lf 3473789)))) (node (node (node (node (lf 92918464454789) (lf 927831143100301328) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 1712333) (lf 74770146426888) (lf 1712333) (lf 1712333)) (node (lf 1117027413064843444) (lf 9002956955159259398182) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 82209907429036952849072136) (lf 963862690173468712) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451571470490) (lf 9372080996614564446262) (lf 137451571470490) (lf 137451571470490)) (node (lf 1777877) (lf 134149814779916) (lf 1777877) (lf 1777877)) (node (lf 140754468946164) (lf 1108013059601662002) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1286173) (lf 954875282128011340) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 1157509776025010188) (lf 2105505) (lf 2105505)) (node (lf 1056863) (lf 945840589646282772) (lf 1056863) (lf 1056863)) (lf 3522847)) (node (node (lf 128104447402121) (lf 9297870667660967264284) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410416439435) (lf 1056818) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441197944876) (lf 1099005860212703252) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3473761))) (node (node (node (lf 909811796654784651) (lf 918823944382414872) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 31339772796967) (lf 8043618180232095678508) (lf 31339772796967) (lf 31339772796967)) (node (lf 117661972979906) (lf 9224119709167897591816) (lf 117661972979906) (lf 117661972979906)) (node (lf 139654554370230) (lf 111063828348996) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 417813) (lf 1080958479508570156) (lf 417813) (lf 417813)) (node (lf 16980091067) (lf 9298086866831360507980) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 84671925010446) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099734106334) (lf 9076843034835289964626) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960966121102983182) (lf 1117009266760155220) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14295801989) (lf 9530515470) (lf 14295801989) (lf 14295801989)) (node (lf 23757471850) (lf 11140382740) (lf 23757471850) (lf 23757471850)) (lf 3391797)) (node (node (lf 103365905588364) (lf 7822338307344378200092) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082885) (lf 1157536168062566468) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788374702) (lf 882790193923768346) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3244399))) (node (node (node (lf 112710479126669) (lf 927831143905607708) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655849) (lf 9298140892434703007788) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 8781695088973470040072) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 130855977467986) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14362591384) (lf 819754099167117364) (lf 14362591384) (lf 14362591384)) (node (lf 8523341855) (lf 9298239990318203011150) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 9529868302) (lf 8389369947) (lf 8389369947)) (lf 3449251)) (node (node (lf 1319069) (lf 1135043456478969976) (lf 1319069) (lf 1319069)) (node (lf 14564253893) (lf 17247387668) (lf 14564253893) (lf 14564253893)) (node (lf 197919610052648) (lf 16375513108) (lf 197919610052648) (lf 197919610052648)) (lf 3227973)) (node (node (lf 1071953480082833550) (lf 8043564129339985739806) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100949364644900102929465414) (lf 1157552661676752978) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986913395) (lf 15972810788) (lf 7986913395) (lf 7986913395)) (lf 3408249))) (node (node (node (lf 43433863667727) (lf 954852741804097566) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 9298239972726016966702) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 84671790792716) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067163867) (lf 1126007667169984562) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 3959660571) (lf 1080963977066709046) (lf 3959660571) (lf 3959660571)) (node (lf 499745) (lf 141300800765985) (lf 499745) (lf 499745)) (node (lf 8523604047) (lf 8781541969884674048014) (lf 8523604047) (lf 8523604047)) (lf 3408153)) (node (node (lf 100066833784994) (lf 6862891440528599253016) (lf 100066833784994) (lf 100066833784994)) (node (lf 972891882010476680) (lf 2105380) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7449960523) (lf 1126007667169984532) (lf 7449960523) (lf 7449960523)) (lf 3457359)) (node (node (lf 11879702697) (lf 9372026940224896368670) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297862) (lf 639585916293333000) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329169461) (lf 107763280150566) (lf 68727329169461) (lf 68727329169461)) (lf 3383707))))) (node (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 16174686381) (lf 8043618178033072422952) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092016033906830) (lf 74769206771720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 882796790993535014) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 113811198828687) (lf 1134996726899245086) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624059232283) (lf 9297996781644673400884) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 91268860657676) (lf 1777753) (lf 1777753)) (node (lf 1144052860663447770) (lf 1044946171204288562) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 50031738740763) (lf 918836589504331834) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564833) (lf 1157503178686709768) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 9003056021156922195982) (lf 17114587355) (lf 17114587355)) (lf 3375389)) (node (node (lf 57727112241161) (lf 7527046284777389129752) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 141302814277668) (lf 1663051) (lf 1663051)) (node (lf 137454927306954) (lf 1107994367903711252) (lf 137454927306954) (lf 137454927306954)) (lf 3424599))) (node (node (node (lf 92919001391241) (lf 1116982327450206224) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987412501) (lf 7822230229749414133804) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 1107960283042971656) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 9003083055948826001446) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316511015049) (lf 1144006675268616232) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094124061) (lf 8855364999165921312826) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 8781695091172493295628) (lf 16711884953) (lf 16711884953)) (node (lf 69827243729007) (lf 1126034055449444402) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 85837127663781805736280076) (lf 1135019267223158860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 1157532865769537548) (lf 1728707) (lf 1728707)) (node (lf 1827033) (lf 1125984577425457172) (lf 1827033) (lf 1827033)) (lf 3309861)) (node (node (lf 1044931881915957384) (lf 9371720694350722990108) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8634058124478159274122) (lf 17248698450) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438094895) (lf 10335059994) (lf 69826438094895) (lf 69826438094895)) (lf 3195235))) (node (node (node (lf 42334217805837) (lf 1080953530968047640) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161703) (lf 7600977387255553949740) (lf 65425170161703) (lf 65425170161703)) (node (lf 46734814781461) (lf 115457848393736) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 137452107808836) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1234031381231910932) (lf 819750800632234030) (lf 1234031381231910932) (lf 1234031381231910932)) (node (lf 16980091053) (lf 9298122895628379537484) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356763) (lf 747675606019506190) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056895) (lf 9224471030620763357266) (lf 1056895) (lf 1056895))) (node (node (lf 12819095707) (lf 1117010366271782998) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1157533965415399438) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 1044926379994693652) (lf 1925283) (lf 1925283)) (lf 3522875)) (node (node (lf 61026184060943) (lf 8043744272225569259548) (lf 61026184060943) (lf 61026184060943)) (node (lf 936861435992506508) (lf 1157560357318737988) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211049) (lf 9224480007033692536858) (lf 7584211049) (lf 7584211049)) (lf 3457393))) (node (node (node (lf 112711552966797) (lf 1134996726765027356) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639541) (lf 9298276000423524368428) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 6124958620587021942796) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 135255500439656) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10330428900450345582600) (lf 963869287243235380) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819292335) (lf 9372026969911710318676) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 127552879132686) (lf 8389369933) (lf 8389369933)) (lf 3178761)) (node (node (lf 160531650773029) (lf 7822122127965194256400) (lf 160531650773029) (lf 160531650773029)) (node (lf 15638143175) (lf 141302814277652) (lf 15638143175) (lf 15638143175)) (node (lf 15638241449) (lf 111055640870932) (lf 15638241449) (lf 15638241449)) (lf 3211591)) (node (node (lf 3288719405) (lf 8855274911780210950174) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 1157559260223012968) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896979) (lf 945863679390810148) (lf 7986896979) (lf 7986896979)) (lf 3539321)))) (node (node (node (node (lf 9463472261) (lf 756694357259911184) (lf 9463472261) (lf 9463472261)) (node (lf 8855234388183685070992) (lf 9150666016837537234984) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465169) (lf 945830694041583624) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 1071947978161668134) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927837191354310794) (lf 878297596123529256) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 94905178124558541550665754) (lf 9298113875234985246772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 9395650572) (lf 8120901717) (lf 8120901717)) (node (lf 1144052309766652090) (lf 1044950569250865202) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 120409073885339) (lf 981886984287633466) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548449) (lf 17248092168) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 9224470993237368012814) (lf 14967038111) (lf 14967038111)) (lf 3490077)) (node (node (lf 89462576903014139050622984) (lf 8855355973274968883224) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1486246157188956235) (lf 141304022384676) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7181279277) (lf 1107996566926999572) (lf 7181279277) (lf 7181279277)) (lf 3440987))) (node (node (node (lf 756688309946753156) (lf 756694357796782104) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12617973941) (lf 9150395803058917769260) (lf 12617973941) (lf 12617973941)) (node (lf 7718215763) (lf 7305658325498614562824) (lf 7718215763) (lf 7718215763)) (node (lf 140204444672215) (lf 14093533234) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697043081) (lf 819749701120606252) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107765) (lf 8855419042361449857082) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 747675606019375118) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186097745982) (lf 9224480031222948347974) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103364831715482) (lf 981897979403911246) (lf 103364831715482) (lf 103364831715482)) (node (lf 21743894597) (lf 1157540562351046668) (lf 21743894597) (lf 21743894597)) (node (lf 1777873) (lf 107756703219732) (lf 1777873) (lf 1777873)) (lf 3227943)) (node (node (lf 1417261) (lf 8043591149838238384156) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 17248993398) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735759) (lf 9224119719063502241818) (lf 140203907735759) (lf 140203907735759)) (lf 3342691))) (node (node (node (lf 112709673787531) (lf 734173611149213724) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819292327) (lf 9298077842039919706156) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530437) (lf 909801896485994504) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554777) (lf 130855172161606) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46732801155093) (lf 954858789453594670) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341815) (lf 9298239989218691383372) (lf 4228341815) (lf 4228341815)) (node (lf 138003407790235) (lf 1044913185855143950) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105599) (lf 9224480053213180903534) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843104910) (lf 1117012565295038554) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167328839) (lf 1098956383061966862) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638241477) (lf 409620) (lf 15638241477) (lf 15638241477)) (lf 3440961)) (node (node (lf 97318524477583) (lf 9371927859933582409756) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028331806795) (lf 1157555959406379078) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507191877809) (lf 1098969576328445988) (lf 132507191877809) (lf 132507191877809)) (lf 3178869))) (node (node (node (lf 7527046286980976582794) (lf 783715955963707422) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639157) (lf 8855274920576303972398) (lf 12416639157) (lf 12416639157)) (node (lf 16577667287) (lf 9076437672385918910476) (lf 16577667287) (lf 16577667287)) (node (lf 114248139091603013227069530) (lf 135256305746036) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 14563877001) (lf 1135006073083625524) (lf 14563877001) (lf 14563877001)) (node (lf 17114325167) (lf 9298239996915272777818) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 137448483930126) (lf 6376087639) (lf 6376087639)) (lf 3375377)) (node (node (lf 30239724216359) (lf 6641602564839673528336) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027366537) (lf 141304022384660) (lf 14027366537) (lf 14027366537)) (node (lf 16712016041) (lf 134148203626516) (lf 16712016041) (lf 16712016041)) (lf 3162443)) (node (node (lf 3288703017) (lf 8855355976573503766558) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 1157559260625666158) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 1044950569250865188) (lf 7718199347) (lf 7718199347)) (lf 3375485)))) (node (node (node (node (lf 1122313) (lf 819744752043212816) (lf 1122313) (lf 1122313)) (node (lf 7717953587) (lf 7527055302971760164908) (lf 7717953587) (lf 7717953587)) (node (lf 1712335) (lf 1125974681820758024) (lf 1712335) (lf 1712335)) (node (lf 1135043461982748884) (lf 7748515307749944885286) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 82208726765350394861289480) (lf 918826693899681832) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 104466222637210) (lf 8043618185729653817398) (lf 104466222637210) (lf 104466222637210)) (node (lf 1777879) (lf 115458116829196) (lf 1777879) (lf 1777879)) (node (lf 8389566525) (lf 1126015363751493682) (lf 8389566525) (lf 8389566525))) (node (node (lf 981886983952629915) (lf 1135009371618508858) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105529) (lf 1157503178955145228) (lf 2105529) (lf 2105529)) (node (lf 9371950412022486253726) (lf 882790193923571732) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3440927)) (node (node (lf 128104984289447) (lf 6641539521041959993372) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410282221707) (lf 1157562554328760358) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389238829) (lf 1098993765584617492) (lf 8389238829) (lf 8389238829)) (lf 3375457))) (node (node (node (lf 10403045515) (lf 819744752580083736) (lf 10403045515) (lf 10403045515)) (node (lf 16376103093) (lf 9371765739143089799212) (lf 16376103093) (lf 16376103093)) (node (lf 12470512453668972429395) (lf 8781397851398063046664) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139654621749462) (lf 16509747250) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 7674638256168252850312) (lf 954857689941966892) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107381) (lf 9298239979323086733370) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 1044913185855012878) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824415) (lf 9076870052035007725642) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52228882915343) (lf 963886879429279828) (lf 52228882915343) (lf 52228882915343)) (node (lf 15369609413) (lf 141296773791758) (lf 15369609413) (lf 15369609413)) (node (lf 1712289) (lf 127550328438804) (lf 1712289) (lf 1712289)) (lf 3506473)) (node (node (lf 103365905588364) (lf 9150422815860589019164) (lf 103365905588364) (lf 103365905588364)) (node (lf 6241755205) (lf 127550328553505) (lf 6241755205) (lf 6241755205)) (node (lf 140203773485231) (lf 111061009776666) (lf 140203773485231) (lf 140203773485231)) (lf 3178861))) (node (node (node (lf 86321394720901) (lf 810737553593761820) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107989974287311014) (lf 9371873825534146887724) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 118761551708356) (lf 1125974681821003784) (lf 118761551708356) (lf 118761551708356)) (node (lf 136905641107641) (lf 135253487173706) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429905049) (lf 1116988376039227438) (lf 14429905049) (lf 14429905049)) (node (lf 4228309023) (lf 8855392031758801862734) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967331803290) (lf 7453232281387094294542) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3252619)) (node (node (lf 270361) (lf 1135039058432458864) (lf 270361) (lf 270361)) (node (lf 14430101703) (lf 270356) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642281) (lf 14093533204) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 131404458745999) (lf 6862963501421172195358) (lf 131404458745999) (lf 131404458745999)) (node (lf 61029271330891) (lf 1157559258209747018) (lf 61029271330891) (lf 61029271330891)) (node (lf 1153054011731607728) (lf 13556596772) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3252619))) (node (node (node (lf 25840603766799) (lf 878304192522305566) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 9150512897748741242926) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 945832893064839180) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140459) (lf 945863679390810162) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 2080612379) (lf 954863187500105782) (lf 2080612379) (lf 2080612379)) (node (lf 516145) (lf 9372081028500401651824) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 1071934784022134798) (lf 6376054863) (lf 6376054863)) (lf 3490065)) (node (node (lf 161631833538599) (lf 8855355968876922372112) (lf 161631833538599) (lf 161631833538599)) (node (lf 15638077577) (lf 1157536165243994138) (lf 15638077577) (lf 15638077577)) (node (lf 1007723) (lf 909834881834975252) (lf 1007723) (lf 1007723)) (lf 3342667)) (node (node (lf 7583703081) (lf 9150566932148176764958) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 1157562559563251828) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867093) (lf 1108013059601661988) (lf 68727597867093) (lf 68727597867093)) (lf 3506557)))) (node (node (node (node (lf 9731907717) (lf 954852740864573456) (lf 9731907717) (lf 9731907717)) (node (lf 31339638579237) (lf 6715425585324827770924) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 945830694041714696) (lf 16174948557) (lf 16174948557)) (node (lf 1135041811574325428) (lf 8781695105466144456742) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 82209907429036952849055752) (lf 981877088682983464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451705688218) (lf 8043699252721969889338) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885013) (lf 137448349712396) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606975676) (lf 1099009158747635762) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15944730714125) (lf 963882481382768716) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 88520081571852) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778273) (lf 1044919782924828692) (lf 778273) (lf 778273)) (lf 3178789)) (node (node (lf 128104984289417) (lf 9371657643955939688476) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634058124478226456770) (lf 2105394) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 1099009158747635732) (lf 1957999) (lf 1957999)) (lf 3490145))) (node (node (node (lf 1155085) (lf 927831143637172248) (lf 1155085) (lf 1155085)) (node (lf 65424767508519) (lf 8855274919476792344620) (lf 65424767508519) (lf 65424767508519)) (node (lf 119860996235458) (lf 9127215112) (lf 119860996235458) (lf 119860996235458)) (node (lf 2039929) (lf 115461874925636) (lf 2039929) (lf 2039929))) (node (node (lf 679957) (lf 1116987276527599660) (lf 679957) (lf 679957)) (node (lf 12685058221) (lf 8855392030659290234956) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 7305604285601620901902) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099733975230) (lf 9224416987425234813010) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613844549658) (lf 1135023665269669972) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 15369543813) (lf 17248141326) (lf 15369543813) (lf 15369543813)) (node (lf 1925349) (lf 882796790993436692) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 12617883788) (lf 8855355975473992138780) (lf 12617883788) (lf 12617883788)) (node (lf 114912724082829) (lf 1157540566109143108) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080995317913600174) (lf 909811792090644506) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3285391))) (node (node (node (lf 112711552868493) (lf 954852741669879836) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655833) (lf 9371927868729675431980) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254355) (lf 9076842994153359736840) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854497302006923448) (lf 134154512400466) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 117659959279768) (lf 837768497676632116) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819325111) (lf 9298276019115222040654) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 107761669537806) (lf 6241869853) (lf 6241869853)) (lf 3482023)) (node (node (lf 1319065) (lf 1144050655733727352) (lf 1319065) (lf 1319065)) (node (lf 15637995717) (lf 141300398063636) (lf 15637995717) (lf 15637995717)) (node (lf 197920146923560) (lf 16509747220) (lf 197920146923560) (lf 197920146923560)) (lf 3260741)) (node (node (lf 1071961176731410574) (lf 6862999530218191224862) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929465358) (lf 1157555960211685458) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255348851) (lf 16375513124) (lf 8255348851) (lf 8255348851)) (lf 3424633))) (node (node (node (lf 96217938927759) (lf 963859941058854942) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622825) (lf 9372062977818008420398) (lf 16711622825) (lf 16711622825)) (node (lf 14967038151) (lf 747674506507878412) (lf 14967038151) (lf 14967038151)) (node (lf 139105067032763) (lf 909835981346619442) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 6107144219) (lf 1116992774085738550) (lf 6107144219) (lf 6107144219)) (node (lf 96718788214909369626001440) (lf 141302814277665) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 7748542316153569624078) (lf 6375989279) (lf 6375989279)) (lf 3424537)) (node (node (lf 100067236438178) (lf 8043483061248158040088) (lf 100067236438178) (lf 100067236438178)) (node (lf 1044949476048404616) (lf 107762944606244) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8255266891) (lf 909835981346619412) (lf 8255266891) (lf 8255266891)) (lf 3277139)) (node (node (lf 11879702673) (lf 9372080983420424912926) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 6124958618387998687240) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250681428) (lf 111061815083046) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3408255))))) (node (node (node (node (node (lf 1335435) (lf 734170311808974864) (lf 1335435) (lf 1335435)) (node (lf 11879653521) (lf 8855355982071061905448) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 747672307484491784) (lf 1712209) (lf 1712209)) (node (lf 139104933028053) (lf 891803990382493734) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 783713206245908618) (lf 1144003926154002462) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67624193450011) (lf 7822338320538517733428) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401685) (lf 747674507313201164) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663447738) (lf 1071967769371164722) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 6107389979) (lf 6107389979)) (node (lf 2105535) (lf 141296371138568) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 9003083042754686468110) (lf 14967070879) (lf 14967070879)) (lf 3391773)) (node (node (lf 26940786647049) (lf 7822194189957278826520) (lf 26940786647049) (lf 26940786647049)) (node (lf 50033081294923) (lf 141303216980004) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389533803) (lf 945866977925742612) (lf 8389533803) (lf 8389533803)) (lf 3490135))) (node (node (node (lf 10268844169) (lf 1134996725959720976) (lf 10268844169) (lf 10268844169)) (node (lf 64325524299813) (lf 7896017206044386557996) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 1125974681820889096) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 13153894450) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059465) (lf 783720904101576748) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107771) (lf 9371873833230728282170) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 9076842996352382992396) (lf 1794139) (lf 1794139)) (node (lf 69826975227967) (lf 1126035154961088562) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 85837127663781805736230924) (lf 1144026466477916236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 1157533965281181708) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 91262015537172) (lf 1827025) (lf 1827025)) (lf 3326245)) (node (node (lf 1044936279962468488) (lf 6715398554930970476572) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 17248878696) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573198) (lf 84665751076890) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3228003))) (node (node (node (lf 1207006484530069517) (lf 1116982327987077144) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11437512784544570728498) (lf 8043699245025388494892) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 64327135158293) (lf 127552476479496) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445145505848) (lf 111063962566726) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3556974613) (lf 837765199141748782) (lf 3556974613) (lf 3556974613)) (node (lf 16980091037) (lf 8855419052257054507084) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 9529753614) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056893) (lf 9224480037820018114642) (lf 1056893) (lf 1056893))) (node (node (lf 14966579355) (lf 1135024764781297750) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 1157552657113350158) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 1071947978161569812) (lf 1597603) (lf 1597603)) (lf 3350935)) (node (node (lf 34637770711055) (lf 8855419025868775440412) (lf 34637770711055) (lf 34637770711055)) (node (lf 114362968260748) (lf 1157562556342026308) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584210993) (lf 11140382756) (lf 7584210993) (lf 7584210993)) (lf 3482023))) (node (node (node (lf 6346382602072256233604) (lf 1144003926019784732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825541145) (lf 9372080991117006307372) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 78074720927756) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979451) (lf 134156391448686) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10330573028833030774804) (lf 981883685752750132) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819292319) (lf 9372081013107238862932) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 130851414065166) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 160532187643941) (lf 8043483056850111528976) (lf 160532187643941) (lf 160532187643941)) (node (lf 14564253833) (lf 141303216979988) (lf 14564253833) (lf 14564253833)) (node (lf 16712081641) (lf 115454224252948) (lf 16712081641) (lf 16712081641)) (lf 3227975)) (node (node (lf 3288719401) (lf 9150422816960100646942) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 1108013059601661985) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986896947) (lf 1098986069003108388) (lf 7986896947) (lf 7986896947)) (lf 3187075)))) (node (node (node (node (lf 13221568645) (lf 774708755769425936) (lf 13221568645) (lf 13221568645)) (node (lf 32439284441139) (lf 9298239969427482083368) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 1044909887320129544) (lf 7583965261) (lf 7583965261)) (node (lf 139104664461525) (lf 1098969576328544294) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1187857) (lf 810740302842593320) (lf 1187857) (lf 1187857)) (node (lf 11585104751533025091610) (lf 9298239976024551850036) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385241) (lf 107761535320076) (lf 5973385241) (lf 5973385241)) (node (lf 8389615733) (lf 1071972167417741362) (lf 8389615733) (lf 8389615733))) (node (node (lf 120409073901723) (lf 981891933633462330) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105533) (lf 1157536164036034568) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 84664811470868) (lf 17114587343) (lf 17114587343)) (lf 3522845)) (node (node (lf 89464347826477860678582280) (lf 9298077831044803428376) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246157188972619) (lf 11141390374) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8389533773) (lf 1126010965704917012) (lf 8389533773) (lf 8389533773)) (lf 3490139))) (node (node (node (lf 9597722763) (lf 774708756306296856) (lf 9597722763) (lf 9597722763)) (node (lf 134153036562613) (lf 9297969755648862617644) (lf 134153036562613) (lf 134153036562613)) (node (lf 6107619411) (lf 7453232278088559411208) (lf 6107619411) (lf 6107619411)) (node (lf 140204444672183) (lf 15570108466) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114910844559501) (lf 837764099630121004) (lf 114910844559501) (lf 114910844559501)) (node (lf 4094009373) (lf 9150566947541339553850) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195803) (lf 9529622542) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711701987074490430) (lf 8781596046065551425610) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 846764701413228684) (lf 1080977171206242382) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 21743960133) (lf 1157552656979132428) (lf 21743960133) (lf 21743960133)) (node (lf 2105561) (lf 108856349065236) (lf 2105561) (lf 2105561)) (lf 3309863)) (node (node (lf 33538124849165) (lf 7600896313666168111132) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241755211) (lf 17249026170) (lf 6241755211) (lf 6241755211)) (node (lf 140203907735727) (lf 10335174682) (lf 140203907735727) (lf 140203907735727)) (lf 3178857))) (node (node (node (lf 95118293049483) (lf 756694358065217564) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802505322663) (lf 9371864818334892130348) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771155) (lf 945830694041829384) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554745) (lf 115462277578826) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46732801187861) (lf 963865988708352046) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341807) (lf 9372026965513663807564) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967331868874) (lf 1071934784022020110) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105597) (lf 9224480056511715786868) (lf 2105597) (lf 2105597))) (node (node (lf 1318945) (lf 1135026963804553306) (lf 1318945) (lf 1318945)) (node (lf 21878128711) (lf 1157559254183215118) (lf 21878128711) (lf 21878128711)) (node (lf 16443547845) (lf 13153894420) (lf 16443547845) (lf 16443547845)) (lf 3473729)) (node (node (lf 131403519221903) (lf 9372026939125384740892) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 1157540566511796298) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789224625) (lf 1125991174495322148) (lf 132506789224625) (lf 132506789224625)) (lf 3277173))) (node (node (node (lf 7527046286980775231620) (lf 810737553727979550) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639145) (lf 9371783754641110941742) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 76968230027276) (lf 122609976631495) (lf 122609976631495)) (node (lf 114248139091603013227069498) (lf 137455329034356) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 14564139161) (lf 1144013272338382900) (lf 14564139161) (lf 14564139161)) (node (lf 17114325151) (lf 9372026973210245202010) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 891790796242960398) (lf 6376087631) (lf 6376087631)) (lf 3408145)) (node (node (lf 1324087980348211239) (lf 7527046280379342618640) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 15638143173) (lf 10805788698) (lf 15638143173) (lf 15638143173)) (node (lf 1117024664621449384) (lf 135247849472020) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195211)) (node (node (lf 3288702993) (lf 9298077834343338311710) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491851) (lf 1157560360137310318) (lf 131406606491851) (lf 131406606491851)) (node (lf 2007157) (lf 1098993765584617508) (lf 2007157) (lf 2007157)) (lf 3391869)))) (node (node (node (node (lf 22541666230281) (lf 837759150552727568) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959873587) (lf 7600842279266732589100) (lf 3959873587) (lf 3959873587)) (node (lf 16174948559) (lf 747672307484622856) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982748852) (lf 9002893904764476096550) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 82209907356971112272592904) (lf 927833893154439208) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 137451705696443) (lf 9371864823832450269238) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 127552744914956) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 1071984262045827122) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 981886983818403978) (lf 1144016570873266234) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1450145) (lf 76974471151628) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 891797393312530452) (lf 778333) (lf 778333)) (lf 3473695)) (node (node (lf 101716168335497) (lf 6862900449926877265948) (lf 101716168335497) (lf 101716168335497)) (node (lf 129206375243915) (lf 409633) (lf 129206375243915) (lf 129206375243915)) (node (lf 1639378441600843820) (lf 1108000964973576212) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3408225))) (node (node (node (lf 13624270987) (lf 837759151089598488) (lf 13624270987) (lf 13624270987)) (node (lf 134153036562613) (lf 7527109346167288709164) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410953392339) (lf 9002758780282980319240) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654621749430) (lf 16778215474) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 7674638256168252833928) (lf 963864889196724268) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107373) (lf 9372026955618059157562) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 1071934784021889038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578824383) (lf 9224444004624952574026) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 52231030431771) (lf 981901277938794580) (lf 52231030431771) (lf 52231030431771)) (node (lf 13758931077) (lf 78073982910478) (lf 13758931077) (lf 13758931077)) (node (lf 1153043564894748832) (lf 130849265975316) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3522857)) (node (node (lf 12617908397) (lf 9297996768450533867548) (lf 12617908397) (lf 12617908397)) (node (lf 5167947789) (lf 141303619682354) (lf 5167947789) (lf 5167947789)) (node (lf 140203773255855) (lf 115459056353306) (lf 140203773255855) (lf 140203773255855)) (lf 3244397))) (node (node (node (lf 112709673787525) (lf 837759151358033948) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515577) (lf 8855392013067104190508) (lf 1515577) (lf 1515577)) (node (lf 134154915848402) (lf 8781541966586139164680) (lf 134154915848402) (lf 134154915848402)) (node (lf 9445854497302812360920) (lf 137452510462026) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14429905055) (lf 1135002774548742190) (lf 14429905055) (lf 14429905055)) (node (lf 4228243487) (lf 8855419053356566134862) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 8560036925811680657422) (lf 6241869909) (lf 6241869909)) (lf 3318163)) (node (node (lf 270353) (lf 1144046257687216240) (lf 270353) (lf 270353)) (node (lf 117661570228418) (lf 1318932) (lf 117661570228418) (lf 117661570228418)) (node (lf 197920146980969) (lf 15570108436) (lf 197920146980969) (lf 197920146980969)) (lf 3178821)) (node (node (lf 855780697969049742) (lf 7527046288075924013086) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556239) (lf 1157560357721391178) (lf 61028197556239) (lf 61028197556239)) (node (lf 9445818464106941382832) (lf 14093533220) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3309943))) (node (node (node (lf 43432789811215) (lf 918823944785068062) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 9298086850338686091310) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 1098955282677137420) (lf 14430134471) (lf 14430134471)) (node (lf 140204713140443) (lf 1044942872669356082) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 32437673631771) (lf 963870386754863158) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056831) (lf 9372081032898448162936) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 1098956382189010958) (lf 8523604055) (lf 8523604055)) (lf 3522833)) (node (node (lf 100617059377319) (lf 9298077826646756917264) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638143113) (lf 1157555956453589018) (lf 15638143113) (lf 15638143113)) (node (lf 876619) (lf 945863679390810132) (lf 876619) (lf 876619)) (lf 3375437)) (node (node (lf 7583703057) (lf 9298140884738121613342) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 1157562559697469558) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 1099009158747635748) (lf 68727597867061) (lf 68727597867061)) (lf 3539325)))) (node (node (node (node (lf 92919001325701) (lf 963859940119330832) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538661834789) (lf 6862999537914772619308) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 1044909887320260616) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 9003056034351061729318) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 1080956280485314600) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 8855355991966666555450) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 945832893065084940) (lf 14564368537) (lf 14564368537)) (node (lf 140754468946108) (lf 1108016358136594482) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 51129237069845) (lf 981896879892283468) (lf 51129237069845) (lf 51129237069845)) (node (lf 1614019) (lf 141296639705100) (lf 1614019) (lf 1614019)) (node (lf 761937) (lf 1071941381091704852) (lf 761937) (lf 761937)) (lf 3195173)) (node (node (lf 128105521160329) (lf 6641602571436743295004) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043708269824413548682) (lf 17248583748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574799) (lf 1108016358136594452) (lf 69826572574799) (lf 69826572574799)) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 954852741401444376) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307680295) (lf 9150422824656682041388) (lf 34638307680295) (lf 34638307680295)) (node (lf 119861130453186) (lf 107761266884616) (lf 119861130453186) (lf 119861130453186)) (node (lf 66528440393833) (lf 127556503011396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 417819) (lf 1135001675037114412) (lf 417819) (lf 417819)) (node (lf 12685058205) (lf 9150539935839179931724) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 7453178238191565750286) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099197104318) (lf 9003083080138081812562) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86441664369572614550798350) (lf 1144030864524427348) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125908377247941) (lf 78073983025166) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 891803990382395412) (lf 1876163) (lf 1876163)) (lf 3359035)) (node (node (lf 103365905588364) (lf 9298077833243826683932) (lf 103365905588364) (lf 103365905588364)) (node (lf 112713566560397) (lf 1157552660737228868) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788145326) (lf 1125984577425653786) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3309935))) (node (node (node (lf 95118293049477) (lf 963859940924637212) (lf 95118293049477) (lf 95118293049477)) (node (lf 8120639543) (lf 9150666019036560490540) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 9224416946743304585224) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854496202495295672) (lf 135254024044626) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14362787992) (lf 918833290969448500) (lf 14362787992) (lf 14362787992)) (node (lf 12819325103) (lf 9372062995410194464846) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 108861181181966) (lf 6241820749) (lf 6241820749)) (lf 3514795)) (node (node (lf 1319057) (lf 1144052854756982908) (lf 1319057) (lf 1319057)) (node (lf 13356277897) (lf 141300800765972) (lf 13356277897) (lf 13356277897)) (node (lf 136905372803301) (lf 16778215444) (lf 136905372803301) (lf 136905372803301)) (lf 3293509)) (node (node (lf 8781505959783715618958) (lf 8043591150937750011934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 1157559258746617938) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 115454224252964) (lf 7852679251) (lf 7852679251)) (lf 3449251))) (node (node (node (lf 113810124972175) (lf 981874339568369694) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622809) (lf 9372080992216517935150) (lf 16711622809) (lf 16711622809)) (node (lf 16577716439) (lf 76969169682444) (lf 16577716439) (lf 16577716439)) (node (lf 140204578791643) (lf 945864778902454322) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 50031738724379) (lf 1135007172595253302) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564861) (lf 141303619682337) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 8781559984283183562766) (lf 8523603999) (lf 8523603999)) (lf 3473689)) (node (node (lf 1384489) (lf 6862900447727854010392) (lf 1384489) (lf 1384489)) (node (lf 1044953874094915720) (lf 141300398063652) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16846282987) (lf 945864778902454292) (lf 16846282987) (lf 16846282987)) (lf 3424597)) (node (node (lf 16174686383) (lf 6641602578033813061672) (lf 16174686383) (lf 16174686383)) (node (lf 8781587041621250719886) (lf 78074452492296) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13724936103172250681396) (lf 115459861659686) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3441023))))) (node (node (node (node (node (lf 1597579) (lf 734172510832263184) (lf 1597579) (lf 1597579)) (node (lf 16174686377) (lf 9298077839840896450600) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 9126969352) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028021) (lf 909818389160411174) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927828394321764490) (lf 774711505823563816) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 67623924949019) (lf 8855355988668131672116) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 7231871351402665394188) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663316666) (lf 1107996566926999602) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 102815008792731) (lf 954865386523361338) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548473) (lf 141296371269640) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 9076870019049658892302) (lf 14967038159) (lf 14967038159)) (lf 3440925)) (node (node (lf 57727649128485) (lf 8043618169236979400728) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328519692063703115) (lf 141303619682340) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 8389484621) (lf 1044946171204288532) (lf 8389484621) (lf 8389484621)) (lf 3359067))) (node (node (node (lf 11342585993) (lf 1144003925214478352) (lf 11342585993) (lf 11342585993)) (node (lf 64324987297813) (lf 8043591158634331406380) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 91268592222216) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 13288128562) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114910844559503) (lf 810742501865848876) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094074925) (lf 8043735281518988918842) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278171) (lf 9076870017950147264524) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457138711704186634747998) (lf 9224480030123436720196) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 103914386186381) (lf 954876381639639118) (lf 103914386186381) (lf 103914386186381)) (node (lf 178126521466949) (lf 1157536164304470028) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105567) (lf 294932) (lf 2105567) (lf 2105567)) (lf 3162407)) (node (node (lf 8560118009301034123400) (lf 6862972507520915324956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436448843) (lf 17248927854) (lf 5436448843) (lf 5436448843)) (node (lf 13503521126143666798638) (lf 91269800181786) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3260771))) (node (node (node (lf 1207006484530167821) (lf 1134996726496591896) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639143) (lf 8855355984270085161004) (lf 12416639143) (lf 12416639143)) (node (lf 64327135043605) (lf 130851011411976) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 115462009143366) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29139004497941) (lf 918829992434565166) (lf 29139004497941) (lf 29139004497941)) (node (lf 9298010295745849426076) (lf 9298140910026889052236) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 120410684874907) (lf 78068681310222) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056889) (lf 9003083092232709718120) (lf 1056889) (lf 1056889))) (node (node (lf 122606218076303) (lf 1144031964036055126) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630279) (lf 1071934785297694734) (lf 1630279) (lf 1630279)) (node (lf 128658162860194) (lf 1098969576328445972) (lf 128658162860194) (lf 128658162860194)) (lf 3375425)) (node (node (lf 61026049777679) (lf 9150566931048665137180) (lf 61026049777679) (lf 61026049777679)) (node (lf 114362968211596) (lf 1157536168196784198) (lf 114362968211596) (lf 114362968211596)) (node (lf 111225898279995991730552880) (lf 91262820859940) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3506545))) (node (node (node (lf 7526974222789667537028) (lf 756694358199435294) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639529) (lf 7600896323561772761134) (lf 8120639529) (lf 8120639529)) (node (lf 14564384979) (lf 639588116256112652) (lf 14564384979) (lf 14564384979)) (node (lf 68727731871803) (lf 135255903092846) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10330573028833030774792) (lf 1080962877555081268) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 9298239994716249522262) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 134149948997646) (lf 8389369885) (lf 8389369885)) (lf 3293453)) (node (node (lf 160532187676709) (lf 6862900443329807499280) (lf 160532187676709) (lf 160532187676709)) (node (lf 15637995657) (lf 141303619682324) (lf 15637995657) (lf 15637995657)) (node (lf 136905372803241) (lf 127550328553492) (lf 136905372803241) (lf 136905372803241)) (lf 3293511)) (node (node (lf 3288719377) (lf 9297996769550045495326) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 1157560359734657128) (lf 122609439695047) (lf 122609439695047)) (node (lf 8255332435) (lf 1044943972181000228) (lf 8255332435) (lf 8255332435)) (lf 3219847)))) (node (node (node (node (lf 13221601413) (lf 783715955024183312) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 9372080988917983051816) (lf 3691421747) (lf 3691421747)) (node (lf 7583965201) (lf 1098953083653881864) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 1107976775717503014) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9346855575561) (lf 819747502097350696) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393243) (lf 9372026952319524274228) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 108861046964236) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084797) (lf 1098993765584617522) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 837756402579759242) (lf 1080966176089964602) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1515697) (lf 1157552656710696968) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 747682203089190932) (lf 14966972575) (lf 14966972575)) (lf 3359007)) (node (node (lf 89464347826477860678565896) (lf 9372026936926361485336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410416455883) (lf 17248337958) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389533741) (lf 1044950569250865172) (lf 8389533741) (lf 8389533741)) (lf 3539291))) (node (node (node (lf 10403029131) (lf 783715955561054232) (lf 10403029131) (lf 10403029131)) (node (lf 134153036562613) (lf 9371756731943835041836) (lf 134153036562613) (lf 134153036562613)) (node (lf 7718232147) (lf 7748380183268449107976) (lf 7718232147) (lf 7718232147)) (node (lf 136905775308983) (lf 15972810802) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6493974569610265067656) (lf 918828892922937388) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107757) (lf 9298140900131284402234) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 78068681179150) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889967) (lf 8781695125257353756746) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 103364831715468) (lf 1117005968225271886) (lf 103364831715468) (lf 103364831715468)) (node (lf 178126521466949) (lf 1157559254048997388) (lf 178126521466949) (lf 178126521466949)) (node (lf 1777825) (lf 111055640756244) (lf 1777825) (lf 1777825)) (lf 3326247)) (node (node (lf 4094009381) (lf 8043618171436002656284) (lf 4094009381) (lf 4094009381)) (node (lf 5167996941) (lf 141300398063666) (lf 5167996941) (lf 5167996941)) (node (lf 132507191861423) (lf 107762474844186) (lf 132507191861423) (lf 132507191861423)) (lf 3211625))) (node (node (node (lf 112710479093899) (lf 774708756574732316) (lf 112710479093899) (lf 112710479093899)) (node (lf 16577454263) (lf 8855364991469339918380) (lf 16577454263) (lf 16577454263)) (node (lf 134704470319301) (lf 1044909887320375304) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775456473) (lf 130855440597066) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282224793) (lf 981880387217866798) (lf 12282224793) (lf 12282224793)) (node (lf 4228341791) (lf 9298276018015710412876) (lf 4228341791) (lf 4228341791)) (node (lf 999919527894007962) (lf 747675606824828942) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105593)) (node (node (lf 270367) (lf 1144034163059310682) (lf 270367) (lf 270367)) (node (lf 21878194247) (lf 141297579147284) (lf 21878194247) (lf 21878194247)) (node (lf 134155989721284) (lf 13288128532) (lf 134155989721284) (lf 134155989721284)) (lf 3506497)) (node (node (lf 105015105872015) (lf 9372080982320913285148) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 1157552661139882058) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731804368) (lf 409636) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342709))) (node (node (node (lf 7527046286980976582788) (lf 819744752982736926) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639129) (lf 9298077843139431333934) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 9395404812) (lf 135804653068499) (lf 135804653068499)) (node (lf 114248065300118170422165562) (lf 137455463252086) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 972878685320454280) (lf 918834390481076278) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516157) (lf 9298276037806919712880) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 909805195020877838) (lf 8523604059) (lf 8523604059)) (lf 3440913)) (node (node (lf 161631296618535) (lf 9297933711458680799248) (lf 161631296618535) (lf 161631296618535)) (node (lf 14564237449) (lf 17248239642) (lf 14564237449) (lf 14564237449)) (node (lf 1925227) (lf 137447141163028) (lf 1925227) (lf 1925227)) (lf 3244363)) (node (node (lf 7583703085) (lf 8043708244528061857822) (lf 7583703085) (lf 7583703085)) (node (lf 122609439694991) (lf 1157562559160598638) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867123) (lf 1071984262045827108) (lf 68727597867123) (lf 68727597867123)) (lf 3416479)))) (node (node (node (node (lf 145138219417609) (lf 918823943845543952) (lf 145138219417609) (lf 145138219417609)) (node (lf 7717969971) (lf 8855220876281263800364) (lf 7717969971) (lf 7717969971)) (node (lf 14027448465) (lf 9127100424) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 9224263840848648126502) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 82209907429036952849072140) (lf 954855490918711336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1126004373065261210) (lf 9372026953419035902006) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 130851279847436) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245757) (lf 1099005860212703282) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 981886983952621706) (lf 927853684363739212) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105521) (lf 141296639574028) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 909811792090447892) (lf 778329) (lf 778329)) (lf 3490079)) (node (node (lf 128105521160359) (lf 8043492070646436053020) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314800843) (lf 1318962) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844128178220) (lf 1126015363751493652) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3440993))) (node (node (node (lf 13624369291) (lf 878304192119652376) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 7600896322462261133356) (lf 1499191) (lf 1499191)) (node (lf 981902380739748034) (lf 9076545756577952743432) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136356019486902) (lf 108864805060676) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 221205) (lf 981879287706239020) (lf 221205) (lf 221205)) (node (lf 12685107357) (lf 8855365009061525962828) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357895706) (lf 1098956382188765198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388959) (lf 9224480033421971603530) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10551816850933027127310) (lf 1080980469741125716) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 15369674949) (lf 141296773922830) (lf 15369674949) (lf 15369674949)) (node (lf 942187) (lf 134148203511828) (lf 942187) (lf 942187)) (lf 3457327)) (node (node (lf 11812577420) (lf 9371783744745506291740) (lf 11812577420) (lf 11812577420)) (node (lf 100344237589254090412032012) (lf 141304022384690) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788374734) (lf 137449289236506) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3211631))) (node (node (node (lf 95118293082253) (lf 918823944650850332) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 8855419034664868462636) (lf 3825655861) (lf 3825655861)) (node (lf 134154915848388) (lf 8781559980984648679432) (lf 134154915848388) (lf 134154915848388)) (node (lf 9445854497302812360888) (lf 127557442535506) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12215107736) (lf 1144009973803499566) (lf 12215107736) (lf 12215107736)) (node (lf 8523341871) (lf 9150666037728258162766) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 8781397854696597929998) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 1319071) (lf 1144046259834699888) (lf 1319071) (lf 1319071)) (node (lf 14027382981) (lf 2105364) (lf 14027382981) (lf 14027382981)) (node (lf 1621361844068098088) (lf 15972810772) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3195205)) (node (node (lf 1071961176731410598) (lf 9371720695450234617886) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197523471) (lf 1157562556744679498) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011328954544) (lf 15570108452) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3375481))) (node (node (node (lf 43433863553039) (lf 927831144039825438) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 9150666020136072118318) (lf 16711622837) (lf 16711622837)) (node (lf 16577650899) (lf 693631310845132812) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140411) (lf 1071964470836232242) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 50029859676187) (lf 981884785264377910) (lf 50029859676187) (lf 50029859676187)) (node (lf 499761) (lf 2105377) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 8781532962685419290638) (lf 6376054815) (lf 6376054815)) (lf 3358995)) (node (node (lf 95668787273890) (lf 9372080975723843518480) (lf 95668787273890) (lf 95668787273890)) (node (lf 1044953874766020804) (lf 141298384551972) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 8255299691) (lf 1107993268392067092) (lf 8255299691) (lf 8255299691)) (lf 3408207)) (node (node (lf 11879702701) (lf 9371927861033094037534) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491791) (lf 76974940848136) (lf 131406606491791) (lf 131406606491791)) (node (lf 66528305913909) (lf 11140481062) (lf 66528305913909) (lf 66528305913909)) (lf 3359103)))) (node (node (node (node (lf 10268778629) (lf 981874338628845584) (lf 10268778629) (lf 10268778629)) (node (lf 29140480991253) (lf 7527082324569524437036) (lf 29140480991253) (lf 29140480991253)) (node (lf 1974481) (lf 1071931485487136776) (lf 1974481) (lf 1974481)) (node (lf 69827109511283) (lf 9076843010646034153510) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 97316511015053) (lf 1116985077504344104) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094124085) (lf 9298077849736501100602) (lf 4094124085) (lf 4094124085)) (node (lf 2040025) (lf 1044912086343630860) (lf 2040025) (lf 2040025)) (node (lf 140754468896956) (lf 1126030756914511922) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 85835946946058649289785356) (lf 1080976071694614604) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 17248124940) (lf 1630403) (lf 1630403)) (node (lf 729169) (lf 1098962979258581012) (lf 729169) (lf 729169)) (lf 3227941)) (node (node (lf 828759099802173576) (lf 6862963500321660567580) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8634004080183119200394) (lf 17248600134) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574767) (lf 1108019656671526932) (lf 69826572574767) (lf 69826572574767)) (lf 3539297))) (node (node (node (lf 42333143965709) (lf 963859940656201752) (lf 42333143965709) (lf 42333143965709)) (node (lf 65425170161715) (lf 9297996777246626889772) (lf 65425170161715) (lf 65425170161715)) (node (lf 1744981) (lf 108860778528776) (lf 1744981) (lf 1744981)) (node (lf 66528306077785) (lf 134153572876356) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 679963) (lf 1144008874291871788) (lf 679963) (lf 679963)) (node (lf 16980091061) (lf 9298113888429124780108) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 8781343811501069385742) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881518900173848766) (lf 9076870056433054236754) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613844549646) (lf 981902377450422358) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747289221) (lf 882794047180668942) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 909818389160312852) (lf 1876131) (lf 1876131)) (lf 3391803)) (node (node (lf 1433647) (lf 8043708243428550230044) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1157555959272161348) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696787118) (lf 9224263834251578359834) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3375473))) (node (node (node (lf 112710479093893) (lf 1080953531236483100) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825639465) (lf 9298239971626505338924) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856315822162) (lf 9224479997138087886856) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056315) (lf 137453047332946) (lf 2056315) (lf 2056315))) (node (node (lf 14362787998) (lf 927840490224205876) (lf 14362787998) (lf 14362787998)) (node (lf 12819325087) (lf 9372081009808703979598) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 111060204470286) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 15638077639) (lf 141301337702420) (lf 15638077639) (lf 15638077639)) (node (lf 16712016101) (lf 107756703334420) (lf 16712016101) (lf 16712016101)) (lf 3342661)) (node (node (lf 1071961176664227982) (lf 7600896314765679738910) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405666967755) (lf 1157562557281550418) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 127550328553508) (lf 7852679219) (lf 7852679219)) (lf 3473785))) (node (node (node (lf 113811198713999) (lf 1080953531370700830) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 8043618184630142189620) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 1044912086343516172) (lf 16577650887) (lf 16577650887)) (node (lf 140204578660539) (lf 1071965570347876402) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3959676955) (lf 1144014371850010678) (lf 3959676955) (lf 3959676955)) (node (lf 1564857) (lf 137449759055994) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 8781596013080202592270) (lf 14967070935) (lf 14967070935)) (lf 3490073)) (node (node (lf 22542605918217) (lf 8043492068447412797464) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766020744) (lf 141300800765988) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16040943819) (lf 1044943972181000212) (lf 16040943819) (lf 16040943819)) (lf 3359063)) (node (node (lf 11879686313) (lf 7822194198753371848744) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297806) (lf 8559928836122088685576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724918087124272185396) (lf 130853024677926) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p28276 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc3418b81bd14c206c45bc49cd8a620c5c1868037131f06e44abc3c50e733ec452640518d9a1b2c3688af30d9e2bc401d8051131e054c24782691f562a3c4e68319061a04ac36586d10e7225544ab8f8295d3054c7df4ae38d9e1b34788474b85f6039c3a586fb8fba1bea55ac53106320c5c03f80b28e731b2c3688051131e0c5c189830d0016003c39c8ab5035215241158fa48e731b3436586d115e61b3c578852d06260c3439c4ab58da21b3c3b485490ad927364e684e7018e3f2c38280e493f31d2c17d473988ae08d45718f13151d1c3e7bb82fa8dc3054c074809b0dbb1bec3ee86ee845f054c3f086dd1f5901467ea803b0da21b2c4aa895706320c341828009005a00bc01887391ee627344fc822f15da01440698ae909ee3f5c36686cb0da22bcc15884e702a21b04186830502461c0c38586e10dba1c3c3f9813b0d2a0b3c32f829715692bb636686cb0da22bcc15884e702a21b0429382d31fb2048c381870b0dc21b7438787f302761a54278865f09a62bb27ecc6cb0da20c341828fd68e771fe439d4fd781ea0a4c55a422f8d961b443668af30d9e2bc4189830d0bda17d41178a8e9fab14b418c8313001603ba39cc319061a1ce27aacf5502453f4e3f086ff8f3a1bfa7e8c03500113f3e36886cb03a216e27e6c2510c693f2e15881249f933f143c946f18df61f743cb46db8db61bc27e3c6df0f1d3f163fc870e9f8714843c986e10e1e04ea7e0c47508713efe074870502491f463f387d09f7b1b3c365847f0c653ece36786cd0a7e1852024c04900113ec636886cd0d963ec47d98af29f7700c40044fb981822eea7dbcbc307522f527dac5210c8e1f6c3cb4fb38b2229927d8c6d10d9616342c98a609f5f14c429683789f5b1bfc0724f138bea3c4a7d5c313061a08aa7d4c6d10d9e06642b646f58dbe1bd2526ca9714993e9e77085389f4b1b3c3668614959b3e0c0954739805e04aa114c2290e721be2526c6cb0da22b343668a4d15a13e8e2988319062e009c05a4a4d8b1e29327d0c23d1e713c1629c8f0507113e7e1958f8f02c51c1638287ef0df12a6636d87c2952f0c5c18681b4952b1b4436780290ad928ce00681a892030c5c18681b880a31b2c3688a970d9a2a640288a94866b1b3c366854d0c250186198845680a31b2c3688a970d9a2a6447f89010a62163c519805107820f1c01880610011014636686cb15320cd43688a970b1e28cc47f8901062e0c3402881b89f3b00dc00446d981361bbc36c86fb01cd014602880089f370d3c7ccc32d1f2f3bc43b04a958b1a2a527cac7d90fdb1fbc3f64f93864e1d7c7c8c72502cd3cae79581709f1f1c8c3aec7910eb91c0636f87009f1b110c5b34f898bea2e1c7c48b668eab14e43aa8f8b8fca1e827c4c21f17693e1e01981169f0b05040884f83805e00223b4c5310a5a003c00583808dc71f94371472f8e5e1da41a74f8188ea0d527bfc03300113df611381669ef71b2c28685349ef30bec3228f778fb61d2a1aac31f06a93d9620c8f649eeb3d540924f5b8a4e1b2c7ad4f73860a149c0a54f71805e01a27b7c59d1edb148479e8f4d0f251fde3fb87f90fd53dae0ac82b705b60c6a7b4c439099d3b3e18782ff1d9d3d9e0fb81b89ecb0cc41bc4b23893211522ebc6d1083e175a590cb2116460c6a1e1c33107853d8e36885d68e931d2417d4f618b86169a7a7cf4f05f53d7e0af819e9ebb0c7c0044f5b87f610042bf85b89eb3121c7aa4f578dbe1e7a3edc6d90fb53d5629087050fde1e527a3cf47023d1e6e36e879b0a413d4e29183fa9ea30bec79e8f4f8e8e3d363fc87f68e731fbc39c4b7b96fa2dec18d4f4b8ad6197258dcb1d16360c6a7a4c2bb04593d1e38582fb0dba1d3a7a2cb9b172e0c6a5c6cb8d171e0c6a7a1c2db05252d565aa8b5706351ca629c872902dd3d0635786388e7b1fe439e4f3f8afa151a1dbc385076d1ab636184f90d593cf636186ac9e771fbc3824f398d92171c17d87c30f8a1d3279bc7d30fd13cd629087870ff21e4a3bfc7f90efd1ece3f287b29e671b4436686cb15be167c56c4f318a620024006800b078d3cbe18b830d001e06f2791cf2306991d9e3c887669e5b05bc0b28f2b9e1e1c9a5b8c02d16e13ca677c834c8daf1b5c3974f278e5e0d443b4c6d70ed13c861e88f209e4b1b44367856d02fa0d340b78f238ece1e443964f218aea3c0678085388edf1f4c3b74f1f8ae214e2392c6d70e493c76186830505261a1278dc321001e0ef41a24f19862e0c34018800f077a06d40364f178a721e9c3bdc7bb0ef53c5629c87298e521f9c3d14b71801e00225a7cb4f16e202dc5ac4f1381962d9a788c44f0c253c3e3f2871a9e1b1b3c3668313061a3c2e11586149dd73bac5ba46e58fca1b92784c5751e0f1b541c54f059dae1dba781c5ef15b13c063d4877107193bce779832a8ee31e443b846d58ee214e436a87a89dff0f3c77ec38d1df70d4477cc7630ed93bde1d48ef587160cbc779c76b1de31f943aa4eef8d9e1b2c23986329ddb00b404e80889dd702dc5b24ee983620ebc08d80469dcf002c01680089dcb0ea41974ee38a720d44770c7a30ec71f9c3b146d38da63b7e3d285389dbb150476dc47508793b662c8859315d53b5e3e987a49dab1f9c3944ed3974a06045bc4b4f817202f45a74ed1862e0c14767c15f03a9) (q (ReplayFast.packedGroup 6 0x1e962f98a088cdf176c2bb868d1e3e19bc79b87a482e73c8c0b94add8fa61ee2369c5770bc21a8c36947e98eaa0cba369c6710da61fa2539cadd14e6167c56b4ad18ece0d42552c14101bd2a8e4e586d10d962a8c2cf8aa4959b014401c8ac58b1a29323d3c7a70a712ac62e18ba4953f050404547b78fce1eda54ecf2702e52a6e78a81728f571eac29c47a38f4614e2548c45906a129f63348667007129c63668a4d153e198c54d4a1794e2163c53a4a15942e167450a4a65953a296e2c78a9e94870e0c57684b3139d283e51a8669148927ee51c866514b1273e1d78b309397168c2d08050932326dc4c7cba301762d5a4bbcac7158a163c522495f8a723b841a64901949a1b443668ab70b3a290c2c78ab88f8f0544064826501d11f0e30685468f7b080405847358af2169c1c487710f791cce28186be8e5f1424240437d88460824059437b86f614ac1be4719858a1a72379c4190a69171e36485c68de31084058412f82b204ba36cc5250789147e2498507082614d20eec5211f9204fa0c7c151054603f4090418d827612d47e3871881cf1224072405d82aa00fc272812480b70544156803d0249013e134848f009b148437880e4809300c41ce403980b600e4024802d009d00e601c800b0099016e18b830d00b606e439c405b8a620f1c01cc0490072013c01680350a620c5c186898e807300e436686cb0d9e2bd418c852d06260c34006800f025e08d407789cf152226440638b670bee0ce4572404f8d9a1b2c4ae895f0011012e397817080930124025836706b6013601c86cd0d960c642968313061a08d40778a7d08ae2a444c8804d16cd012e02480390d9a1b2c3678af500a214b418b8313061a08d40258a910aa6283c0d4835d0052039c22b8991009b032c572404b80722f8c5c186cd0d960c4c1868ae280931b3436583190a6214b418b8313009202cc4bb804b01de264402d8b17160a023c599404b80921b34365895d12be0c642938305009627ec0a5804f1f05012e36686cb009a14c418b8319009202cc4bb852d0a4e0c4c07789911f5e012c599807515be3c641fd404f8a6214b40078378809b1b34365895d12be0134004805f00ba272c532404d8d961b34028804d009e240453240498d9a1b2c3678af500a2004c0248553141e2b340148027132225dc0a98269091e103c0c686d8809700e436686cb06260c34025418d8076014436586cd0d9e2bd40248553141e00a44c8805b01cf00e436686cb06260c345b3823516a22a441108b5880b700e436686cb06320c4c186812f009708d44e780c71521012656680e706e2016c36586cd009225dc0aa801300961e74379809b00761b343658531062e0c341e381bd15a20104532404b8d961b34024897701ce0dc402d8acd00261b3c57a80510d821ccc3e385c70b3607740b48199141e099c0c640498d9a1b2c4ae895f063214c418b801b0162012c4e5804914c9012e36686cb12ba257c025405b802600e436686cb0d9e2bd402883190a6214b418b851f0a3a103c206897715a202c4013802500b6016401d8a0f132229944e78267055a2ba40648a5a81cf2b3402886cd0d961b0418c85310a5a149c18b8b4506ee2f2455880e70b8e103c204840d12ee2b7c56880b1077a0fea073c03917c62b3400986cd0d961b3c57a8313061a1f0c3e487c50ea61cd407389910052283c133818f15c72d8c11a82271521039e37e8afb0d9a1b2c3678af504d2123c0734acd80a21b3436581f303ea283c013897695631b3436585310a4e166c1eb840115bd07762988527062e0c140ee4a7d80721b3436586cf15ea14b4189830d046a115c54885f715c9296e22b8ae483bb10040ee86cd0d962b7c0288a7d0b421b343658adf0da229f42de8077169127de3e389e98f3a1bca4ebc1f5081e025a4e6c15301cd00e601c8f0c8097012c00446e18ed200221dbc4d7076d00e636686cb00722a5c53240398d961b342a486e10ed215344ae895f06320c344e68acd00712736298852d070100e637085490ed206ac2a6853113960f0401880650a921b3436586cf15ea01440138039141e18442a98a9102c22e0a4e5c6cd0d960144480c59115a11b862a6890113961ce201cc5490a9a14c4296837700721b34365895f1f8100e62a4854d0d9a1b2c3678af500a214c4296845315ca27342a98a0f06ee0e040148027002626444bb802103ea014420786cd0d961b3c57a8269091625744af8319061a00e401d86e101922b344e749cd96c62ef42218bd8867f15242a34039920200e418f873913961b3c3668313061a2734004833f0456185a4e6c313061a08ac7d949cb8a620f1a4dbc54d15c5268e0a98269091e03947e986468e171fcc3ce870a9337268c4e589b70206266a4d1c9f713d203dc558495786620f1a36fc31f1db50e565b78bad050e2e6a01cc317061a06e401c43938dbe1c6201cc039006a14c44ab4039939a0c5c182890100721ce41c98391072a2bc40ed830d063204b402886cd0d96275c4e7858f1345275e18c8f730a620c5c05880510d9a1b2c4eb858f12ee29f456f803d00ee2c4a4ebc0510d96294c50c89d714b6168407b8b7493ef03f407a89f695e715342a34af18da21b2c2db4aed96e60ebc58c4a6182a22982547c48b02a209a40648a6181d21c14090405180a22c7c36586d100a2) (ReplayFast.packedGroup 6 0x272c36886cf0d9629dc2ce8a7a94331dbc3308ede942b294c50a8a1894a7272c36886cb149e167c5294b0996e60d32583c09d02ee2c245838b7703062e0a584cb91161e06045844b9182fe06245c84beb8bea2faa370c02d0dc141362da86bea097020c822504983fa174a823c9ed01ea26f2822c2e90295410e014827901dd2d062e18ff70b2d2cfe59f8b410a69155e31e8556a0830b8c81fc26f04a540f60458087207707ec05a5039879e0e2281bc76f07111ba63748772a06b02dc65a503385be0a4a818c459205f10fc21c502d88b210fc21b502b899210f2814c2930d15409e15982929fff0ea47ff50259ec60c2434f502389921b7a810c3231f0539f61918f7e965735f405c8e7c96532cac594831aa03f183c34445fd8c7a17f280ec41b1ec5358606080bb1ac1406e2208d46990f0ebc1d48c86a033080c2e950178a721d9c803501581ae125c2404f359e6a12d2809c3d107113d3e7a786aaa02316ec10480889dcb1dac7788ee4a01f057c5b8406f887e10ea035c06f000201aa399c6890d0a0b9c399500d8d161a0c805c2b90d3d40261388658a00b4014033500787a20d32802c2c10369400e1d48edf0a721dbc3ae8fff871612947ff500188b20d3a7ffc43b087e0cba7fec35f06c63fd421e846d0a693fee264843a9ff3153422783449fef1ecc3d04ff5897614d27f9c49308713fc6344869f05fa1afa7f7c44f0871027e04f8064832f065c0bb4fed8a720f445684feb8836174a7f4c4150ba53f9e3b3834e9fcb15f43144fe38b8615620c9c19302ed3f8608881590a693f7e374875e9fbb09a43a84fdb82fe058a7eccfa71faf0f3c1a84fd38e2e0bea7e5c4a507193f2609d8fc78e2e1d023cac7790f293f067d3834e9f7f0ea47824b858eaa2e127d9c4950cb13ec618e854b0a8d3eb61298fa984de03627ccc17f0e513e5e0608f8b817635a27c3c53d1f0517fe31e85fe9eef0a447ab4efb87a23bec1c44f7580663dce0a080849ecb2a642e34291851e0a427abc57d0d161a2435a869706353d2e1e48f049e8f0ebc7824f33883a02ca148c29106352cce162812e8fb31f643f6869495e70ebc022c08f00892a3e10c8618934702ec69447f9840e3d8a3f7c3a908860cba3f3c18902c51f960be81768fbb07440bb47d385861a7a3e8c02f001e0c740044629863a2bca2fdc63d0f461f4431445558c7a17ec2c685548f9b0c7c7c147cb875e0e223e3c3d106a11f1601280b2831b053c0c647bb82a23dd23dac1511e8d013e0a9804e8f5f1384547479d806e2cca3c8c48d0f8d1e3636389a281cf054c07347538d9e3d2a323c6c70c8d1916363864482470544091412182a2048208fc151023d04960a881248d531b0c35446ab8d861aaa353c6c30d4d024e0aa8092812b055404a46438d8e190a04dc1550135025e0aa809681d3054c07440e582a60392071c15301c51a5636286948e871d4c3a1470d8ea61c323c2c79d0f191d163ce87848e2f1e7438b46e98e8a1ba2373c7910dcd1de63e287788e6f1f1439b47838fba1e0a3bec7dd0ef91e263f787888e7f1fbc39f40c38ff2030a3c3c7f90f0d1eb63dd87cc8f531f4c3da479f8fce1eba3ccc7e50f951e5e3f287ac8a731ea429c45218f3e14823cac7990a411e4e3cb85208e9f1e54290474d8f26148217dc74f05f51bde3a682fa81871bdc0614f238d4615dc2d44b71863a2dc209cc14f027104ee0a7813a827b053c09e4137829e04da04cc155013104fe0a7813e8e671b2c39947198d9a1c623dec15d0f791bc60ae86f080930c8402449d782aa275a0c7c4db031d3c7e24c8f64878710641e14f1993963cca05ac15d016902be0ae80ae81670574059412b82b204aa058c15d016104a60ac8128825b0564096439f86420e7a2eac6d10ba9174e36885d28ba31b442e845cf8da2173a1a2c31d068910e61918438886f0c8c21b443b864610ea1cdc32107350e8e19083a281df056c077417782be05da1cec32107390e8619083a08d3f1b3434f465d8d9e19720bcc15f02f105ee0af817a8d7f1b2c35f465b8d9e196a32cc6cf0cb1195e36786568cab1b3c32a414b82ae052a35ec6cb0d791aee36586ba8d731b2c35c469d8d9a1a7234dc6cd0d351a66366869886fb05741be47318fba1cc23a8c2fb0a423d5c3a847478e8e0bea77ec2fb0ea61d4276bc141010d3b162528b6697df00b404e8068953f00cc54f45a58b4a2fbc75285eb1d892fbe2f385e91d211ee62bd845d095e3bf22d2c5e30bca178474944038b8616941fec5391dae1ee20efc4030a4a0ff20ecc1d90602077a5c2c3a906552d963668bef170a2efc5f58b650d1a111c1138a8a9e2b3ea47d74f13869a3c463b1871c8f431e8429c4bc78daa0e342528bc708793be62bc8f009dc30ddc006837e9db71a0c5e4c4a51e012f1e22c8ee2887b0c8c21e4bbd9f2e0d3a5cdc01901092e3e77c838c96eb3e641a64b739f2e0caa5b3c1411f0d2d8e0058f8296b31b3c36586350c6608dc22c8a9c86330c6429883170166002c0584b578b862f2a5a8c63d0c512cce26383a296631b3436584c50d052bee2658b4e95eb2bec57a8bca942f1b443668a169633184c5f54b13971e071c5d34b058d1a00e257dc3d507ae2f1a57ac3d117a12b9600e80dc95c7059c38dc5391f161c6a56fc6d10d9a014457586651555))) (q (q (ReplayFast.packedGroup 6 0x1a4e7fb8598803f007c4c7464180721b443668a7914e918fe028858d0071100e21f8616873315c43d08b410f662f9c2cc85490d1a2fc2025c17f00950e4601b84c7074106365d38b91031a014418cc549156106365d68b91160a2ea200fc53b166214f418b830d060a007c578879d1f020a5c0c683950632076c7758aa314cd0c6629d853f0a7a00d41cf8f311f5d063629d8b310a7a007c3ce8af10a9a0634841830d062e06d418282970da21b3c36686cb06260e541168a37148228ec51e8a3f143a16745f5418d80620ef41cf401f8a762cc4212853f0a7a1b4436685310a4e0c34182801f08ea0a5418c8009006e00d4018839107320e547ad814b1ece04b439c9083146a28fc4cf8a3913a6138c277866301ee0b640c64319803e11d429d84770a7e14f40008319086a0e847988f1e86330cec18683050a762cc414a86d10d9a0c5c189843b098e0e3c1ca84030a9208b40da8319147628d42c68a3e86330c3418b81b50d9a420c7ea812b00d60c641f88b650c7e1b440288aa913122a040658b688c7f164452d44038d9e1b34189830d0456185c2a7401f8a7e14f421e8439073200241a1853f0a7a10f41cc8009098e14c42968527060a418c2a4840307d6052c1c0801f01b1100e2a4853f0a7a10f41cc8ee10011070e29883c1074a15d429383ff0da21b341c4876b0f66100c2e1805115b241f42cb8f05175219842a681c28aab152c5d244038a620f041d28575174a0d6c5c18b9e838714c429383ff062e0c140ed81c30aea1b3c3668a17162605dc0be8403074a0f0419883890eda1e7c7f18b1888070c5c18281db0a62149c1ff8a1703562e9c48085931e310eb62988317061a06e41e28b1f075e24045d341c38aea2d0c2a885310a4e0c5c18281c308060ffc0ed83ad0ed22c7c1d783a71e09100e36886cb08060f2484244038bda3b4c2ba8fbf1e0a15540079096838717b42ba8b430386100c769908f07923efc2aad0871789100e29881c31686149c18b830507fe076c1d683a70aea100c7df8bbe880714c41e086d10b8641dc55b43ad8da21b341d641c396861b4436685310a4e0c5c182855507fe076c0e183ad8bb217741d685c307aa3c0c52943ad97da3bbc5ed41c383860e9e1ea8ba6838715d478283ad074e15d436886cd0d823b7c3b78add071a2bdc5d385c314a6100c7b08ad90c8218fc27782d703861a4c3a845559686423c1e48554a11f1b443659085a10a16da2aac5ed1da615d43d387ad0f461e7c2968f05074a0d1421f8555210e2fd483fceef08a93b4e84390549687154436886cb174242448478b4320fe2e7c84c85b70afa3b4c1d29095175a15d42ed901716753b4e2ba8ed316762e0e1e88b829da71b2c36885b70afa16f40df85750aa2074418b8313061a0c145d68b8d0bb63b4c3945099973e41fc8488ba10aea1544298852707920fec84a83a517054256016800f0a6214b418b830d212a0dfa83fcb43211e2e8429883c520fe0f245cf8575212e2e0a83fc6d10d9616dc2be907f212f0ebc58f507f9dda1a345d64eed862e0c340dc86cd2106292a5a1cba10a62149c1fc8b43078a2f2e5cf8317061a06e45d383cf16ae24025a1c5310a4e0fe4847909117421544296837f16862e7c18b830516ae41fc3668317061a2f2c2c8858d036a29425e5c5750da21b3c36686cb15ae2b6431e85ef17da42643d14b578da21b3418b830d0b860f3c56c8593036a293a5a1c575062e0c1484b8b57179641f41ea8b431dda403c0eb507d8da21b3c83e50978aea0c5c1829097213641fe1e88b491dda075c0af907ea1371b3c3658f05071217643b68bed21331d8c5488632a12f15d436886cf0b860f3c83ed07d15ad425604e9093836a01a2847d08f17514246298852d0aa20dda847c5510a6214b44c88376a11b0f3c5cf508b862e0c4c18683051e89421e18f857d210e42260af8546a10f1b44365857d0b6e1b443658317060a0fd42be81d50b7142162be8baca1072de40d88b1ea1030c340168033025941fe5b88b48a0fb1b443668ad90bde3c1283dc12f021d41e65eb83a9178941de5d0907587522e727aac151055a010c7aa507380164082838c4af17451e663cc87a094670c5c1898a32a0df2e8c0608f44976b176c5da506d830205ba835c22702c92f662ec85dd17ce3bbc5ec506997aa2f4c5ddc5d90a712d7e7cf8b7894d72d7c5e08a6b177611145ad4ee18a6214b477050678a4e10d42664ed18da21b2c18b83050a86057c76881d707ea16da5c8cb91174d419636886cb062e0c140eb81d507e216da57dc6cd0d962bea831c52d20c3115c21c505f8ece0d325dac5e917692bee57d8682a0bb2f0c794ceef1e512d462ec8b50a0b714b421a8450a0b3071c0b750578bbe1e8282acbdf17e5414e44e88a30b3e2222828c8d70b3a23425efc5d90bba2fd47778bdea09f1fb43a74fb98066043c02980849f1b1d541964a7381822e8a529ca530da21b3c3658a7294f3167453c4f299f722eba5eec38f09992d7e5358f8d17b929ae220844716bd299e5358a6694db11fc1aa4a6b8da21b2c5358a6c97232eb43518baa94d716745354b6996d61a8c5b44a7b95ea29ea5c1cf2907112dde5d68ba90bb6257a5b9c3d5079e2d0a587c31706260c341828b9f16762e3453dcb131e49285636886cb142929de54c87fe94a7) (ReplayFast.packedGroup 6 0x15245be8bc10632176482e4319875215c43d5872502ce08845d74187879606bc2c88ba70632170c0c38555003e15c436786cd16fe2f3c2a5854917722f4c51e83b10a721eac3ae8725065a059c22085f7179a2b6c1a98438835f2e9c18c80390796167c2e185c5030e155400f86cf0d9a1b2c36085310a4e0ccc55c8a6f140e2b3c1ff83530106099c3198ac313da188424384f5029e0b645c48be70c8a15243eb87e31e9a3bf435481af176a0e621e5c319030e155436886cf0d9a1b2c56c83cb06a618ca1e5c531003e149c36686d10632061c56c83ff0aaa007c36886cd062e0c341998acb07a60f2c01d83af037a2dfc0d88a5e87a71b3436786d115de00e400f8fb70c420d4c57343cb80e21b343688a0d0d9e2bbc01c853f0a960d741a98ae7080618845c4818916210cce00f8531146d0c660c38555174e007c36886cf0a620ccc1e085f106320f2c02883d30c222b2455b8353158218845d54611803e15c41d48fb717821a8c2ec86a520f10f4e36886cf0d9614b43198eef06a6114456b8ab715a60ea42f98bc0879714c400f83c10d9e1b2c18b830d0b1a0f2c3198353036a24021e5c58f0b1a14c400f83c1149a15c430b83cb17e62f1482a8a3b17150f2e29d86cd0d961a0c25283870ed63bc41e94319974e0c642f88531003e0ccc1e081870aaa1b4436786cb079618443198f2907520d4c55b46118d961b3429d8683094a17c4298801f06660f040c38ba70ae218441d48fb70d4a17945d746a58d961b3429d8eda8c23014436886cf15920e1c3b5876f1de23b7c30f832b17850f2e02885f10a62007c19983c1030e15545d385710da21b3c30883cb0c2f007c2b886a30cc2198c7db86d48c23007c2938eef099a1b2c367863300a214c41e085710da2184433183cb978a41e45c58ac9140a0f2c19546118da20d4c56a45f1803e2e82199c54d17522e9c2aa81870a9615341998ba50ae21a342f88bdf17163b7c3d08add0f2e3d840df86d10d9e14b40bb8b930302282c2ab85f317ea41fc50445f18a761b34365831706260c3418283b38d060cec264906e86771b2c366853b1e390cce2a6854b030e155400f8ba70ae214ec36686cb0b8616345e78be30d1a2f645f48683094a1b520c3cba707660cec0c38333147d061e19d83b30a9a152c0c385550a7e17c4199833706ba18445b8861717c62cb41d7898e8c2f14fc3688a9716e217bc84183af148d18463688a050b262a5c50045f186760ecc2a6854b174e061c1ea85550da21b3c59b8b45169a0cdc1ae87a516050cee1d9854b174e061c1ea89cb0792155429f86d10d9a0c5c18280390c821674506833306760d7456583af08063d742f7802d03b517be58e81891601100e5a28b7116590ece5d3801f0da21b3429883c107662934201859d15950ece1d98531174e061c1ea853f0a7a14b4293831706260c3418283a9075e2cfc3708b2088072e9c298801f078228fc1d9854f0ae21b445028b790a62007c1e086d10d9e2b2402883cb07a70cac5ce43cb84ce17b43ac875d0f5214e42cb86610c3e0abc0b08a870c222aec26f848b0d2a3e5432143b38a62007c1e081870aaa2e9c2a88549076628fc298801f07820f2c1e983c90ae20c5c189830d060a100c5bd8b87075217ba201c531003e0f042b886d10c2e17c45028a090752100a30bc0510a62007c1e086d10d9e185c1d48ac90bde267a30bc53b0d9a1b2c5e0868d178a0d5482d86828be31b4418b830d0be22aec2c981b514a917c636886cf0d82137c20183a91592263c133848b15fa3ed22cac7db0f25100e5e0898f0be217e42c98ae287671b4436680390b3a41d45654187974e155400f86d10d9a2be45bf84030072167427c8a0d14822ee40c38bcf0a922f4c1d88ae1088e2d721d8c01f177215545d385710a5a10fc228832d1dde1d7483441878da21b34298801f07822b2c1d883b30d9e2bbc13385710aa2061c2a78617087e18441968a8d0eb205843d485948c2f17b436686cf0da22bbc01c86c115c2185c24582190f3614843f086430c3e1a9457181af1df9290600f854b06ba2f3c0c48b0c8807007c5bf8555174e1b4436784030a9615345e78bd30b860cdc1ae8b0d0f4b06243d28a0a88072e9c00f85310782100c51fc59d1589100e00f8b7f177214c41e08555174e15c42018bd30bde164c51d8a3d8bba17645e68eef17a928ee3d587a10e4a3bc40b385f9065917be36886cf15920cac2f7875488072e9c028801f16fe2ee429883c10aaa15c436886cf0a922f3c2018593036228145648b2703122c34195800b0eba28ec29c4403862e0c340da801f0a9201445bf8bb90a620f042aa8ba70ae21b4436786cd148e29741da8b270ed228ec3d08ae31de20864201832c9477007c29f853d0a761b3436585270cc2187c5eb8bd50d063bbc7c184ce8aab007c5d38555142f42345d04555861a0c5c0da801f0a62149c1fc8ba70da21b3450b8a5115b2170c2c885551571285e1868317036a007c298852707f22e9c50b8593120228de19983c0942f0c3418b81b5003e14c429383f9174e1b4452785c30b1a24042aac5550781274e18b8313061a0c142f48f4487fb3c8c2f083fc8dab1b541c3499f978214b421f8451064e3bbc3ae8bf10c3e14e24c7c6d10d9e2b242f98aba93130ea4195875d0aea14e23cec53f1f0d)) (q (ReplayFast.packedGroup 6 0x2cec11a81c3174d18f616c86aa83870f540e1461f89fa0b643a8461786b628ca308c52d08720ce422b45f18f461e7c7f143ad899204421d3c5310a4e0ffc59d8235074e0eb22e2c6d10d9a171453286d10d9a411c2c789eb01ea26ea2e2ca35134203d44ea43cb879600822aac435099d150636686cb0a861a0a1e9c6cd0d960c3418285430d0a042c14943998a620f4a194cfbd004106ae36886cd0356291452c858d14ad06ae0d586d10d9a3b641cc42978b8a0ca411a83a90aaa14c4010829706b60f0432f86cd0a4e2eac77784cd0a822e8a2e2c29700420d6c5ce4555852e00841ad855517390ca614b86cf003e0c5c010823507521a345d4853106b60f0452686630af6197c366830d036a0e64309843f20ce0ca41aa8759079240da2aac2350bc215ec5c24541895e2b1a1fdc5c706772a643ef429780420a5c7778bab06760a5c00f82350af61b3c36685e1175226dc3098b9d087e0ec61d487e88677008414b8eef174a08d42bd85db0d1a2eac31e87a30f4e1e7c3d6855b0bfa1b3c3668317061a06d45bc816114c50a5e19d82350af62e8c2f384af004208d400f8297087e3c1c1d283a9068a2e7219dc7690cbe149c26682350a620f141d8833b0bce08d42bd802107f606341d78297066b10fc19a8b2f088a2c5a1fdc57b1e0d0cee2bd86cd062e0c4c186830516520ebc19d43b1a0e208d219dc38b149a286456342979e2e10cc22c835507923c02010c021052e05a400f86d10d9614c42938317060a0fec0ea85bd0aaa0cec5874021861a0c5c0da829702d2007c5a182350da21b3c298831300e200842aa856d0b8a067c009837107820ec40c69083142625b45268a4703d2167c20784038b8e27dc04c4021852e2d0c0df85f10d960a5c0b48317060a075c36883c90b6e150c2a08403003e2d0c367852706260c3414a8ba50ada18440cf84d300423dfa308c30d062e06d414b8169046a007c36886cf0d9a1b0429883130ada17140cf8a9506e20f041d8818d210625b44c18a45149a28d45248a4b148e055420581f5091e09a427684d905a20a943a84403852e2d0c36886cb0806158c2be85b9037e0f242f8c01f174a3c945cf440388060a5c5a781690a62149c18b830507f2075c54f45c5803e1b443678317062615b4013819e88070a5c0b4801f0a62149c1fd85630aaa2e7c53d8b3a867708d45b98af516910a5e2988527062e0c4c186830508060fe41fd82970afa3f3c5c64297975a171400f86d10d9e15542b685310a4e100c1fd83f9062e0c342f8815f1e2a074419d81b516e23dd429883c50cbe08d43668527061a0c1414b84d30e72283c52189fa8be30c5c189830d060a2e322e2c5550a62149c20183fb062e0c4c1868305171a007c0af8f1516e2420a201c4030aa9158e2be8af08aab2d0c5d24403862e0c4c1868305171a007c36882350d963c5420185bd15e215f40e8856f173e2cec1e8899116ed100e00f8f15046a15d45cf8ba7079e26441a68ba90ec61e8c2ef908a8797007c84343b380663b5a19dc5310a5a009c7d18b7106f101ae55780f51391007e00f806b046b2ec405c8b5c830f2dac05c8bb680d7061c19d8235173a14c400f83c1076614ec36886cb00d616e42db852d0796002c7ea8ab51616100c2b1858f131625cc00a85551409158e365853b0da201ac2db85b9156a14c400f83c10d9a14b44c68975002a281c2aac5630701100e585830d062e06d44b68983002a2d7a1e5c1870f3a0cea11ac313061a0c5c182853f16aa1b44366854d001e0f2c5bc81b5175208d4810833d044e2e8c2228a891516163c511433b8766007c2988527061a0c1419d8b6f175a134c14b84b308060f042a68ba90bb63c22201c6cd149a2b1c3328a708767061c00f86d10d9a149c18b830d060a0e941d4863f173a153400781b517520ecc5d6868d0796134c14b8b6f09662bac2c889fa87970c3418b81b5001e14ec36886cb00d616e42db801f0a62149c7b88ab500fe0d741fd43b38a761b3436586830d0a0cec017810b00d9061e182853b0d96061c1868313062e1b341d943998da21b344bb4187830e273c0c6854d07320ebc5974399831a153434683af060a0c341898317163606f436886cd046a2c5c1138a2d0b222a320c3c01f0a620f147768bad0af6007c29883c5149a19840c343338f661daa0c6c31706260c3418283af07522c820c3c6cb0a761b440358f4b0b6d01ae0c3856306660c5c189830d0352008401381b5031a420c0358f71025506360c38563003e0c3418b81b5062606a4199818d07620f2c5d3418d8a5a14c40c38563031a0ddc2a6801f0a4e0fe41868317036a0c4c0d083330d9e1b2c2018a1502ea18d420185310a4e0fe41868317036a1b4436783990aaa2f3c5e98bd50b8618f452e4555875e2cb45ab8b24880714c429383f917a22f2c5f0418d861a0c5c0da81870626158c0d4802700420ccc00f853f0a7a2e9c0c68f7121063dfc1e5418d803e2e840c38313062e158c0d4801f0a4e1b2c366853b031a1a0c2678eef094a0d745d3857106661b443678ba5173a2eac2e183a900a22b2430f8f06831b3ef40c643d3878a2dc41e043cb8a62149c18b830507fe076c50a43b180162fba1ccc5310a4e0fe450b890086331c6c0b241af87563c120c3c3cb035e16445d385c30aaa061c5d283a90a96) (ReplayFast.packedGroup 6 0x27d44b489bf13e125960ae814d02b2056c4d789c9138e25944bd89c505060a144dfc6c504d2123c0fa8efd134b1f8c348c68d0c850a1e32f8529060603cc35d861d0d7a0c2c34e815702b21544520828705060a1434889a5138e03d44f949a592fe18740ae814d02b21b1c134848f0c8a1f5c3ef87e30e762a6477e89ef0b2a276407a84fb09ee25944df89c3048a079c2da8631134927662cd815d02ae25a44c881e713e216b44ec49ef8b3605740ab8a4301ea25a44c8840b13e216ac4f74a438b3605740ac89651322102c4e285ab137d1a46185865f0d3a055c0ac8a430d222722521c0f509ce27d24bfc15702b2056c4bf80f512f516563638269091e16543224a418b3605740ab814d02b2056c4f08971155e26bc4c38aad0d8a139c134848f0c8a1f7c3f08a9913222aac2d58aa109f6102c3cd46638a660c542b38f6281e7055c0ac80f3133505b636d86f681e70c2c32f869d02da198c0ab89e102b203cc4d74a3f84b6279e7e9813e82db055c0ac86690cca05b2331c15702b2198c040c08113cd28f651e8d370886379251ec441088a34aa51dc48b0be6190a51bc6bb0a4e1afa51ac063025d28ce3608354943309443704a1788260d522c4c5890c01285615d822a94270b0c7b34a0f874210441d14a0d836e22ba505c0011f09282628886ba940f131c21e4a05877a0e72500c581201917be208843d0bde10ea4ffc5710f4127ee2bf83a293db0b3c1468fc7027927ae0d8816293ab15dc39449d38d5e16da4e7c15d02ae0fac04346938d1a176c34949cb81ca1bec4fc49bb89fa0b6409e49b785621a524dac31b0249155627f8554837700cc0a0907a836f06dc18481ba934300ac24984210385267e2bc9038932307d420785c6931f0ba428885ad0d7d1b76134848f139a1b7404c498d892612024c5c07305aa04fa0d3c26d03f205d40d3498384d2190a4bbc2e70a1218c435f4975806a0fac1cf45bd86aa16ec2de857d072925ce2bf83f1073d25b6125817a8f4b1e94480c90107aa0f5c73d49019d0a0f4473f47cd85da14440a547b388320f1a3d2ccf319da0f3c677479d8a0619fc35d46cf85d61b3a3b4c5b70b7e1d4e0fe8f628d8313fc36047398b86165a379d04f0d291b860e8817a8dab18d431c84950cb91b4628686bc8d9f1434826461784f2035a2adc6170ab51b36262843c8d97134c21e4199833205da360c49304690e361ea838c8d4b0adc085812a8d0f0d640e146818a1e14442df466f83fe0ad40dc4641888e0cb231fc559069a185e3b387b08c23107c2e745ef8922171628381c28ac71abc3194541898a0e821c4c3a9071114d6160812a80ff16dc03f85b88a6318bc804452d892a196a293c57d067d147e23b843887a709ec3a943cb818e039a1d3c2cb04ae1d221ccc2630bea190a1cac50905ce18c435d4353894609f407743498926128406e4339867e1a7a19ac0ef06530dc422b431b8e0a039218bc4a30cb90c4e29f856c861b131421d401f803e3ff2182c01f1eed0a6e00f8f568533007c7f04297803e3fd2148c01f052108d600f86f28467007c28f4231803e3daa0e1c01f0a6906e600f831a83570a6417e829a804308cc1838230803f008400f858115f506361d2818787920e7a0b6c06b13e9020607b89b4807318047c887ce803f00e400f405194ee171a00fc08100420c8400f86d10d96151c0af90650b722e9a01cc18702da00e4346866300a218fc566858f003e1b3c3668ba90c26185421f821906622e747c98b788073061c0b68a7d0da21b341868305007206ac2cd803917220c5c18281c303ae06341e481b883871b3c365859b00723f345c841b98d961b3c319859b062e0c4c186830503ae2e340c68b5906a62e7a0d5c59f052a2aca0c6cf190c8105b62cd81870d9e1b2c18b8313061a0c1414a81ab0d1a00e45c88f450c6618d43378395030e15cc0c680210f5614e436b876702da2b7c2638a7282db08dc22c8039003e1b44367831706260c3418285c30b3e16745d2856d02fa05b41a48b8d173e05d41a9864083570c3400f86cf0d9a0c4c7858ba8831b274c0c34081804215fc5d3402180420a5c5d64021803e3c3404081ab0042063423a8610835714c41e2800f07810636040818d001e14b42298235003e1b443668fab1f4a29ac0d583a916b62f045d782231512163454541ab8d9e1b3455f8abd1f122a120c6c317061a06e4040818d21062e8c3688a47159a08d42ba83291756178c78283c90b3a158c5d3418d804208d436886cd062e0c4c1868305075e0634594835b06ba3cbc30b8335165a17bc0d585930b2228320d5c33913fd020611a8317061a070c04080050a8206d41e9806d2106425c45740818386008418f82350a4e0c5c189830d060a00241cc802d006606e41d383af15da06341ae8081099e2ca425881aa81030084296831308ea3e0404080ef01b10e9e00f8021063e00241cc80330a8e0c5c186802d037242040e183a71f023b7404086810b8a2dba1d3c021063e00241cc8033062e0c3401681b9038608d429384cf03562e8c2588b6e8733008400f9087073200843e683a687330084298852707fe3e0418286cd0d960c3426782930d0d070e010853107820d6c1e286d10d9a0c5c18983cb03860e6454b802d02be3b442a081a107a601945838661914222742c788868387)))) (q (q (q (ReplayFast.packedGroup 6 0x114a4cdc0311336070c1ee839e937f080c104806887cf0f9c4cd49b780ca3ccc03642bb857606d24d9c5791fb1162e0b3858b065526c6159822c935f030467f47a98aea337a30fc14f0c3d16660b385990e3f1ea438f49ad878201b24d4c2db0371266e1dd81c28533266414c499385b6266a12dc9a904b6264c07e89dc84b7040c12d49a9935229fc07b89da93570adc09547e58e4a06fc3f2816488c7118c24c8438934f15e467245c58746283c2e249a5848e185c0bc499b85ba05ea4ccc52b08ad265e65e8cbf079e32ea300c5730c01265603382c100d1261e2b88538930733cc1108d0492ff09440bc475b8eb632dc10f8cf48fdf15d43aa87ee92fb0fa41d18a33073d25ee12886af1e8205e431a846b0ac209ec32e438787520e1a4bcc5030b6d25c601883df07760e7a4b4c761069d1d6e1108227195d150626285410bde0e8a2c4c5751ffd161e11080398c0200e4197875f0eb61c943d6858902cd00e62c58587007118063d387ab0fd21eb439286010b26059a4b3c57520050ec62ba83b092cb400421c496187d229b2486c6c107451e760fe81d4829b054c0a6461f8d86187a3c8c153147d0bc60a982f08103054c04047518ae22d0219ac49d066917c62b885f08e9713947aa46878aea3efa14cc02f053116be16585ae8673055419c43a7853e0e9a2ffc3570d0d17f62ec85fc853717642ff406b80d60a6a027c6c7009d16560f48594879709841e543898aea0e221dbc407076d0ff624783fc834b139c4db41a3834a0c3c0d1473b8afa274a395c48f13051c060188a048a8316042a046f3858228d2349c035139d1a461768a0887a7127c1e9431784fa0c5a298c4950a611a3e170879c8ce71284821466787ae071c54e466395ba1caa31ec25102f5181e0fb81d48b5f0a7c12b86f68b2b16842e3417583f20b8c0ba81d48a670c3c297c309045512ae28186bc87fb09a43224339854207b477e42f1891e09a43a5428582ea075a12dc0f5135506f67e4828c834f1c5c09d415d8e861fd20adc57707f9056623b843c82af0fc44fd414d891e3f72089c44f087501ae0ab8159022601ac5b641358f1e0e4c09d411d86423f4207fc5490c9215b207dc5730d250206134848f1ef101ae040810500d50206035815702b2020407d899481e71f843234081820201ae0ab815901e6278407f8aab00d60b6416a899b05e229a2035c15901e626bc0ab89e1121a242c299831501fe2aac2e98f63023a01ac15884e70b36056c4c381bd155a123c134833902ba25c4040814d026a266c27e86ab1002200c3cd8efd0816079c55085af14d104d629983150ba605744b8815713c2053417885ab14d22a840f384fb08161d42099c4fd0c7904c63ec8646823b0c2c34e85270d3d03fe0ad80f3130e06f4556848f04d20ce40ac89af02ba25c40ab89e1029a0c2c18a81f5081e04d4035869d0d3e03fc08e82ad036a28e207fc90b121a056c4c3815d12e2055c4f0815905b204c416a82d313361b745348a9301fe004c00a81a714050476099840f03ea1d4417d811d0dfe0392099c1f5026504d60fa848f04d20ac412d8133826a04cc17d89e90dfe0a1212dc2b109ce103c0fa848f04d21d4429081310dea275c08d804e837b0ce4079890b121a056c4c3815902ba25c40ab89e1010214bc34881bd04ca096c1308a03152629fc33184ab1556266c20784fd07a6056c4c38159135e055c4f0814d0bda182c3038aa700d6138424686f2867303cc485890d02ae27840408159061614cc18a86c90d861b1457f8aab133601ac33983391ec506f607987010d2216540ad898702b226bc0ae897102ae2784040852f06220534185831505f61d244f486ff0fda1a3c50180150f222a9c333869f0cba01ac2b28aab081e163c04d8a39007606f2347c0f30e021a442ca80810d1d1c06485890d02ae27840ac82d905a6266c2558a928d23056407989af02ae278418582a9056229fc256806a8d1f056c4c38159135e055c4f0852f029a0bec3a486ff0fda0f4c3338aa7091a032407246678bda181403584e70d2916560ae897103e207d45018663155514a651b8658895b181c34f44ab8a5e14a418883030c5a196c51b900885e314cc18a80f98b5a174a079c0f901e5091601d809a81ff19cc19f40f382ae056407f899681b71d1c39d8244810314a40ab830302b6197c07986bb010218b431580da850f1e4c141c78308bd0206079830b0cbe1a740ab81590506020408180fd0cce2662040c65f0a520c0c35d861d0d7a05740ac8965050e020434880f712c2103c20589b10b5626b2040c2f1091e09a4185865f0d3a020436284ad095605740a681590a660c542ca879b0aa21f847b186430d1e1d4438080f712c207d44d8470182ba055c4b381f513c50a1e185865f0d3a0204178852906061af435d861d0e020a1a4b2c15702b2279407b89b28103055c0ac80808e0305740ac869101ee0b544b089a7081e16b44d8469182ba055c4b3840f0816278c2d589de85e3055c0ac815b12f203dc4be428785e20bd425684ab029a123c3cd87e10d210a0e32f8529060603cc35d861d06161a740ae8157029a14cc18a815b050e3d8c4b2828313c225c45578987155a2aac36282b104d2123c0fa89a50dea1c0477e8131050b275c08d80e4850705740ab814d05060a144bf80f513e6) (ReplayFast.packedGroup 6 0x8aa5c3cc8d075232425c2cb7d18ed2e060a0810e96ff244c48885f3120d2df60d88c7896f700f401f88ae889313ac213848508921e4a5bcc4ed080e2c3255dc65f052928ee431859310ad14be234849902be127c1b284a10346221c5bb8349094220b424f88bb04d20d941aa84991166120c295815f04d6036417282530c3a14bc4068015139a1bfc3f08a3b0e5622f42f68aba8a5f01f429780b296ef057c0d18887105a22ec459853f114e18642fb80cb16b634dc0c48d9896e730c462d8241189d2dbe13385530c892db60fa809896d714041aa4b5f96be0d52003c007000a3cfa59fc0d901be127459f4b69828203625b2c111056e0a525b0cf810dbe11d41b18b5f8a02285c0e141958bb21fa20c8c191032a06e25aec2c502552d6e5ad8c191842088c6014b5b96b631441138c0896b7088410f8c0e940b15f45024303889e0c0a5acc5730aea39525abc0c11c512d560608db88d2716043494303860610e20b7cf2702dd2d3e209841f0e752b065a786de86070c0c56049c78606271a55cc30315712b761818adc95af0c0c56b45c586061712578c30315e12b561818ad493530c0c4d44afd86062bf2017c303005d1506181854095530c0c554497d860625f24d0c30313411b0618186c08bdf0c0c2f7466f860619ba2ffc3030bfd007e181801e860b0c0c182429786060a5a148c303052108d6181823484670c0c1194b5386063dea0e1c303038506e618181b8969f11d4231c30306aa140450b846303852d36304849b062e197412480dc969309440bc86370ac209ec304849b0cb9055e01a8156968b00cc0a3903c968705045528b4181b22cfe13780ee8dcf1b9c0224b3b8ae614e259bc00d023925ce01a89728f9709fc36943158aea1f2a188cf0f20d50c2e0bf816486072e5c188830306160c5405c8b549663057c7d8478d8aa61e32597c44f0a3d2cb61288480965304441494b27806a022a0bdc17903f205ea592c191039605da590c497093a10e258fc20501692c766698cd7079e334258dc2ff16330bf41154b1785ca0372589c4f90d8607d42ce8f50962318dc35d47f78cee1a42332c4f50cca1aa43fb8694961f0c847ce4b0d870a135c3a78b0b8f1212da41bc835106e00224e3c2e3138d2c1e20e83c690e721c44398008960b0adc14947bd80ae1ef2581cb8116c2087c5d94b01883a01641e24adf88462b7a57fc2bd04552bf616081b903fe08040154afb972a02e45a94af988ee40aa57bc2bd025d18fe0c08b090b2218fa57ac2d5027926a613589a895e3140c0e14aef82fe3cb2576c38f09a52bae5758e131c2a111469d4aeb95d6406c6a04aeb888e110c70c4ae1853e2b82573c4230ba92b8612f874695bf08240584add85c607f40dc4adb81de035a56cc5631e7e3d04138854b0cb92b5e24885c495ab124427f81c295a7184c15f822a959f248c5068acd8b1e247a55acab51bed2b2e24a864b15910e2e1d5838a9593194c25180dd01b22b1e172825293bb185431b82bd13b92b160d5829505be0442561c5090d152b061a286c108752af60af8ab71bed2aee15f822c957312440e14ab7817234e255ac0c11bf92ace46888a50b1e235252bc44114ad2ac60d88166955f071c7174791806e368a1f3c2d30f2100be01783e694c729bc53145418b0215024f1c5eb13c529360af90728b2b10242ca49e1806e29324cdc03713c125c62bf897087cf266c26083e6955b09d41164aab89820e8a554c03112f92a9e10385d695470ad41494aa187d20d5254ec32102be160419f4693806a0fac3494a9782be047254ac3eb06a92a4e3b1834c949b160452649e18b022782547c73d051908a611480e8849b09340e7817a951b081c2e94a8b8afe151a544cfc5027d2a1e351866a950b142435c4a818af238ba53fc26d04a529f617686be94f7114c30d45978b2e058a387c70f0c8529e62b88eb494ef1d1423046938d260d5231dc63b151d29d679e813f12eb0e4c401490d8c921862349c69307d624344ba4a738c9218ca538c4530c3129be2f285e91d9529ae71985e11c6916f617086be87eb0fd40e885bd0dc129a630d861304ee14b24bec57f12f9299e6a585e51ab5299674885d91d1d298e74e85e11d3d297e1118de894bb15d477b45b585d616d43684a5b876a1c7a331c5710cc50e26772838894b315e43d54a57888e354a51ac575146929560c489de94a71b9c0b34a51860206d2527c5790a71293626583a09497133c3444a4983620ed408d8047065d291e2ba8d508e6b0f5439a4a458ae2355a1f3c3a307ce0e82521c2e303a90f663ca83d894830ebc77486e9071528fe138865c947338c42a48e2c946f0f445c787c68cc7170c3314a358ae2393a3bec69f0d0911263be84488dcf1b9c39140479fbe011a519c1b11f2128265018d4a8e4f1c9c78789de940b1abc3454a0383623df24f4c44313d127d610f8c7493e70ed419549f18442087c6ac49ef8362320a4f4c4411ab1279622382270071180622382270bb618024f1c5df0bd23b0a4f0c4cb0745277e10f816493bb09ac11549db8ae636da0c3c3a5030e0d324ecc17b04da05da4e9c5711c5d06a60bb817b04da06a24e7cddf0306371a38fc5390eba0caa2cbc71f0b2d2726392906a8cc7169c331906c938f07ec0dc49c59e1e3bc43cb8163065616442ac49c38922)) (q (ReplayFast.packedGroup 6 0x7cc0f588b88b5f2324496859f1261146e2a18005074624ac47987a481b7036c28d440388f20d5213dc29f0556244a13bc8010e2e26ea0c2c5ad03ad036e13b827d01b61a3c4188bb90842204206dc27d04ee09ec41b85af04e22364295840501b606140af8543061e0bfc210841f1022239c0f8898303ae100c2db85510caa18ac06e49839022237c0af8005118202240b5807717f5100e0af830f05fe3b3c0eb80710b36100a41bc003084200aa347c0db04e209f43478abd02fe083c6e74833905e005440747f59c3606246e4468f9066005421088128ca7150c2e485ba8ca3150c2e485b68b5f06145ad40db84f609f4415815304ee2234138888f030a0954183830f05fe146c20988950b5e18742108419083e202c449889d03ea1b24326862b113212243288891041a0b2c14f80da8ca30a4c14a867f01e2197c5bc889a8c9b2274405889502be00142a188a30b6e16740eb8889011201dc4c18ccc8b5f09ec13e851b08262254292824504ee2234138888f030a057c18782ff0caa16bc0eb86bf1112228c2d18889112a057c0028543084210641af880b01120e7c03b87a519ae090468345af8aa220ac0a9888f0a860c1c17f859b0b9216ec44e8ecf01ae1b24210814110160a4c0fa899111222a642d7451b84fa09c406e824504fa09c45ef424584fa09c424a80dc836722742c88886830b0614329827104fa104c0e1850f01ad061632686530a7e09ec13b82ff036613a40e18185112a13e427984ed1146226444d86bb0cea186c21a848106ae114a0c2c653036613a40e1851b0a32145432685ed04ee09c412a82ff030a236446f84f909da23b447286bb0d1e19d432f88db11d60b2c15286950fea3bf421081f1102106163288be704e209ec32681b30ca613a40e182ff04aa09f413b85ed030a20dc2108244908310d430d483782be00541c0861f09f213b42108813104e207c106868f1029187e21088188703273c0bf81891c11061628d85190a2a13a4001815f000a20cc418882b107613e4276884910821aec34786750cbe20dc423820d05960a7c5fa8695139e1fd40c28efc836709f40d98bed070220e4138865308322f8a2ebcd25030634ca1c0c27d04f620ac13b883100060014183830f074a0e04302883d17d606d4416806902c204bc5da8c6c87030c1c18788470b2606d441641b397da2f9c328865304f609dc12a8307061e175c44688951016102c5b981b3110e0a9c0f683811126010430f86050b26228230fc88d112e04bc24680cb09ba213458a87ba870310640e1838106fe0cc41aa88970d82142c284848d1136219c45184d50c3d2dce13d85d717da09c45f386510ca609f45b98be911252dce0018005060e0c3c1d290928baf2dcc5f68be70ca2194c001800504ee09c413e8307061e0bfc00a88130bae424c5f4c41906fe2f7c1aa45d79022057c0d9880d02c2273c106881505260a544cd85d7102e10641e245d7901a175c2c8882096e72fb412248f391ee2394106890a848b2f9c32686510ca609ec13b827104aa0c1c1878be90c0a0914447888d112e30440658c08848b2fd41228c11182a23cc0658c0d0302300a122cbf502be204446f8b7311c2102c0f88c05091a03244e688530dfa04bc36d824497d3000c29f815f000a150c30d8c21089e2fa420c841f073e06d40348c2b17ea30bc5b988dd190e30b2617cc1111de23f647e858d11f130ae45088930b1a2272610cc21111e223460880c51811304660a82411822308a60ac15f182a087c6024c2188a6057c5fa8c3106fe30842928c37185630546028c2f0902087c22e88e298630d541ab8c2988f6070a610cb731842304410f888f03023032610cc03183702ec60d4b7391b222345b982410302308a608c21f048230425b9c15f16e530660c08c0497eb2fd460c4c0f8a121a0a08fc2a9023d2fd60af8c290302313a5f9c88902c222925efcbdf03852fc6285848097df032c063885a97db2f9c328865302be00142a1830f05fe10840e180b306fe0d54285850901161da40eb4beb807606cc097882d008620a25f4c1c306ee2efc2294be784fa09ec3298271000600ac2108be383862f8606e8bdf8a16035a5e6c15f04da2f3253fc15f14fd25d609d89750d512f6e36481f30e8d2f6627b84fd128d2f5e2fb82630c852d9606f80d905b640fa0d5c00503560b745b24bd58f3a16da393c72702e12f4e299815f1636075a5e8c15f0a8603645e180df0b7e2f3e1378bcd85ce094a5e5c1f903a92f1624c8ff29787057c06c904101bd2f0621c84ff08752efe23683550a0210f25dcc15f002600544468bb78ad6068a5dac0cd019620a21ddc003000a150c1dd839f082e019a5d2cba5114d2ece4ac893b0bee23aa569c53f004209d456940f78006001448580f710e52ec60ff8f5e962f2c5c0a54a3d85720a524d1c9a31bb9111e51e8de31bda111c6984baf8b26229a5d6c0c11cb52eae0608d528da316ac3684ba9844e31c2506c1b1075e28325d3c0bb1d1d2e9645980cd109d2e8e05f8d109743295c71d84451a9927a64f48e3e973f03046b54b9d8026068a5cbcb97043e089c74b4b979b3208846b34b938586080c0da4b918006001415a81b700ce08040da4ac5800a2b125c7c407070a0f6a5c6c15f03ee075a5c5c0c11ba92df65be8da28e171c2c0d24b898566) (ReplayFast.packedGroup 6 0x70c12d80e70242048c01d803f143e03a400980ef12ae0332074c29d057e0b0c15c8a1d058a267404e896b009e070c12d80e70242048c01f8a1f01d213a418480f3145e14445a989d114420b3c09e840b0e2a1b6c5b68c11145203e450840f3853a0afc16182b9143a0b144ce8151013a25ac02781c304b6039c0908123007e287c07484e90d8603cc28285010d8227445108a251376069c20587151f8a28ac3a686db090a12245b68a23130228a43028565062d03ce14e82bf05860ae450e82c5133a02744b5804f0386096c0738121024600fc50f80e9007613a4513866901e612dc1c186d881e70b0c15c82bf143a0b44184878f0f0a1bd44008b6d0d5628a42cd85d281d300ec0e184e901e6274428285110a16289c5178a2505a219a4074878f0e8602e414540f3838613a41678075144208cc5a98501144a28bc5138669026a03a625a84b7084e0e0c1e18a2281cf28744ce81c304b613a43818f4d1f8a1e1c07380e906f22742074c4e90a0a14442878a27145e2884168898481cf1c0c3c38fc51e9a1c3450e899d04b613a40a88c5b144a313c4e885050a22143c5138a2f14421b0c16886690d52102c25a845b0a41013e15f82c3013a25ac162899d0572287414e830905fa120c24f84a1185a28ac4c0826901ce01c40278ae901d200ec01f86fd143e1b6c5b68a291ec60db41e340e781220c6c090409181e230ba027c2bf058612844c0849f145609a42498a25058a267461685230572287414e80f3007e024450f80e70242063c0788a27009e13cc27a8a21145e19d457640f38942260424f8a2b04d230b424189b4813b0b1416182bf133a0ae450e829d06120bf46108981013a120c24f8493185a28ac512826901e6004c05a803b024a039e38386fb01cd03ce13486c714c22ba407880f5007630bc4e880b500f6009c50889fd059a0794178409d857e0b0c6108981058a267415c829d0612070c04e86f1016a01c4009802713fa09941e680f301990f3650e899d04b6298409084890e0628947e28c5a84b703d407e89d10a0a289a079c2c3057e0c2404e80b5004e27f40e18c2113020c1c079825b08ae0cc41b88a1f0cba28ac363848f084a13a416282c3057e26740a882b9143a0c2434c8f630cbe12ec5148a27081a03f479a425b857e0ae416282c3133a2874183829d06120bf434b8605079a28aa079c265038613a416182bf0612114c591833106e217b43028a1f1ec628ac51486c70aa6123c2068beb01e502760e182bf058622a44538c21130200ec12d8013004e02744fe826516c60b0c15f829d058a267415c8a1d05fa30bc09187030e0e3f1437d83f313a2142c512848913990fce27482c305720afc50e8379859e04ea12dc2bf05860b1415c8307053a0c24059802d00e2070c453899d115200245b8805506f20fcc50f850b09fe11b462d825b08a61c4479d8c1487e70fcc1bc4c5b89d2287428584ff13a2096c627c2cf02790fce1f98354982b048c090803f019a30544b54c2d893212840664c0585860afc28681a714420b144ce84e109b6288c51385010d5b12640e1450d85860ae415f8a1d058a267407a8419189e287a0d3c2c305720afc50e82cf058a267407a829d0612143451281a70d5a1c0c7a68fc50f0e04f4038807512d602cc0098c0514461ebc0128980980b0b0c15c82bf143a0b3c162899d01ea2b5455c8a270a1228bc4c2c6690d560f5425b46ad857e0b0c15c8a1d059e0b144ce80f50d8e0a7409086ad1446122c6168c0512d51ab615f82c30a1a289415c8a1d059e0b144ce80f5060e0a742488ab908e2316a286c2c305720afc50e82cf058a267407a86c702a20a74184848702761c447e28f3b034e048c3a6803b08161024203896b1452287c4c280b4834f0afc16182c5133a1384511849905860afc162899d09b6289c0e182c305720afc50e82cf058a267407a84ff0a06289451786210a1a1ab40d388008a1b0b0c15f830918ed0f360e184e9079a274407a82cf02761c4c38b8783100214345108c87084a11c4512843d090e117c5788621145d1436274850d0a02141c5178a27144a19a4657c6210d51321e0e184e902761c5c4008c5b09b6289c56a8af1144a28bc31086ad18ef166c2ce85d31451316e09d87111e763f1436381510246114c62d874d091e260419880ef143e009401f896a98b7101c1988a1e879b1b1c27481510292051428285110a1e142c6178a27145e288451284db05a219a424386211982370c3548a6d100236fc1e6879a98a3181432c4c4f85860ae415f8a1d059e04ec3888f3b058a267414e84e5024600fc618c42112d530be07a80fd13a2289c282814a985b0b0c15f843f019a308618384a1182b00940774985a03a0dc41e340cd819a26040648a22819b03340638984982301cc0f3809897af122c5eb4c05829e102c03a8c049813109c2758286980b13ec0ee4bf581ea13dc3a54a0b94163dfa5f6c4a304fa19625f5c153091e1e6a5f4c62b1f6514a631584950a1214a25b6c40f16d92f9e6e881b1191d14a6294852c97bf1964237c46f08792ee60e38cea8b2f15e40d883af0b86165a5b9c417163d2c5605e80b71a51036e138827d17c2036a4e7c6271199091624f898281b7036c12289838826070a35bc6b703023b1c1108e948d6f388c1108e0a8d1f150c35b85b68cab))) (q (q (ReplayFast.packedGroup 6 0xcaa0c3c7a30e3e1d8c0c3434187b202e40608d3107b202e40608d7508da0f64017853f017203046c985df04422c3c3e8834118e627840d88d970ae62b8a236c3d908da02e40608d8487b302e41bc8a4706f211b401780b91ae636242ef8d2f04422b8c0d883d886f3131c1bc843c88db13f42368f0f0aea145401780b90182415c6c94515805e02e43d085e90bca177c6cf8af91b41143623b8b490a3d13f627e80b91a5513f62ba802f017203046988d370bbe2b0469685390ece40045608d2d0a7e14f421e8439094a0d0c7908f7f195111b62368221005e123605c8d5888db02e40b381b108da152c6a6446d805e02e42a783d98a7e1f44637402f88da00bc1ec854d017211d46b8802f07b211dc246857508da11642a680b91aee17947e044ef8bd21794753448d87b200bc246837908da153405c8d72891b11b42a6848b817202f4689446d805e0f6422c80b9017a11b424583a9081a11d468a448b891600bc1ec847508da02e405e8d1507b200bc2368459017202f4246834f0ec23bc4196843f061a348a245c46d017a36ca236c02f07b2116405c837908da122c1a787611de20cb421f8ffb1b1a12362f485731f81122e23683d9005e0de405c84751af511b601783d908b202e41d489670bca103423b84751b0510365de832a87e70ebc78343798a76131c01b8378805f0f6422c854d0a7e14f429d80b9018202f42068d311a3235d41f98c7316c6302c2318d7d08d211fc0178d95091636121f9c0bd018202e468c8d3108b206c41da848d1afa11fc6ca85e514b61d441f9846d1b2112365de89f2891717944c4446d806e25f2231c189138a25a2206c549017203046c743f38aea39321ecc3d907bb02e45d543d98a9a02e405e843d0872129421f83dd07b2344c69186cd14ba345a1eec0b9017a17a421c843d094a11342a6857307ba12f426381c3081a35cc1f98d711e423c0465883c9006605045a1845b814a021a206c439087e3e321f9c46308790f7621c843f0a9a3e3468943d9894a40ac2638d7914ba36321e6c355142e2d4a1e1c43d06f32b5c21d431b875e03ea158c4f5195d096e103826d0371069e357857d0b7101360a984e1019201320c7c4fd00f2168c53a414d84f2067a091c4e70562048a09ac2d309f604fa07cc2fd0612076a079c2410e4d001e003897c81d3124c0e140cd85b619ba04ac99113ee2db2048c2070ad2174202ec2630c8d013e302865c807f0b0c15f804f186203a402782bf0586229c162899d057228744548307053a0bf404a80cd0a321064209841f143e2884514803f00ba13e427984ed03ea1c245178a25144e1b6c33a852913ae0e5451580711436097404882cb0f6903364ce80f91446138406686c901e5033620281350f7502564ce80f3019a0c1c29580ef00260bf414e8a1d01f2025409ac03f0832287a04ac1f50d92288c2708525080a05444548095013614843768f3b024603c407a80fd0122274451380d1144a3da427983e1144103e651184e10a56229c4548517091612342428a2b1302289420c84130842107c2948a1f144225ac5148a2f05a2167407c8c1501ea063a07cc7030e123d3454c8f3d132218742a8865a81d3013c16182bf01d203ce20f8a28812b1c3437a8123012a01c404840e9809e106416182bf01d2289c02780f909da03ca07cc2c3057e287c15c8a1d058a26740748a2701fa136c364804f080a054414e80f9145614344e8814d12d600fc09a81231eb228920a6c421009d04d63648151007e048c79d874f01a2123c4c040f985860afc07c8a2f01d2013c45388a9060e0bf430285290a56049621e845481f30b0c15c82bf143a0b144ce80e9144e03f426d804f0a560c1c168866909de03e4515860518a2187435487fb0f1212d4212845481f313bc16182b9057e287433482d1058a267426d86c9009e10140a8850d13a203e4400879b17d6121c4c080d1144903e635486210c4604d451240e9809e14ac16282c3057e26740748a2b024a1a5c33a8a2f0832287c27280f9144a10d422a413581aa286a092c04f08320b0c15f80e91456013c29288a7058a267445482fd143e139434c860d024a10d42668135145e053428b848f0a1a26040c7c0d113a105361c18435058a0b0c15f899d143e1394364804f0a5614942028151029a12041a383dd144213e42ce83d8829b0b0c15c82bf143a0b44162899d143e1394364804f080a054430e814d072e288427c8f6e829b0b0c15f88a9114e1f0a09aca8b0d79049616182bf14561b240278525080a229c15c8a1d11520a7417e8a2501f228bc35e8b110a8e16c42d98a21142213cc16681e90a1a05344e880cf130103e624386c9009e101416282c3057e26740a882b9143a0b4431084f51eda1674079c413144103a63028699060e013c29586050cba0b0c15f88a7115219e42af8546809f0afc16188a7058a267415c8a1d11520c1c184804f0a2a147427084db1446289c0748a2f05a203cc515849b0c0a070c628865d0a0218742a88a2101f228a42ce8f3d0ffe2a642e381f30d3227f433c85610a8d03e604e85d31e7e1a62079c2c3057e0b144ce804f09b6289c2708a230a2a30144e885050d5903a616182bf058a267402784db144e138451180e789322bc204ec55d1ec5013e16282c3057e267415c8a1d060e0a7404e896b009e) (ReplayFast.packedGroup 6 0x291e551810b17211fee492892305b204cc3fd88010fda1c5c0d2813b10ae03c45824a4390d2164c441495d917e164c4ae44e589c613944314a2b90ea249444988dd115e053c5ec82d904be07ac50f40f781ee03f407a887c94531b243638950944f2b2c0e14a2585d60b743424a218a0a0b7c086814a8b7b14242de4a1d82d6168466b49ff8d12140c342480385b6094a2ebca251006175a2eac86510a2286c42c4203840617521fec4ff03850dde24f8376845f0ff4247822e8e7315c439c49f98b0213141cd49c18bc22a1a4dec9f3044608846364751875e1d4223cc5250afe11e24dcc6411f1e41aa142c1f905c60a124c5c0c119c1000600083038a9a0c0a4bdc97b1e7d258e0d88af2900705fc0c48d428ff337b41118ddc8ea706245cb47458e8a28b41508a828e8b0abc15582a514391cc62918bdc8dab03044ff468182aa05444b146578cae1a0426f84e113791a0632b89b909ce2afa32bc4dd09c613944e0427182aa1e6a049c093063a09c418f837684e309c434087f90cae1d4c0bb4657892a2b22138c6810946125432b827101b91a0632590248127024c256c2bf095911e61f68768862f1fec38886a7110a235c4c58826831f23b446f886d1436230204ecbf302c221a445f8a1b1161024e04e8093093e036c32d81c30c5618b428880de81c318b406e4093813a024c24f818f01c2150c0e18f6303fa1a020c7ca27092a18bc0e1850b031d081e06380c911c1063e07080d681270274513818f09460c5c0e1847d0125063e04e8a2702be036c0b98f630412063c3178093093e19720c7c0030056036c36a86390c96070c23c837e8317036c5f086d50c96070a0b9c2070341024e51386390c3a036c3258605038613a41278f63041207f4049881111c6238447688311182121406782d710da262c0c7871311be1e0c280845f084e2392049cf6303fa081c10481e1038613a45c98005012622fc45188d7104e2124153816104be05540678085110a0b544c580731f8a2cd43a340938d863d8c1038209061207840e184e9046e2e4c0498bf3114a233444488cb101e20bc153848504be055406780ef10d6004c16c82fb13f228ac3a28731027e11840c5807502e5024e3618f6304120c240f081c309d22e4c00282d71452033c077801315f60214049825f145628bc153816114423bf4398880303163cf40e38cc4945f21a44c5880c9457097c3618fc50e2e2b8440083cb0d522aec4564093840e082418481e1110e28ac40588670e2a01cc36d8093007600f4097884c94570824103880b1316219a514c1c30a861a0606c86810b9d289e06d815f0a5a196c5648656944b303460c8c0294470c240974a218d860b5c4fc4a1f8d863d3a13ec4a304fa196a50dc2d7031d28460bf8181188927a66e58c35031238723fac9d10fea30ca4e8c17f03023162301cba113d2396a04ec09d06121a7c4e886031e7e173a04ec9d1013a3cfc2ea49ff9aca35ac2208d5e93fb34c46c982211ac927de0b08b5b18fe060c63d49f582c2111a4f9cc8113ea32824e8cf6306121a724e4c67b0d391c2e16c86a882471c2c09147cf873e12fc122429b844e0a6c0c089c90f9d26ee3b689b58ec63f5a4d4c3b9038526761cd8ad506a9261601a854093032cfc21c47998bb21e6414d496d80620c84004896b0a86105c1cf496b80ce14d403449698a660aa24abc0b9180d22a629d86188fd3104c21080868fcf11f40e147d5930e0f5c56847c387c20e7a3ddd031069d16ce50585b316cd11be25e846e8f6b03743d6c3530c6d1e7e50b878f8692070a3c2c57d0e7616fc0fe8a428e9f176c59d474389fe134a04fc02d013d1c9e06b846b01dd1c8e1918f3e8e4302fc67f470d8a563d4a1c6c57907191c260fb81b48e0f14148224705853e08341d3873f05151c0e575817f088d0f2e0f582a705f50aa615989a88243031c15483cb0e0a048237ac5010822070a376c0310a8119e617e830903a919be21c8465038519a626383bd077200dc22581c30c1a142c503460d822e17f608885b3856e04ba2d8c26b04a60bf4116458b8bca177c76045879e261f9a2afc2170426157a2c2c18106f31e8c3d08ed51e1e0de40b8455781b6092431b453d817a03040bcc0b91a3100e623b86cc805f02f401c80b902f200bc68f80c11a3234341108ac11a2a177c2c3843f087211642c5448b92da092c17480d686f3083c0b2404b8482012a19bc3b50fd105e601c80b9017a05e419b854b1a350cde01c848a82f300e405c80bd1a1a02f401780390172347c2a8802f0a9e02f406080390a7e14f405c85df044234640bc816506f23c3c4ff87a10ae6348423b851f0896347456c8d2282f305f40c08d0f0a1a05e45608d151a42155c19b84388aaf08dc22c8b511fce1f521bcc1650e3a1c84787879f0f5a1e842ab85850bf90d0621e8439094a10fc52e403981720d0401c83791aa1147628e85388b170d3c28e87610e4614e4778858a8ac30f445e345298bd2177c766434180720d0401780b912ce14a42f285df1b3d14a62ba84770a52147a2afcf2b02c915761108d808a530ea421f843d094a3bd228ec7670a331d741a7851788b240bc196451586120c3c11644fd87a21a1a236c3a917050f661e7905f149d00e606080b9005e0d046c985df1a62088452b8038831b1d9c3ae834d031a)) (q (ReplayFast.packedGroup 6 0x1a2c15c829315ba03c419a8947129e255424284d50d92302209cc43f087218cc04980d909462f640a78099062e187432f867b0a021bd40e18415019a133c07883350b5e251c48a895509ba121416786c91f8503360af83df07c20762049c0990c660c5c2a1809305720332049cbd9062e18cc06d86390c3a001432f8093027219ec16d8293037203c408881e1066a235c45182d504b6081409d8955104e1c54039840f0db6025c01d8b32827318cc04c8543019b139434540938c660c5c04c80cd095a036c31c861d000a150c32f818f027e01c40428417071e29cc3258093038604e41e5c5010d150e3e34f8316834f128c06c413997b2053c16d8293037203c41008335027223b446b8955117e1c5c12f82d50d920f2a066c0cd034d063e5ec8099062e18cc31c861d0a86197c1a3849f048a2efc280868b05b60a4c0788335128e235c16a813b0e261e0c230848502eb24f43028454827f18cc18b8099019a00142a181df027e1f3c1d0413f97b2053c04c8633062e12b431c861d000a150c32f838f0d160b6c14980f102220cd447688d712aa097c16a86c902761c5c1e586f3117d033620a80930c921a7a04cc633062e12b406d86390c3a00142a1865f06aa04fc345851307460ae416d829301e2036425181c3098616fc0458099031e053c5ec83351262235c3d282d500f204ec7e28717019a228c12f8175172622fc04e8b35079505d612f893111ae01e416a85430b7e0f4c4ae821d199903362a185bf05b606e40f080cd04b622fc1e982a7168e05d46664099800a022c2a185bf05b606e41d1835510fa21ec442887710da13ac43580990f4a0b5c2d18867019a096c102886910fe2024153815500ee2c4c10d8ccc8987057c00289c715ba021c39d81d8813321dc442840503c2057c00285430b7e022c43582d70b461aa43ff86db0842202403b8099199a05fc66b413f8c72093c09f41f181b6057c0d085510ace165443f417584361d1a09fc3170cf618cc25680db0c7218740af865f03e2130c0a78bd902ea25d436182d90e1620047a68717027e01c43c281d90baa063c16281b903c228ac50d890515c22252515c8c515c222224bac61d000a245449888ed10ca228c167829f058a097c4ae8b9315ba235c045809d00f233124aec931029e057c39d895517b63f1409f807100f2076446b417589860c5c31980db0c72001432f81751262219416281b904b607e439d83d311ae022c03c8ce482eb2f6431c861d066a0b6438580f110021c5c09f807102ea2d742ea44c38c660c5c25680db0c72187400180050cbe21cc43d8885109621dc43682d109ea0b1435481b91e9a130c433825b03f2081439d808b07a621ac404867380ee3392261c1e10d860b4457d8ae08547057c5db41f18c7218cc06c83170cf6187400180050cbe0a8c26184f50ce607c430e815f0cbe0b6438580f51002241438b8a1b027e2314038878503b119ce32f861d098613d406c86330c72000c002833503e321cc16886a90ffe1b6c43b815f000a0d4c3398013004a219c4048087081607c43c281d9013201dc43542a3862e18cc06d80d90946251c44282a3090a24f4194c605009e0ca41a942a38cf6245407a82cf0cbe0a8c4a384f702761c4439f828b0e261e0c30e86a58182117a261c87b121203d419a43178c6618e42a186850d060b6c06c84a3062e1bd41aa84c30217042c58244c38dea036c29f8419046a130c25f829315460c2415986a50cba0ddc198861a8d4b1064001815f000a159439d81d7078a0f040458371136d0c5e31c85430d0a0b6c341861d0cbe291c18b8309052603c42d78a43066a25722d7c875124a0cd65ec82d912e90c5e18b859b0a8618cc06d86850d0618e416d815f03ae0cd453083d309cb140412244bb8b22164c4a943358c72150c34282db062e166c0af81d70c661a0c06c84a3052e0cd42e8845188260f4e2d790510b4616844aa43358a3e036406d864906690c5e2a1863301b61a14341863905b6291c06c84a30006001432f83d3062e132428f8293056e01b422883350cb911462a186850c720b6c34184c905260c2425d863301b2128c14b851f0c3a057c002844f169e075c2108085048a1394228886b101e01d4464445188a201cc03b887689cb31a41da8cf688a320244138a1b0c3d0c5e31985430d0a18e416d868301b2128c0af8005062e114453984e505260c2452b8f63082a108c043878489cb130c5a781c288a3036c2a186850d06128c32e8a2b0612159452b43178a7e18cc06c84a3000611441a284550cbe18cc2a186850c720b6c3418a4707a60364251861d02be00142f68a730c220d4c352836b004a13940e184e90a02130c043829303b20a7418b87ed0d2a173645e859112a5114631985430d0a18e406c84a30a7e11444b48a7a88a3197c31985430d0a18e416d80db0d06291c1e980d90946057c002865d0b9a28ac184829d05660a3c0eb856b0f9e133c2748a43029e0d4c25184510c3a00142a1865f13ea1f3c01282d9099e14040c7864d04be195450f4a2b8946036c32e82930986070c3fdc37306a50f4e06d8875115e248c5ec82af0ff617b41e989b11455173653083090b9a0a4c26181c294c300142a182910ba63fa42928a5b873e133a4fac8a3127a22fc4fa88ec94af057c0d3873b03aa1404527c3e50385) (ReplayFast.packedGroup 6 0x1409d8aff1e92043c0368b7d109d04ee1c7813b029e0be4440887910da0e642f987d88797121c242893885df13dc279887682771b141c785210f261e6c1c987db0fe604ec440839910d904ee09d82ef059e2dfc34a438f89be138c48c42c98a56149429f80050592133c08789dd08a90b2629580050a86114c20983b9073d02ae049867f0cea037c0af82e701b209bc129862d04e206f4080865f084a40ac28f82c9071e02ac4258863029e13dc43086c70a561494202845f0efe1d34271823510ad02ae001853f000a277459f8129133202ac1df896a871f000c002848710c2108420c896b02510b2620282c9071e13dc07a82cf02761c4438987ed0f06117c2438959034a2cfc2f6836b13310e3e0a884051102220c363848709ce0a1c279887708220cd620a88750b1a21fa164c15110e2244448984f70d8e121c273828684e3024c0af861d01be2f3c06c426383f607520dec1bd01bd096e2f981308437057c00281d703b207ec043421186ca0f320f8c43d178a0a5a0decfa901260b9c0af825301b21ac409bc4a103850406049815f01be0364173826f04a61ac408081f10385040604980df02be0b9c06c826f04a618b4080818f02ea04dc7af418f957a057c0d18899030b284460b81831bad05d620f831282bb057c0ae81830312330a0aec15f199605fc66a41378612096c0ff8941116a10642c8891a8203024c0af80df05ce036413782530d5e0404466813702ba04fe09f8abc82bb00140ba41378126037c173815f01b209bc12986af02022334316894310f614fc32f818f121204dc07880f510ba2d744a28aff13ba061209bcabd05aa04dc471822b057a008414e82bf10ba17b4146894502ba069209bc2d50d8e053c131829f051a1d0439e87170e8e070409b418f928614fc33b8969128a18540c2c8e30bea27c46ed4175814a021209fcaaf19b104060af80050fd2076204cc15f03ca07cc46681851281024e04c81750202024c55e824111ea03641378125121204fc10888e2827f057c1378b1904a502660ba810101322f64049815f0a86197c06f8bc301b209bc09282530d0a1a2c16482fd0602063c1388335095a06d41c783cb027e2314460829f037a03c407a812b10a104fe09f88db114e0a8405e81bc827f2af409f8211115904fe10d86c3029e0a9c0f1813f0e8e071c54443cb9ba211746ea438f97b2245445f88ed054e06f407880f50256219219ac0d9031e2f641c7833504560b4414f81bd01e204aa19ac38f000a043c19a80f510ca1884430438f922a188448843359b6211746da427182be024c06f80d904de094c18082fd0592150c0928685178605d404c814f0cbe40ac21c8b2118a20cd43638621122a235c138860f05a206d4095829f04c622fc43281e301ea0d4e5478746866b024c21c80df02be03641378543024a1a145908c5104a60bf40ba81010bca0264488869f087210fc366902b1fde04ac43080f51b660ec46d742718126036406f815f04e10ca6194821f0ab90ca652f8d2c862f27f43fc821f13f90b46476862111d1040604980df02be040406c827184de094c17e8543024a1df2080c09302ea040413880d901be09bc09285430d16129422e8e2b0d9a10e47f78e29087e297471242b18c42189447f428392b6189c47d42718126150c13841018126150c080827181be036413781250d16063c71341018126150c08086cd01be036413781250d16132c10ece2b017e36b2080c10103e3128406c410181262f0c04c81f1119a0d1c4a382d917b2197c66c807900e624a440e81df082e166c0e181330a02200449f8717020204ea0f8c093000a150c5e180df01b2022c042826f082e04941e581c2834f108c2db4175812638cc0ba8439012602e40608d94831f12845af417581be150c0ba86850132024c0af865f01b209bc24e825318a20b2405e8bd9066a04ec4a3895b0e26121c3c186a482eb024c04e413f8436087450f4099813221e4442887b09ea024c2a1865f1786037c06c886b04de127416b81250d0a31444408621090e0ac43fe878308be04e60608e328133024c2a181390132027434541398126150c04e8684824b057c401409d82be2d9204cc87b110a000c002865f0cf621cc16880991102188415887fd0fb62f5c43680d9087e2b4a04cc43f087221ec04984ad10da026406c827d06a602747158dd5043e354a04ec45d06ce0dc471b84431a9d026606f865f110a21ec27a8005000619ec43982d10d521ffc54c8801095a21b406d84850d86024c0af82531786036417e830110d6128c09f81b517a221dc0f885a310ce02746ec40938006001432f861d0c7218cc18b8099012621ec44284f50d86049443c8485027219ec43982d10d5220040d3813f8a021bd40e18875080a105c26e8271101104e6242888509ea150c32f868b10fa0ae416d829309aa109c07884b505061e2a092c099062e18cc302849b09ca0492049c099062e18cc06d86390c3a151432f809301b2128c09f813902ea14040e180cd031e24f47b480f10669063e06c84a301b60ca20bac61d0c7218cc06d83170132024c17180d9094604fc09c85430cbe1a2c21e82b9052603c419a8174827f0b8c2a1865f080a070c280868b05720a4c4e38add01e20cd44aa840f104d04e631c863301b6024c171814f062e18742a1865f0272))))) (q (q (q (ReplayFast.packedGroup 6 0x55414488ad053e0b2c77e42898512164420c89028673223c182c27901b90bde51488fb12a2244445d828911d108a616788f9121e22e4473820d0c4a05846f0405d860e0c3c0da826d04de20dc02e889d1172239c4218161002a305a02ec26d060e0c3c0da80db04aa166c11482cf11d2244445d829f02c20172167c4870aa60b3c323422981b6227c44d848709d6055406d8a290b3610142a1822880bb09b4137883702aa150c06d8a2904aa166c202805d113e226c24384eb0453104c2dd88951d9e106403883351125017602e88450912005460d822880bb121c2a9805d059f0cec4c8427582aa036c51484051286250448488b503ea0a8413a88e3051223d4136826f113220dc41f855302c2005460e4289854207d40aa82cb041a0e9c39f828884eb036c4a1825504d609cc47a88990596154c79c4259812a036c29f8615034b09ac13a80dc812b14940498a7d05da057c1298095034a1f3406e80a70ff60b3a091c807024620920d2c4190a4a024c53e809505da17241778003000a069412181b90582019c0db424383ee09620d2c525012629f404a824305da172417780031ee206940848a2306090336477891f1206033446e42f3917222dc45788b30d92135c22441a58a4a024c53e8095048617b4176828703490b1e2e4853f0ada07e412cc4130ca5090e2e4852b0a7e150c32c856d059e104c0fc85ba834b1724078809305de15442cd84050cbe096412181a51476213a0d2c123034a2dec3f88f651041090e078852b0cbe078417982f703720a4416782c70486196430586570d2a2a3c3f542ef8a86105c0fd807b0b750a1e00287f70cea045212cc9531246164445e42439226240c2c988ac847f23ac5d788dc83e723c4496890511be0336364809985961c1204ac41f02be024c1768253012a1f3481580f10a56196c2928a7d142e101432f8a29013207ec0f989511042121c0aa80cd0d9e181c49688b909e6106448f8b790e962524084885e819b150c06641f383f614ac32d854303e603340af8607083222ec2c8892083f7057c2a1841704c616ea0f9c1f30aa6057c2a18413083216ec0ea860703f2221c2c8889283e7057c129859b0a8607cc40989910f821f6c066848702be075433c860703f222ac447826716de191c2f6822d11b205846f5845d1bcd07ce3128e62813328a406e815f11ea250c04c88990052068a04cc25d1282166c20285430aa607cc2e380cd0f92024c176815f03aa181c0fd88b5103a0264484823d85960ce204cc6770b1e251204ac52b0cb6057c04982ed04a6149453e859b080a01c41f280a7034206e414e82ef131e01ec17c823d11ea250c44c8941103a097404c85530776055404a423d94520e3c14388fb125e254441184f3048608f204acf39012a08fc1c0424382aa07cc12c892f080a106449083990dee090c55e43998db61de404b83af07b508f60af8399047a383c05e8da8847b05540f982590302060c6f08b6d047a05b21ccc15f07310a1e20283cd050e23c41e5892c879b099c0af8813104218942a981f317ca387c7d08e98850f106414343cb8c4a0eee0af83ba850f057c0028543073e0a1c47783cb123d0a1e0aa84f3090e14942028335079a19d42678425050e189447e4287890e0a1c22f84e30efe254c3eb8b6e879b057c47b8949079718941ddc5530733387c6f9839382fe02521c7ca29080a227c44a889d1016121c27981550832224c2c688a1066a19d444d4335971e135c3ca42f98282024a177c3e5000a150c04484230b75029e1f28005039a029c04442cf8b9214fc0af856d06e6067a164c15f000a07e40cf845b03a909c60fc81d680eb01d44358077101101d603c8075101d077606d815f0ace05ca0dec18119990466437886b02d62af2080c5430d6a06e42e580cd882616ea055c005010a105c045409384e206f450b852b080a0404049853f02be150c32f80df01b20b9c13782530d5e18b4055843d02321a240668b890d8a18540ee887d129623940a784f7090e0e643f0879b09be115449a41dd8a56101426c81dd059e121c24282c8859f053c26c84eb0d8a1e4c60487db05920e6422a88e08593115449c41dd910221b424382ab073217d43ec411985ce197c33b84130832086c20f82ef000a045c2a18a0f080a108408c84871296220448888d3125e24844a88103070a16846e04119945200140458117023221f44958949103e233c3d285a100ea26ba08cc0050116046443a887710fe202443583850277168403b8cfc8233053c08c8905122e040c16784d71f8504660a78119118a231c0818b0c8233053c16a807903ba265c25484a719f5033629584050a7e150c344894d12b22e2436384870c2a1064441814f1246135c6048455127502ae04980df02be0b9c06c826f04a618b413881bd0a4a101408080050a86197c33a867f01560b241e582f90276046408784cf073e03341dd8415082e06dc51483351106244c4918bf511790cd608c8657066a13dc43a859310d10cd60a8852107262acc517859315990be62958525046904ee1e580df01b209bc202813b110624ec43189591246053c27b84dd15fe1b1c3c988eb0fb62f5a09dc3cb027613dc19a82ee8277037c06c826f0a4a10140028543027603c4267839f082a0be4001896d02510be642b858d10bd04ee29f86130006) (q (ReplayFast.packedGroup 6 0xda44fa82b10caa01445ad825f10661c0c16b8681103624dc589892680a3238c47384f500a10ac6326888c84e3057c158408d8a86023202ec0290a860174046c4130b6d017601480930c66017413880990006057c00285430842399c20983d305d2075c5c6808d061e0c4c20c839f00d20b3c1b5838f1be632945068eb0871f000c00280690b86208448f81a511710cee497855312590b3e29580ee8563020c0ec4283917e22e42cf88a482c73c440b1427182be0b9481f409984e20a0c4a1405d884200a4319809300ba026406e42718562251c31188f481330b9453f408d82be0ba4138405180a21a9a02ec0290c66285c20280050a86197c41b8413083216dc1cf808d00ba228c405889d1132225444984f503ea18842ce86a71d523acc3ff83d107310176014883708260234189863302be01744aa89411042210c31080150676308c0c08c3680bb00a441b8413011a150c2db83130c66154c167833b1092017404c883a8677005462242cf904e207430f862101331674764408d8a8616dc189895b12a2208c422889f125e00542ce80ac80bb20fc4248621108900a6049815f000a0bb402e86af013200a43e6808d079210841d3422f84d208ba056c15f183e2744619408d800a02340a8815f071d00a604981410051023604684170c3d00a604c809304b20b142a180050212283c083902b01e2107c02e80290c5a1abc30e82ed142e14ac20280030a7e057c0ec80cf03be155c0dc80ad04021bcc57e81ff06260dec1a28455000614fc1a285430cbe17b480f81b700760b3c41d881906762252167c31314520bbc1678823102e2074410881f1022201424784f30aa62c0c58642cf867620fc4228843105e099c2d082ce8677099400a81e70dde1f6c37d872b139a12244a142ef913e202c41588931136123c1e540ad8132024c12c82c505da01742ab81b9205600a4316852b000614fc17780ad1ee20efc34f822b14e10bbe04c8093013f2ccc12c409980ba00a4316841f0d5e024c00284210132027c20c8175050a104c04487cd05de0bde002833a813f02640db809f01321084014841f00ba024c20c82f6870302e42eb433b8cea19dc08a42f78c5a1abc176840502be0014209836b04920bdc0eb80890f9a0a4408a867505dd0bde067815f034614fc001834503c20c2410581d900e209d433a869f0c1e06cc4908817112620e400a86dc8367057c0d180430366175c17b80c7909e229c063882c85ef150c002839f05e632442c883851259027e210805d005218b420f86af0126285c295815f000a104c20c837b0492033c41b82850342022418481ff0f9a40ac04f869f04e9027e29f853314e1010e1828043109d02662108003000a1064033402980ba024c29580050c6e036c17b86750cee00a408a87cd01ba0cec04982ed000a0bdc33a8677005204543e6843d00ba18dc256841f0d5e197c04f8099171a054620980888133150c0028a0f059604ec2088859103224b448288f11256237c0a881ed0d9203f404c42cb917222ac42788ad101a229c45b86c903ea0b2c0a880fd0e0904ee002800300ca04545be830502750bce48e8591129104ee6488c8b192612c4479409f81260bb400282f70cea19dc014811501ba1f342a18a0f00ba18dc25680db083e1abc50b852b080a000c0af83c90112075c5c68309013e0e040778373083219742f6813b17ce0bcc182c3bb007a0c121ddc8070082215a179cc91079e325a09dc8b5109e2e940a882f28053150c00282f70cea283c02e8637095a19dc06d841f0d5e024c1768a1702be197c16281b903c20eec0ec87cd03be03c428d83cd0d9200a4100838103e61e9437983db07f605540668b79070a04ec466848511950fee409820d10290f6e471881111ba238424283cb82aa2de2014c05d0d5e107c17b86370776024c0af81d900520f2a0f9c81902aa07ca1e6c1df125a23e448788e7041a1e921e5c0db05da0b140dc820b015a04ba1ddc09305ee05045ae43818c0a1a7a17bc05d0d5e024c17682f704b21f341c083bb014204a21ddc003000a0eec03481288777057c0028411074f02241c7c1d7061204aa1c0c0930a6a09662a1810904b10c16021881684eb0014182800300da09d2021cb7b0086203219dc0a501dd0ce6567823d897608f2014c2a30052037217bc41f00060014210841905ed0c16001800500ce2b3a17bc06705df2b3c001800500ce09d60db85cd036e12ec2c688b883cf026c0fa81e711a1017620f805c84b3041c34440958b1e248a02ec09305da149453e822900ba0254183830f04b209d40da8419115d09d618382750b1e1a7c20c892284eb106448f4259812a024c176852514fa08a402e830704b20c1c18782750b1a06d434f88bc84eb0c1c18781b51171096634f84ba847b22e42c688bc8453108c177405d883e01720d2c041170d01762f6809501b60954183830f0a4a024c53e859b080a06d402e881d1042208c406848703de06942a9880b04da0c120d2c3fb0c8d017604a82590cea10f404987f701b617b4295853f00ba15b4139836914e1017604a8525012629f40d2865f0b360c1c18781b504ea055421e80db1452095402e82f7090e08a411e88f9121e22e44738625053e0b2c0f6870e847b09d412a80db05ee121c51483390c4a190c3f1833b114e08f446d433b83ea) (ReplayFast.packedGroup 6 0x1864026902b02be10041b1835906ca068c80c8398826f00a403d8136824300a403d81c3094201ec04981410052013409084010286070c02e815f01ba094c24f85628243024c0a08143031e013481580f1005201ec0e1805d0a7e057c24c83630f3e0d641b284a1093e068c12982230ac618640f8812107fd088e29f802104561a5c3094211905220b401e8804831f00a403d81c300ba024c29f82590652063c251849d0456186434f418f8126082c176805d065206e40f081070212013481580f1005201ec0e1848302be197c24f849905f20eec06e834706c608441ac852f04a6068c30e86af04e20ffc1c18353051609a415082cd04460a340c7894b0e8213ac53b42699212241c134890a84470a8416682228517233446788cb04d313ac26a8461096e1e243c0422384d21b1c0a981e109060bec3a48efd0dfe1cfc3f180e50516190c2f682230a6602b21a9c845105e20d441586c7059a0a841338afb06a505560aa815310090eee03d805d0052024c2008a05074f03b406e404d812605040264329858a0962156c005040207dc04441cd800a150c0e69010809b00a403d81c309420132086c1c715790136026802101260b7c06e815f00ba0bb4129862d009a00a403d853f0d5a184c17b82c5045501360af82df00ba024c17680dd04a618b4014807b038614fc086815f05be017404982ed01ba094c35781d90c5a18744cd8355205600a403d81c309061264156804d062e249c46589370f4a168408f8221044634d218bc317125e20ec2fb80cb1ab10c5e3d2831706520e9c08f8445044234d21d3c3d7079e1d6c664404d9452238c474883111c2237c473826902a613cc204804d10a6042447284d518110e6624c806501590ab60018091055a00ac1ba820915cd0ab6048849906fa18441b682ac85bf00a403d81c305be127c319438f860a081c41842df812600a403d81c300ba0ac61a480ed82be2b1a03dc0930a861414288807b0d060b7c15c814505250176158805d0052024c07682cf828a070a158c05d060e00a4049903300f603b40e142ad815a180c5ad827b907a225c00a881a84b726f46384121a056126418289fd01e2132c0908899112e109c44d41218932038c499883d10b624d426d812083e3057c4748831111a229c47088530e060ab43d7413182be0c142eb889f112e202c42685f7007a31d208fcd9b1d36087c6fa40e382be2bac223870303022d6c1ba8b96815b1264046c60311c101961898603112e24e449b8553172e375a02ec065060e024c02e869f04b204aa02ec05d01b6019429f86150c3200a40498499038614441674065860e036c01480930a7e037413580650a1e070c158806501ba09ac056830f0052024c32f808d01c616ac7f440e38a1e070c24c83070d3e120c18781b501b6095407188a711d2214c44688eb11c2239c156855304b5038e06d8313060e1a7c18781b504aa000c0af8661060a175c009802b00fa02c43e6803b01e204c407186f91e76047c430885f10c617d43c64131908620b42c78846811b00a404980650a1e070c06e826b01b614fc086406581ba09ac18380db0052024c29f808d2066019430c86ad00f7150c28285110d1501960498307011a40cc06e826b015a0c3c0da80db04aa00a42a1865f0d3e01944ff87cd0386155c241873300f63d8c2a8836d03e2126409888e910a623ac3a288e104b7138412d4131860e1a7c13d860301b6095442d893b1272139c2fa813080f7000c0af85430b760c4c03d802b05ca19842eb8499060b2ed45f7883c85cb229c473858f11d5023606e82490052024c06d80dd028a070c4cd800304d60c1c18781b505fe14fc0af80050a8605040ea82e50d7e0a1c2dd86151ec60dd41b680b3136e0f04021808d047d0b96014809301b603740a281c304d60c1c29f82b180ca1a7c086c4990c3102b613680dc811b26f44f98ba918f900a620f802880cb0c1c17f85430d0a1a0c086829280bb09ac06e40518a861a1416f82b080531084014404f8fea02b46e481831bdd00a6049802900ba023406d852b00a2154432d863905ca013c20982b0809f106404980290a56017406d80510aa2197432d863905ca033c0468a1702be013c34b81b9060a05044f081d903be0192182c0290a4a024c2a280050a86052c819868b0f863da2167c20b16b90196001853f068a149400283d301120dec0a58837041607fc0328043192d0ac60af80050a861a14341810d144240cc044830903ad014620c805085070bf4528415187a6325a028c0930052017404680db0a56014431c865902a206dc12f8043192e285c0db804305062f9c22882a3800a150c138839f19220f3c4968591122d0a0e31c88bf116a22e44558627194e0a0c2ce82711161010e1828043115d097e2a1820b025a1a5c15b868482a31494001800500d2019c160820b036a0c040fb81510295014601480930006001402881b700ce0b04095820b8a860424083868a80a3017404982e500520234292854502be00142a18413073e0144044814103ae0c247a186850d161a7c3028f6880a3150c0028413073e000c0348029011a057c0ec83d300a20dcc7578def141a328a028c09305ca14940a5902b0052057c02e808d03b20f4c06d80cf04a6187429584050a86197c151820b03720a4414e8685095a0b1434b865d08aa))) (q (q (ReplayFast.packedGroup 6 0x57c131404d8052124c02640c78182352a056c2090ba5013602680290a16029e21081c2813f057c6318c67048231aa03dc53f0c26008202ec41508360e7a028c1311119013602681410286032401480d1013e029c03d8543000a08cc2858493038610641cf841f0a7e06dc02180510b76325c1e982f70d7e185411f847708fe0c5c4de84550f4a249a028c09f0052142c24981c30832029c0db8043009a05040a180f1000603240688051083e01ec51482330a7e057c2a1865f03b2075439d85b7058e07e414389a118de017430a82e513ee031a026c09f00a2029c014850b0926070c20f807b145203240688543000a08cc20c839f080a013429f865f01c240cc344868b0f9a01c40448a130d3e010c1658619192204ec1798477089e02b453e859b019a2e1c477828911b90386001850b0926070c20c841f046614fc0af8309060e03847af8175036e010c63780c701c60ae430a82e513ee1982071cb7d036e06cc179885701fa240a04fc0a7013e04a2028c0a700f6032401480d10a16124c0e184190a7e014433a861501c6042409440e3836e010c071809318dd038e21a8b2280a3029c03d80c90052142c24981c3083e08cc026853f0a8618d42db805101c60c2434f8619086a29c41ab8bf0819b055441188051032205c24784ed066902b64968385123d029e00180050052142c24981c3083201a403382c1007601ec06480d102aa107c119804d0a7e150c32f8283036a078415681f7029616ec078820b0212041c12c86bf019a07cc3e9847708fe29c428d832509da0e1426b83b7096e1e1c3ba407b8a86001401482330a16124c0e18419083e000c03d806700d20b0414181b5055a07dc0a585bb00fa082a03dc0290a860014119850b0926070c20c839f083e057c0db807b0612029c2db80510d3e097c0218c9707a607640a090330d16133c7c080ad05462f9a056c8b11172167445f40a780f60c2418081b701b600a40688543000a08cc2858493038610641cf841f0cbe18ac5f4807d0cb617b42dd80a706e60da41af856b208a02b44c680f11ff63144097804318562fdc00a812280f706dc06d802901a2150c119850b0926070c20c841f0006057c07080e305da01f40dc85bb0cf20504094804300f62fda071c1b70052142c24981c30832107c11985430b6e016c02883d3192e010c10582c5025901ee06d815f000600a428580d101c23d7c0db8543000a08cc24981c308320e7c20f862b05da2fa432d81b906d21a5c03d40c9805203442a180050466142c24981c308320e7c20f80030a7e057c06480db095a285403480210a662bdc3058043068a03847af8bf700f702b4330823d00f5038624981c313420dcc0d040c981c200a42858493038610641198003000a0324034828305760ab40a540c981c200a42a180050466142c24981c308320e7c20f853f01c616dc17680210192184c2aa9027203d03260db80290a16124c0e1841901c2150c0028233073e034420f80e30b6e04a402180210e76000c29f860f0cea10ec1a2822317e209cc1b080ad18de2fdc13d80c9109a005440340e38052001411980e317a60222071c0290a162c6c0a540e18282050c01480050466142c24981c30832107c001815f0a66075415d806915ee010c13a85430b760bdc0a840ad836e20b441c81a51009024e182838f10a501f631586be80f7005440b405d85de225202dc15f05d2075a026c0d5005300a403d81c3093e024c02e804d0ac603b4014807b0f1d0136014807b03862f14049805d00f600a40e182b100fa127c319804d09422c5c3cf83590932187429f82230c32016c056407d81260b7c026805d00f600a40e182b101c218dc06787cd0c3a04dc02dc05b108a0864038853f093220f430c8bd70bee1f7c08f86db01c60a14048882f1086168441d807d100a2db44eb801300762ec4094821081c7211424c883d0bee086429f861902be20ac071836d06de2d6c4f48753030637c202dc2190126013402e807b0052070c15880e10c6e033c3e680710c3a120c001853f04c21ab430c805b01ca004c1ba836f0056273405186ff0ba2180c3f0893712722dbc44b40e580ba00a403d81c3009a024c158861d0f9a01c40708637019e1ab402d82190a7e1864002854316b6039418280cb025604a45ae82b704f60164344807d14b50396130848302be039437f87e1031e2f5c32288970aa2175a0c7c2190a7e18640af8939113e038c1b685d680b70984241815f0122063c7af81a317620c24102855102560c14072822f0df23cec02d418f84c2120c0af8013004e0dd44e681a10df21bf437f830903fe3cec36d87e102560c1402d8bd7126e2db440d405b9272218441188bb09c2016a09bc09305be017403d802903860ac407081370932088c470413781260b7c026805d00f600a40e182b101c218dc067861d0a7e057c21f82230c3223a44188137031e068c1b78602831f057c2a88375045e067c10383090256214a09bc05d012601ec01481c305620b7c07082230c6e033c418853f0c3222340c7813706da02b20c7c36f015904de026807b000614fc0af854306f6175c1a2820710a604ac0948b5d056e0ef452540e189460382090c8f11186168c47f404d805201ec0e1805d012604dc24f804d0ac60e9a026c2f9005201ec0e184990a7e127c02e8121142a) (ReplayFast.packedGroup 6 0x42c22a8093018f031c6a9413b8276150c01e81b905b61df209dc03d005201340af80050a860bf4129847d08d611dc0e1815d05720b14345810f099e106409d415d82be00f417e8253005211f423581c308ee150c3418685051e133c0a8c419005200142a1813b84660e7a09bc02902be150c28a826b0b620aa41168631057e1a1209ac8a50257234407ac591118d01ce0868c64807b00a4119803c80c321a4039880c807b01342a1803d04360bf434f8a24807b015c026800501160184078813501ea04ac452886b1192230c407814f05a613ec20581ed027a1c547e286db012e00f442880d7026e230415382570e8e2d2c59e8221166904ae07a813500c203c4002804d0116015c32f813f198a0544095828f01ae2ab446f886d11b2229c408814f05a613ec0f1840b15ea1c547e286db012e06b455e8b3904721d1a095c005011633140a880f1021e04ac09b80d68257236c46f886d0256229a09bc2bd155903d601480f501ca029a095c4fb054227b207ac04d00c204d4078828f026e095406d80f5025604ea07ac005009a022c09a8cc5026e036c09a8061000a0134045805702a2229443588c9118603d44698bf3054e13ec363827907ce20ba0a8c13f0442339a09dc04d00ae230446f886d11b2229c474814f05a613ec0f186c715ea1c547e287370e8e0abc47581c90cee168c4764137826a01840788005009a022c02b815f13620a441028209026e04ec6738cc50442239c46f88d9143a223209dc8a510d6232446188c1111223440a782d309f6095c1538bdb1f8a04f209bccc7027e2fcc4604135809a00a407e80a7023304b480580e481eb015c45281e103d607bc148888911a20df40ce8ae680c3013403080f501fa108c05640f5800a01340458cd9000a01340458063817a32e2030c061000a01340458057026a04640a880f500c604dc09d88c911e2083455e88df02d609cc44a4151800a01340458cd881eb018409a8119000a0134045805700c604dc09d887711e2083465c88df01ea08b415e8858827728a409d887f12a222e447c88d1029e13ec169825d0542078c4f3413b8b42230c1068021118104de48788c50b42241208cc005009a022c01480db17d20f4c08c413580c203940268029014e03f2095caad01ad047e01180d6814f124c05340e58052150c27f8ac280c30014026808b00ae000c03080e502560f4c170829306120adc03686f100060014036808b023d04ae002808b000626ac0368adf023f03f40218c67017a3182072c0e5201604b2072c04d005210640724119a06a32fa072c1c301c7125c06b40e19182237c03c886c80c702f465f406180ae0134030830905720adc08f806280c300a4026805705260c042498005011604ac031841900c2070c5e080e301c203f2071c721197d018e002808b000601b437880fd008631a202bc04d005200142a181b700c6080402b8233092610840e184ff0a1204b4345811105860a4c7a182dd01160386059802501ad033643788f100f2230a03ec7a5027e232203ac89500f2219a031c0290926038c5c982c300c601d438485430b7616e45a98243036901d6014823300c6154407182c3172601340af8005010e076407e807507a6333466b8cf3050606d43e9830f03fe03fc1298d070482204c47c8393111d01d601480e30a12070c03182c317260dcc03a80290a122ec4189828300f901d618781b480c701340af806303fe0684136861680c70a0c07182c3036e013401480050a86033403a80630d820444814407582762e340718b9301ca052c0db82c3009a0384001802b019a0f4c002803b0052150c1cf8119038613a427f868b154603c4069847b01c2004c09b81350dd63f1403a88c910ee01cc57a4075800a02140af8075163a06f46804137800a02140af880f026e206209ac1e70816103c49641198a8600141cf8003036e2e340718b93058600ac06683d300260134042803b0052057c32f840506c2034c08c81350dd6079c407861f026f204c0b58075163904d67a68fc5026623fc4988075026903360148003000a142406681c3083204da0a5c233005104ee07182c3172606dc026800302be00142a182830202181c2dd85b9019a2d4c20881378256019a080c08707ee293a072c0e305862e4c0db803b10161c2444e840f03ea0134433865f111201cc04b86eb1e9a3f1407286770cea224444d84f102062bd2072d0530266228a071c1b70006001409681c301c6106c4df900481c3057c002808703b2013c072815d01c22fe40c08bfa81c7047c0db812d0506070c202803b009a00a4001800500ce0b040da81e1061e07fc0fb8101021601f457f80e28217150c341810b0d09038e6158005010a14fc189861501c604dc0a8814b124223742a9813a82a328a443f89511042239c4a9814f05aa099c04b82ab02d9052e29f861502961634475414b8276154c2c68958827733c466582211a05038e29f861500ea038c086813791a223542c688c681c70c4c11980e2820300140db812d0006019c16081b503ee0c3c0e18543020216e2098c25315b5047e0148493023d04b6014854309fe303a091c30f01dd047e014854308321b0460781c281fb01d443b881900e62322072c075021a2322071c15f11be0cec35b8dee809f057c02740e182ba2ffa066c04d000a19dc33a81168193)) (q (ReplayFast.packedGroup 6 0x2b62928b44815710fc09d409f8aee270204dc575070d025e1908a8a81231cc437a40798bca14a203ac5eb0b1501c62a4890c80d70ae44e440618c92152430982bf121901660db81ff2009009e210802680af12540e14051883a40ea026c21f199900f60d88fda80530ba417180d6802700a42498013083e004c0a5805900e2013401485430386039401e8061015a03f201ec15f00f1004e0a5805900e201440098057009a00a40af85430cbe00f40e18509026e0764444886b1192234407e83d311ae195420481330ffe2a642e385510aa6013c469802501b614b4317818a807b052c02c8071002600f402b804d0052000c29f815f000a150c32f8525012201ac39d85b71d9e19e435a81d503f6094c20c839f00d2025c41b836106d60dcc13e898d025e010c1d685330526186421a80750595025e0a585250122016403885430b6e1ad40af873b009a01ac767813080eb2df45c380f710ad01660148233009a00a4002805900ea024428480e5012e022c16e821a812f057c0ec809a8123014402b804d0386106400287e902be076409a407580ea107c0e1407580b201440268029000a150c29284e909fe142407280d30b8a41242e9886b0116232446b830103c2082416c8293101e03c4205813d0e2a1b6c04b803b078a01d202cc04d0052057c002854300b2024420d81c307fa1424072812d00c2171416e8b0103fa04040ea409180b200a42a18137046901660268029000a150c02c8101012204dc0534091800a013402c808b03a604040e6859b0052197c21185ad038613a427f80e501a60a4c0dc80f101b6053a02cc02902be150c02c81c301ca04dc030807985ba1e7202cc0570a8600141cf800300f216dc2dd86b50192016203cc543000a0e7c001842300b301a403a405180ae01340148003000a150c0df80590296022c02880610b76070c211841b00d20e7c03a4051800a01340df814b01160164014854300f2070c27f850901a61714048805101370f4c672405181a6000c00285d3060226fc0978050812300f4002804d037e022c29f83c1066233941e98feb0b9e0c3c2b2822b0c3101e6002804d037e052c045805900ae106400180050a860e7c03a842100d101d66628cdf141a319202cc1bf009a00a42a1805900c2070c119806b8a8616ec21180fc80c3141c28485be80b30174086801300ae0134001800500b2070c0358417082201a403080738362325a035c1bf084203f202ccabd00ba04340df8057009a00a428380e500ea05ac0bf80cd188e016443480791161016607e81b1192e058407080a90551004e0268029000a01ac00981bf00b21494283850901162a341e98ce501fa009e10280270165016600981bf00d6013400281c3015604fc02c8541131600142a0813f021a030472c405d821a376202cc029046601640268013037e070c055805700d600a40018005014e106407e8069198a017403985a11162187c020891680bb33f45068c9680b3013400981c300d600a402c8091037e02ac43f823302be24b403c811906be0d840d1405982a2070a009c057005200142a1809f0026171425f81c300b201744684059800a150c2e288a500b2232437a80f480b3070c0028543079210641cf4013809a027c4358057114a01ac014865f0206149427485070a12232446b82d9151a23441e981ef08121aac3ff86db1532171c2a880f502be068c00980d30a4a0f1401d809b101e081402c81a105fe0142081c057013e22940e18103083a108c09541038832040a08cccdd19ca0f3c66f4103901e2294001815f000a01a446381a506d60da40d1409f80d601340af800503b207e40eb82dd01ca02563f481c280d700a4119806b0b36013401480050a86197c2df85b703f2077404f81c309d213fc07280d3025a057416e829303721da4038810101e2067404a8b1f00b2046204fc5430b6e16fc0af800502da1944767817280d7013401485090d6a1abc5e681c300d61b3c30b82c880d700a428481c30a8601ac20f85ba80d701340148509038602ac02b86af179a1ad400180050b56105c20883e300d21cbc06b8279020606e40358043075a027c63780b71709027e45588a500c2027a035c03d056e04a4264806a8207000c02b800500d20c240978309009a2f3406b8057000a00a401e865f075a0a4c021830904f2000c00280690a7e08ac077819b0a5a186421a82cb170a03dc179884b0206215209dc13b176617cc474415d82be05720b6c3e5034e04020aec2dd179504b601485430a0e034c0968050829f025408cc875124a09dc099403d823200f204ac14f012a04f438a87170ef220043558931171e253a0a7c87710fa135c5c7838516161dda04ac14f05ea0b64169893112b6253c47f8407066a09bc2478848807b00a42498233007a015c026815f000a150c0e184190fd2107c2dd86790d3e08f44578095123d04ee2fc8bb2826f141c28485b680a30134014800509fe0142096c2dd0b7d034e09682b901c900f6014803d01a604b407440d381a60c1c34f410b91be168c46040519652039201ec0d3060e1a7c02680d3061e057c17f81d7015600a401e853104da05d413788370a560c1c4bb813700ae000c002854302161a144db8293015e0eb422a809316ee175c02840d3805200f44bb813702be04ec180830904a6034c23584770d3e) (ReplayFast.packedGroup 6 0x14fc06a80290492034c309843900f6019c0ba8bad174d034e046822d04bd00a612f808d028a070c06e80d50282020401380130d2203b4014826304d6126406940dd811a0204013825f002614fc0028543028a050406e81c3092211ac23486130d2200840148067022a04241d18211030a39aa08ac53f0c26008403380931ab1023612f8013000a02340888117056e0452046c081000614fc06c84ff15aa07340e186130042019c233802102a602320c2cabd004209040a988d881d313fc0744115852a0b6c06b40e79b9e038e05c8d268103004c0cf81f104be00140408719022902060c282bf0026038c040853f0d32039c30c40e383d2038c12f81450f1d07a6071819f0102097c0ff81e9045b051435641ff82be094c06a863283d3004c29f830704d6186434d40e3833e07c4040825f002614fc0af8005021e0b1434d81e9038607fc55c861901c609ac12140e381c607fa0f4c19f03d2020427f81ff8c66095406f41f1802628f20f4c25f002600140888117058a0a520f1c2db17c1067e00982fd0d390616009869c8103004c040869c82570384083c0b91969038601380e11bb2087c6ab404d809a32d2055c02704be00142a18aaa8123009c12f8005028e021a040c22d04be057c00282c50572043c08a8505144d009e0138233048a099c04082b70121010640888a70082237204ec1b70671024612f8005028a1404088408184be004c0a2826701be0b6c14a406781560984470406586020c2414a402784be08cc209802716a6070c3198145013a099a013c49906920194136802703e224e2013c25f046612845b4806502561c3424c80d9069209b4013814314fe187400986330da206145e280030a7e057c0028081033e0244033810706ea06840ff853303e2010c30c88e10126096a083c4990942078c7af82690aa214cc41e8093045d020651484990942097c0af80050a86041c08483a10de607c449b8907119620f445981e9059a0a8404082f10aa22e720f8cbc5093214fc0af826906ea0dbc0f881a084d32f1424c853f03c63d7c1b681f18a661864301412b8a46057c0958365034501961a4849900ca09ac03dc07b0455032e00982b305290196119834904be12845b480d9028606145e2849901e2004c29f815f0c32032c1318107052a049404982b5057218cc368856d0cc2175c1b7806503e10616009815f0b6a3b3c3198252819714fc24c861904be08cc25080d902860d2400980cb0da218cc07683070d36034e069818504c302ac5d985f51271061629f861902a73564718821f1bb5034e47188db11c2230416888ed11d602ac16684df01a5032e29f84990c3212845e28483145215b4065815300ca02320a9c36f0309032e4488897113a20ac444888d03d2054c13082cd053e032c4e54185830a2af20cfc41304be004c0af8005022a2b1408882630612143c0cf81a106ea070a133c25f000a1404287811684c7004c17f83070529097e113825d817a096611382578172344203dc2bf00f5042e08588ec84ab057c7d641719e4e05c2121c46b04a508fe10f8d108053057c2a181d900522f5211ec0d9072a035a11cc15f0a86076433c8ecf15ba16da11ac0b9044d08b60098698844f36b4111c0b71a9508462a185bf00f908366de80b71add082e3198a3f0c71082623f80de840f19bc25c843a84030b8435e412d8afe0e6c1ef812c80db003c036413387c204ca0fecdfd038e33820fdc47102922cfa0fcc52308a907de2bf839f07420f7c08d41f580261c8a0f9cb4101bd0066102841d00aa006405a41ef8d46170c75d41ed889e10da0f5cf0f13d5079e0d882270b31078e0af81a283c340342de8ff083bb3afc2e18eb8839b1b041a241bd9352260c4fc418b9376267a0a5c773029504c64c383d720bd04ae50b818a808f17ac09540078262001c0de804707d20734098857f0736001c1d2832b0eba067429c41d38ad22a9a0e6c007026225f4550803709fe13420dec9610b4906d60d88c92835b397c3468e5a833b15cc72f418f8d7607542df4047808e04c61f48f80823712e40e1404787d20d5471d835b0bfe142423c400787d2266c5548007031e06740238ba31aa5011e4cd8131088637546498db5076a06c408d80468263004c098899b017606b20cecaa907d20c340ce89f8831f0fa40098007155204c44cd87b313f206f471d400787d2266c554800706b6063c18681b4839335d405c8e72837b02fc5aa41b58c0606cc0d6c1ad1925001e1f48aa1092615fc00383570ed21acc0e14047808e0caa003c54f000d06ce05d8ba2835b38ec6ea8db51492354a0d3c19b1c55069663281b11989067619887b2833702f46da418f87d215fc1ad835f078e26720c5c3630385060e6cb80b91d2505d65cf8d9282e715d42b98a7881370ea4779809a82db11ec5b5416b81ca3c441a741618312156c1a7415d887e3e6a0a8c0370a81053e7f7811308b2129451b413780263cfa005c00b026d052e3af8588827f222c4448008827b00cc045413b8036108405a413786423eea09ac53b201904ce1f781c282631604314403f807e1a6a096c3ed038504ae2ee85e71d4504a638d89de82331924539863705ce12aa086c22101c9040e0e3873481ef094406f40f58f760c9a072c18902c9034e1528664819b17642fd407d83be01f2064c5791dfd)))) (q (q (q (ReplayFast.packedGroup 6 0x71c4ea40159b4a02e468640138d5e158c24d820a801310d44e140058012000e014841f00521084020802b004a00a4202802704be004c0af80050a8605541d981d907a6010c025855108320d7c1b9839f00fa000c67280fd002a050c40c880b101e209c40288210b2a079427c82d704ca1efc79c8f4d053a1aac14a8281102900560138015119222244198c5507a2315a00ac02700ee20ec44a8015188d000e0148043000a106400180588097057c0ec80270006001402581a3009e202c44a8673027d012e00280290832000c02c88368087009c020815f04be0ecc0ec802b07a600a4009800308323dc464b80430e320ce2015c0290a4a004c35e82ed00550106014802704be004c001815f0a8616dc2dd82eb0056012c0a082290cf2181c020404b883200a2015c025002608f2012c02908320134015804b000a009c2a1839f0052057c3f4802506c2015c0ec807d01fa016c1e9810680b70134014852504be004c00286b90d7a0804127811701be11dc2664057804e097c009800302be00142a185b70b7619e417582950c0e043c7b8812e805700ac025c41f005100ae0148419009a00a4295802704be00142a1839f0056045c13180ee8057016c0af802b03b200a402b8459009a14940138013099a3e0423b807d150a0f4c02e80fd198a335c6008cf90096341a02ec421005100ae0268029004e097c54f83b3043600ac05082fd0375016e02b804d00521494013825f002600142a185b70b760bac35d847700ba0ecc20e839f099a016a02ec0270a8616ec014852b1d9e03ba02bc04d005214ac0f9404d805214ac0268123009a034406787ad04be050406780d1009a057c0a6814303aa004c348806d00ae0194033405780ae01947338069155e01741208c4702fe223a034c8d7139e230a032c02700ca00a202bc02706aa00a4002854300ae0f4c090841b073e08441208ce880af30046838ccd19e605fc120888e809b034412f8143019e0504026805680cf057c70580b91a89019620f83d280af18e4014802702be150c20f85b703b20f4c02b827d0132367405c8e9c80af0dcc014404d804e00a4292825f0026000c0af85430d7a107c11485bb0cf2181c20c80419ee21a7404e402984be00a4033807b0082037c07582ce8083009c2a1807f00ae08e42df8041060201342e983d2809b00a4067804104de01ec17e822b004e015c03f823900ce0d5407581c3015608442a185bf01c20132020c07f00ce01ec01480eb04be033c13780810a7e057c00282530c660194087804115fe0242026c057004e019c1aa854300fe08e42df807b005203ac0e180ab020e0842020c0050052033c12f8065021e019c03f815f04de094c319802700ae08e403d80eb0386144c25e85430b7e07e432480410f7a080c046404180f600a412f80eb0386009c033807f019e144c25e8453000a0194087800300820c2409780a9066201a2020c06700fe057c014826f04a618cc12f807b01d6070c01380cf0a2612f40fc860b0c920014032810f00ae08e41aa80ab0422150c2df81b90ba2049c1e980b1192e1b64070804d00810196033807f02be00a413782530c66009c02b823906aa01ec07581c30156084412f80cf0a2612f42a185bf00ca0aa404981f90c9217441e9812a8127019c03f863300f600a407580810a7e024630d820b004e015c03f823900f600a406785430b7e1594012808d87a603f4672407f805209bc03d825f000a03ac06781c30a06045c0888065046101ee033802904be12840e1814503e501b6013825f0026057c2a181450286063a033c029092e070c27f850b0026097c00281170356019402b802700ce1f1407e40678052125c0e184ff0a16097c002811704c603bc02b8029092e070c27f850b04be001408b8cc508e201b41318111056e08ac040853f00ce1154229861506e209f2033c25f0052125c0e1850b000a13fc08b826302220adc11580270a86142400981ab0b7e015c040853f0c362fb43ad806702163412036c029092e1f9a02bc029004e097c009800500ae125c0e1850b09fe04f402dc1ab022d015e014825f0942070c0a38091004a07ca015c065004e0b7402d821a805300ac014815f01b6015c032856b0341019600980648057015c0698029004e004c0af849f038600ac036856500fe023432480dd01da1a3c0ec807b056e0a5418082e101660f4c07e8d0480f700a406d80571362034c0ba807b012501fe013825f002600142a18147010e04f416e81ab0436140c03f408d8052127c0e1805701b604945f0406d893e070c06d80270cb6100c1bf402b8052127c0e1805701b6020401380030056023432d865d08060ddc05181e3002614fc002829501960c2415b82b50c361bc4198806c814700a424f81c3011a03b402b802704be004c0af8543027a028c16e81ab03ae140c3b4408d8052127c0e18057004e097c009815f0a8615941b8808d028e04f405182dd035625e40eb408d8052127c0e180ab00ae004c04681e305290236001800506120adc15a89ad0de1015e12f800500ae045c167849f0051015e01480570a0a023202bc02901b213fc02b40ed828a097a06ec46f04bd034e0698029093e2f8a069c5ed0052097c29880d9028a023624f81c280f7036c24d807b03862f7c22a407b84be126c0e184bd08a900a606e808d0102) (ReplayFast.packedGroup 6 0x43436f84c904b904360868d4e818f031c086c0b9007500f664680a9187900ee0c7816500760604191802704460964264902b08b2050a01dc165003e009c0038e830076327c03d8e751ace00f411a403b8646009c01d810d04b2064e26480ce831f05940c5cac11c4d04be05b8d68821b007c09740d18eae03443d1405b80660372021c07b019d00f67fd843f09920c8c0198141011a030c0678053010e0f241c4401f84be040c815845909920c8c0138033000e007c01e83250a96037408981f5008604340c7805b189215e47eb85df1f4d04366a58c3b1c6238bc0bf810d20d5010e2a583231c52010c2ef8e50807b007c12f810320563fec22c84c90646009c01e818b12ae063e0bf81438066050404680c3019e014c0428143010d062e013825f0206061619184c90152033a01ec43f1f36389200fc103084a00f400f8e2682f305fc0bac55f06f1013605c8d84808735446208043009905c605c8c0a82cb051c715415f84fe3b1209bc7a31e021d8c2168350824b02e47154103828e05ba07fcd73017239c2066d05f177501b603a8a6480b7311c0408c3c808715bc03b4027804e058c02d8027000e049412c804300da026c05c80ff041e02e46aa818102ca1c743b180cd0f8d03fe003809b07a235540c08171019b11648158d528087016c0218027024a096406080b9019a356c57c8d52819b152c1208d53205607d422c86671aad016e013812504b201b405c805a807b02e401e40a38172353a021c04302c6009a036c0c1004d010e013804300b302e46a64043800e049412c80270086026c06080b900d9010e02c8027024a096405180c1017200f41e8804304261a1a021cd53064640ac04e84590086301a051c007004e026e05c8d5080b3009c05c80588127179472e405998de001c6a88027024a096402c80c100db016c6a6815f1aa9016e6a790231aa50166013812504b20304017803d1a9a354c1d5902b03ea11640c58d56807b353c5b08d52804f3364003812504b2009c71481451c56016419184c920563fec22c803d1c62016c71986af026a04da02dc43f0aea2e545cc8e2b00b607140e080cd0f320a6c11d822500d900f67fd902b089e11d401e405b8aea060483687290dae17640a58e31089e389202ccaaf1c5e0f543314027804e38b201ece2502be389a013c02702ea049412c803d19b201642ba857d1c5640ac04984591c4a0ea477d40598afa01640498e2480b315d41e883a90d0e10bc77d403d804e05d40928259028a389c18f80a30aea38c4715902b1ff60d6c239843f1c4a38cc1d48194804f05d4003812504b2009c1a387a519b200f45408e2f1c5640ac02c845902fe3bec61d83a906e2389201eca811c5e2a4c3b687a308620e32013ccd902ea009c7138b611c55009e0138e27007a17047178103075205e201ece2f00b638c42ee803d06ce30ea02dce2f07aa2a0407f835b02fa389404d843100b5009e7138e2f1c66178c013817986b638920bac0071c51041e1e78579020d058e05c8cac82c315d41a083a908b23bea02cd05900b21cb422c8771087a12941c6415f83020f4431f8163200d055622c83408293178c2ee8ea0810315f4049403d838e15e47cc4007810200f400387910a8102060038b14807b020401e40db801a02c2040c007171500f64d18007800e00f40a9803d09960524003403d800e261429e814702aa001c4c2821c800f00f43768147007a069c4f083bd1c76051c01e81a71c5627841d2899b079216040038b091c8d001e1908169000e002c72c8c4303fa198c5778e570442020472d403d828e057c0b084cb133627842f783a5006e0c846708c931c7600f406d8c42807b06c4373803c82c304940af82270a7a131421e8daf08ce11c40de415f828e057c0b0416f82b638aa0b0c125028e089c0bc84c5087610fc63c823f16fa0ed47c9415f82aa132c4cd89e10bde056e05c8d5282ab132c4cd89e10bde38aa0a9c32113c2132c02fc08d00be030a0a6c4cb029300d40a0860c828f03040a2c0bb1a95050e1e481bf02dd04fe61d817f137104be05b8d6682530ee426281130d9a04a455c412b836231ba094c5091401049605e822282470cf40964121879e3be208ec1890b2d0196227806481ab03540a486ca80070c740658002822b18f41288a6d0412143c825410d936a1c72085c1cb032504261fa81d30fb9015e23b805680830f3c0204107869a2dd43b2843f0ede3f2c21d40fd8a9a01da076c71b021903863928a5881bf000406ec31d01b700340024013802610e206cc429069d034e6db85e91b590346215832c8007000c4bd40cf800616ca065c0031fc9030e0018a0a812f000c04b40b380062cda058c003161d02ae001811c8153000c77340a38006149a04ec00316c502660018e7c8127000c7d8409180061f42046c0031efd0206001833e80ff000c7c1407d80063d7203dc00316e101de001854680e3088418c406d81861d1a034c3cf0f71019e7f787430225019621d8439094a1164064405d888217741d8405b8f563e34392843f02ca0864038405987ae071c0b7405780060c8c128850d087a18e42a385030cfa134a027c7550c8101360bf81288097058431d816a80870d3c788830a805700ac6dd40418aee056c3f287aa805702e468b4029889a081a013c3d50d0d002e001800a804b)) (q (ReplayFast.packedGroup 6 0x6c4c2801b003203dc04485ed02463b7c79b8e351c6638bc34686a3013e19b402481051b5900d601a848d1c6100d601a80e6819340ac0ae8ffa806b03fc01a80c91c5103fe01a80c901fe17940d540ff806a006c0e68035019228d401a80c901fe006c5608e450a3a006a07fc0ff019638e207fca350f561c9471c8d51201e087c5588c908193261400d4035806a006471480350032026a063c1bd01923a1a01ac035018e006c0b98ac10646160c03b802f1cf63a1c0de851c818f00d400d8089158203dc06340898ae2022207bc25d0092006a064c1bd0bd23ada063ce2714d6147201ac03501fe017e00d83230a9a160c03b40358036071401a83230a9a01dc028c54d089e3fbc534869d057e124c183865b115100d62a48035089e0db478d8371026601741ce805103da142c4d4405d86d2046a00dc05d0036045423f81f28037006c02f805c80370174063801b03c638cc71285e30fde352a00dc01b00ba1a4c5ab40c780ba051c1ad80c901ce017408480c706ba403c7468c4d193a047474540c9828e006c02e86931c9902fe2ba85711d5902ae71c900f1921017602e8e2b00ba056a042c7390666267a034c3c9179208b202ec0c100d2006c0428e271c52373c2ba80ab1c621774056805d1c4902b63ee817d201e076464540ab819628647128e330752117420640858182389c06080691c520214043cf8b085e10c406440859c520f6471740838886358a03ecbe70ea2323a034c07d1c5601f403483210036020c054814d0335020e54b801b0022054c0cd4069803601a40cd407d817e030400d807d02a636b203ec14d036501a601a80dd201e020c00e405f818e38aa00cc019152d013e0a18e28803b050400e40238a0202b200ec033027a02145b981768037008c00d801d018e359200ec125003706cc0118109006601f400e80bb0046006c08480c11ad235b46b18d6f095e1f2c0b6401b8366008c1f580ab0766006c1f58a9504320822011c02316563584011c04f0046069a027c1b30047013c0118a19010d008e02f804f004605bc0348b56804707440cc802280d302ec6ab8d5d00d2356a043c24d0066050410d825112fe007407b8191023e11f404383f9082213344ca822480bf0504019804f04522d9c1128111024e08ba011c1d113b21f743708117164a00cc0a0822d010a017c0118b68822f1f740e88033035208147b9410f9a9e02e4713404f809e05ba077c5eb0bce3a7a075c5eb0bce38d206bcd5d017238d2027c1b3152e0064027401d803a086a044c5731cd1013e0278f971cb1006601a83f103a200644b9404f86420224054821b009d01560048118809f022402783c901d616942b8895e809f403c1908a9701ae12940a0803507660154029810f04fe03ac2b885a501de07240c186d31b2a013c76040ef8b4a1e9c3bd80ef08ba04e2044c08901d7358472340b593c63a4c2ed8e8e8113166c54b813b011200742d280b30ae202d41e481330f4603ac3b18a9116d102d601a83b3160e0e7a044c13b006a050408b84c10b362a5c008821b0b4a073c123824b011208ac1e483e1061202d404281bf166215c40e587a30f6e169c2d481ef03b9072e3d18763017603041a8845d1ad904ee01a8141022e2a5c1cb8a9f0766072c09d40ef886602ec36a4089843607a429580ee8033022400c8176822f045c08882b7045f264c14a422d822e08c4088422b852a41ea028c0350116021c028839c8453017c2668523168508960a080330bfa2d9a10dc14104a203dc4d2872684330d5c1aa8469185108261908033028208243f480e883d307a454f4211893618ca002c3230009017e27f84cc8093012402f420f88ee09444bf8ae503f1082e2268ff281f311dc31e897f01ee0ba407c4209811a035c00842038646023406b80ce84030cbc1a883a507920e720edc3c91dc5033e19180ce83270c8c0c9417b88ee18f40ac870701ed057622c815c81af05040168b6701860adc029829505ba021200acb150029012619184c70091017e19184c7019d012602f8a070092119c09940839336020c100401d84a218f44bf80d702f60074245814103b5035e128897f003a035a100c0370996183207cc0f9032107fe1e481fd874a2c220e7c141202a2a9202ac321011a050401b899b164e0ecc0e780550142014c024839f021e130429d829500d6070c15986150936186a0fcc25108ee1ed20f9c251154903be0a080ef03e607e41f7848083f305045a180ad165a035a0f8c4c70225001601a8004805315fc0188971078600a408d40f58a721d9c3ae80f481f70e9407d41e9a0760eca0f2c4c7087610f424880370cd204cc1ce416d96ce05b426641e38182031a0ecc71b13d503860708a54818f2b040ad406d818e01b20ebc4d302822cfa0eac0b71a71074e2ba8dd2839b00bc0fa41c7817235720e2cd4d017238920e0c5e50bb238c20dec5e10bca3a220ddce07017234fa0d5c0b91b15068e26380370785068605c8d2e833f38c42ed8e34832b17a42ef8d0a824701e409141698af635720b2cccf017232aa0a4c5e50bbe34220a1c57b1c69048e09185db0bb23a92091cea10bc23a8a086c44b024500ee32f803a818f17ac0a4403b8bd229aa013c1b10635007e01d810d017a096400f802702d2031c19184c9205611640678143013a0e02086c0c70076) (ReplayFast.packedGroup 6 0x10e800843c802f005c0108065008615d42368e248087008412f804300d200847148043002e0084032825f006e011471280711c6a38ac2bf85e7030d01a60448e28808b266c4f083c9074a2c247124043802e0084032825f068e01cc0378079008601147388901018e023c5ba87b1087e01a42a48060808b131c21e8459069e1d8477880451c49010e03e804307ae39dc0fc80a280df005c010825f00ca01bc03f808301260f5c0778e8c81270d343b18e2b0a6e0342041ce790bce39ca03fc07d00860f5c7468e770a723e343b380d880df01cc00b802104be01941a3806f187601fc7428e7703fa278203fc065068e01bc03f8e711d02020c5ba407f868e01bc54e834d1c5a1d840c487971fc501ce00b802104be0194039819f00860f5c7174047808e02d203ec56f02e600dc03e85771c5d01f673c80931d3d01ce039807982a203247384073868e01bc71580430bba38c2021c9d312bd005e0328079002e008412f80f1008601f2038c5731c6901be1e4899b1201005e03e801700de005c039802100fa050c2b08064802f01cc03e802104be01947fd902b08b20f4418e8c3b00e207d4040834300fe1f1c05687610312161c0b586e3002e03140954071a05601c40e081f91c6501c6540807080e7097c010807d015e033471a8e311c521a3401b84c700e615fc2b983a11a96322c1d281e6819b02bc0cf89d301221eac39280c39c62282464540af82a238a203cc02104be0f4461d809100f2322a056c079193d01f60108e2b028a00860b1802100ca0f7403e80ab064602e401780770ade11b46a640ab8aea053a03ec02107ba097c03280b9005e02ac03e80ab064601dc6ae8d4d0ade17a428e40ab83e23542030c6490c26018434e408f8ece1d7428b834a80fb05440648e38804300840b1407188b23fb2037c1f902450086032802107a2097c1ee848d0bbe02e4017806f03f205a40668d5a80df40ac0fa84591366355a01fc5e91b41008604d825f00ca00841ee803f02a2065401b8cdb008a1d744c3807d19c900fe05c848d0bbe3534022803f0eba1d3a022c4c700de0cb201fc4c702a200dc0988e690afe27ec0ff83908043097c0228021091a088403981b702a202e40958d5d007e1a3451640459316097c055804501822eb411089e3033a06b40768e5700e206dc64981b5011e00fc4b78a2d0a2a02ba022c98b13c20ef41d280c11926396c0da80450442294a055c0c102e1028e531851c813f17646b640998ade147203ac5eb0bbe278c03a80031d79024e0c68986811706242f8407d898e01f2044c4c7006e01f62bf83c280f30c54374896280e7131c50382330e0101c62a58b231e35003e007830280d707d4262810d06190196032818e80d33a0c7428c4b0b8606242ac406583c6028a029c5eb0125013e519814a808738a40f88dac806b1d8c4b2401b8036001600c820f000a015c1078098803b10f40ae843a8033006400d8ac1006a389a00cc0350032006c1918053008602a46e78e331916070406f8e25075600743ee817d009d007601a801b0646010c0548c8b0032014c71981c101be38941d58dcf003a06147178259133e1dac3728ee91a95010e02980350036007400c8dcf1c6630ec0e085d9008638bc0fa80cb147238940aa8462808700d400d80190086041c7124053806a00646e7805300e215d40564053806a006c00c8a811c5e010c28e8e24808700d400e8019003601946a58043046900d601a805f0035013e0d88f9e806b00d400e85e504ba006c2648043022603247204035803600740e6801d003209741c1801b064640ac264809908b228d40c980c300a6076c1d9401d803a29ac00e801b1582389c00c806900d600d412c801d009e01c64c48e24809f0e0c027900f00e238d2034c01d00362b04713801907060074027801b00d60744370806904b238d42598071005a3c041e480d5011501c625983f3191501a603586e103a2065c085801907060074027806880d7006400e806b00e209642598121025d01c600d8203094a007400c81211c5d01ae00d801d00320e0c0278e9f079e3c0425282030419007600e80418bca17a4737401d808201ac12e80410fba05f4073801907062d6400e89f1063101a6019814100d2022a020c0410032006c56085e50bd23aac537807900ca041c277405f9582028a020c25d0032039c00d8ac10646010402f8e4b1c9201f40548d4f01c230fa02fc0190aea01043d08ef10f561c94073805f00e6006c4f88167064606c403880891312039401e40899aaa38f43208e6080e3403c02d812b00e232540708bf680e70f64734405f8032017c4c481c480bf00641c1805e8083006c00c80e71582007402080a280e3399464b80730635010605c80d713e2355c0208d5a80d7097401ac7dd03a2006c0198099022e05045cd401d80320e0c00d83230a9201dc2c181d1032e0664370810b0066026400e81411f7208b403582db0372006c19180a9005a05041018127170226041598840803300d400c8e2900e2006c0e680350032039c71485df011228d43d540898e4a177c6a88a0313ca02aa021c32320563fec2648141032611c42338043053101c601a85ed0246006404487dd02fa38a45ac80710341022601a80190bda048c71481731c9e3b7c79b8e551ca602f434686a30056027c0af866c8033))) (q (q (ReplayFast.packedGroup 6 0x94020400d9bfe060400f8d57001a39a201ec5ed064601446fc8181003e01ac04b808b1e1e27ac01e405180f6016402e8075037600dc05985db00a101760c0801f00ba35742cb8e55016e07946db405d8bb607ac04b40599906060400f8c6f001a326a028c08b184d008e0118045806638b2011c01b01ce00cc6fb80231c5d010e02880331b5900d61da8035087e0cbc3ac876f0eae1d8c022809f094a010a022c3b5014a0144015c01d0056011426385e91c5100ae01584c501a500d61da832b006a1d5a02ac0331c610116264804480a300cc111404b9c6a352c61d8e3102fe0032002c0331c49000e0028002808b131c72a4041801a32b201bc1bb130a005a019c0bd04ae017c07380450172028c0bf8033180e353406d806f1aa100ce0228085009600dc2638159008201643b3875d0065012e02280a302fe021402581bf0172301c6ae8d51010e17a46378095075602743b780a107922a7c656404b808a02e4025800101ce007c6ae8d4d0bd2020a025c045017202146ae804f00d2025411b821504823cdc6ad815900c612943508090808b006c55b401180020c8c0468079002100be02a8060804706044e28fe30ec214643d8400d8bb6003200cc0651ef9003e0108bb8801b0c4404b400180023fbc22786c108750006227800f1fde044c000836901d100067f7811309fe113c2a68ac11ff2003400c84590002197c1198067014e0ecc0738023008a38a471380ab005d011656080e7003200042f480b90136361c6bf80ab1965008e08980010cbe00640338fef046613fc56080a7076606ec0b28023017202ac69e4023803206ec56080ab1c090066000865f089e011408980190a3e014200cc36d00b90006000844f001f147c00c400180fe01b4000854d089e2b0470b8d4901ba044c21c800f1872129422c8467191237340258e2100ba06ec0558165004601f46d5407f80da113c7fd851f0032075412c406d889e01b47fd801f002901b659780af015a01b406f8c1300fe317c0798c5280db02b41b8806c815f02b406f8c24815b039c71a817f014501967878096800f001c03240a9800e1582052c00701e9028e00381748143001c809409f800e0e2a04ec007035d026e00385848133001c3d54097800e1e8204ac0071dbd024e003866a8123001c338408f9c1a02e46a34087810e0272044c0a9010f0c8c0814069800e2a6a02cc0070a7100e62628039061a1b34094844b025a0162029c57d00a601a2041c0070a39008600f80e6802f384405c8d48800f020c00b8007003e074a00bcb590ade008400b81a313b5005e05b8016804300840ce40838036020c55a856f03aa068c6d340838aea37ea037c08307ba01bc04385610172097402d8cac810f038c04180b902f2301a037c08500dd020e0418085803e038a041c57b038d01fe0c0817f18b901f62ba8a4080eb06c403a4033887a10ec22c843f04010046019801080f30c8c054802d0282260423884670386028408040338066033c0a084bd0416070c05281008047016c01980cf0282008c4c08467012901de28f847702b207ec0eb4075875e0212039cc9b0bb63262004c0090422115a038cac1021d01be2f481c680db314c05c8c1280cb019429c406b9c86176c71f4069864601da032c0990319018e23b863880b31604500850903c1015e2328b4f052d013e0cf85e90bbe39b2026c04114d5006e00d8002803300640014047864615fc03b8047040e14ac1dc81f6808f112c19e81f6808b0c8c07e403f8af61582017ccdd17fa012c67140218176005e2b98d5c8007039c0018cd902c6000e001802100ca005c0268e2508da38a200bc0030042040c0328017005e38940058c8b076a00fc03880890e3e05ec535403f82a2089a017ce25001638bc64583d7076a2c22010c03f004217a40818017008a02f405c802f0426096452680471caa013c64d404783ea03e45334045804217a42f28103002e00bc04b804501f239ba022c3230b02422201fc00300b1008608180650006005c01f8021017213f46a84021804202f412c8a4d1c720f447a38c8c807f00bc04b8017017202f40328003020601640058a451aae344463787d5098e40b419b40218aea38e2001c00300423362001c03f008a008400b806500ae036c03180030196011a02bc03f008a008400b806501b6015c031ca4d01be38a40cf902b08b21f1c3b08f0f0185015e06d8e2b010e38a2023c0eb1c5500fe12c80450042005c01f80b701be35ac0bd809e8007011c001806c808b0114010806500ae018c02685611c51018e048804d1c520f4409b8f05075e327202bc01701b60112026c5751c5101160108226807f0874010c017001a008401f8063008a0c0c0ca8149009a07d426480538d5e04d2026c195029201ac02b4045802e00fc0108053008a29341c187a90099018e01f8021002e018c2ef80df19cd018e022803f002e00840298a4d134e013606f81a50f423c3c0264053807e018a026c75b02cd00fe03280450042005c02685e50bbe02f412c80df017200fc81584771b3d01362ba9016808b005c006825d0162026a010c98b0042019406080450aea166c05c90170bd201d40658d96808b019401080c107060d1c0ef853d07a20e0c05f8091202e085c0da81b71462094402940218a7a005c06080db0099005e010801719b1) (ReplayFast.packedGroup 4 0x24001801f000a00446468e3f1c86009c71c40118012000c038801f000a00d4648807312cd00260388001006600140114003800a000c00380090002023c6e289ef0022000c6e28005190627bc0048001011e004c18d8016802700140018dc513de0024000808f002638042ec80191a71004e00480070102004a008c1bb006e03ec4b94009800a00cc0018e030006321401a818a800b003403d800500e200240448007003a004400a801f009a020a004c02d0006001c00d838302ae25cc0238971005212941d28207087e00243508031011e00dc001802f00660cbc70140318036001c014802d008e022400ec033003900be2ed87591e6e1a34049401b80f6006a009c001000e014c02b8012803b373c7188d4b027e389200dc007011201dc23b851f03ea3d042b18609007a2d32003c007001b00cc00d8df6800f00340388033008a00e47128dcf008238a4018801f1c6a15446a586011c6228e4003801d005e00ea022c00d0066373c00f800106e2012a020c071006638bc1d483cf161100f6298864f20c100e603880258066008e712800f806a322a006c07101ce0114011801b001a00140008054801b003401e800f1bf2059401280170bb604c2012c025037602a42ef8df6804b17b401c400f830200940108ceb001e0f5c33140258bb6)) (q (ReplayFast.packedGroup 2 0x3f6c0198c3b0016000e001800d00e2008400480331c6a00fc714400980660034010804f0002000c0388e2902c23892002c033044e039c0d88033000a021c645400581e200cc006802101ce012c00180710002389404181610055000e001803319b1000e07380430012000c00f800500b600cc02540058092) (ReplayFast.packedGroup 1 0x10300e20034010800700060014026804f000200a40124005800a01c407380330012003c71280011c6200646a54009801a039c00280990e4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28276 : (runProg 6 (evenMask 217) (s28276,get4 s28276 0) p28276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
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
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h67 h74 h75 h82 h85 h89 h100 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28276 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1241 96),Z5323,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2028,Z6744,Z2028,Z2028⟩,⟨(R Z2971 u50 50),(R (R Z7576 u21 21) u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z341,Z4242,Z341,Z341⟩,⟨Z1473,Z5604,Z1473,Z1473⟩,⟨Z2236,(R Z6956 u82 82),Z2236,Z2236⟩,⟨Z3151,(R Z7705 u89 89),Z3151,Z3151⟩⟩,⟨⟨(R u9 Z631 9),Z4512,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1645 96),Z5956,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z7159,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3439⟩,⟨⟨Z993,Z4953,Z993,Z993⟩,⟨(R u100 Z1870 100),(R Z6377 u82 82),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2724 113),(R Z7262 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4034,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1316,Z5435,Z1316,Z1316⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z6803 u82 82),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3005,Z7622,Z3005,Z3005⟩⟩,⟨⟨Z383,Z4306,Z383,Z383⟩,⟨(R u32 Z1521 32),Z5727,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z6989 u89 89),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3211,(R Z7730 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z694,Z4610,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6062,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),(R Z7200 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3493⟩,⟨⟨(R Z1037 u82 82),Z5093,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1922,(R (R Z6464 u21 21) u85 85),Z1922,Z1922⟩,⟨Z2797,(R Z7291 u74 74),Z2797,Z2797⟩,Z3765⟩⟩,⟨⟨⟨Z263,Z4102,Z263,Z263⟩,⟨Z1375,Z5463,Z1375,Z1375⟩,⟨Z2144,(R (R Z6821 u21 21) u85 85),Z2144,Z2144⟩,⟨Z3067,(R (R Z7650 u21 21) u85 85),Z3067,Z3067⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4370,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1559 96),Z5803,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2336,Z7081,Z2336,Z2336⟩,⟨Z3264,Z7830,Z3264,Z3264⟩⟩,⟨⟨(R u75 Z761 75),Z4678,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1757,Z6132,Z1757,Z1757⟩,⟨(R u113 Z2516 113),(R Z7220 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3595⟩,⟨⟨Z1154,Z5176,Z1154,Z1154⟩,⟨(R (R Z1971 u110 110) u118 118),Z6560,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2840,Z7464,Z2840,Z2840⟩,Z3828⟩⟩,⟨⟨⟨Z292,Z4178,Z292,Z292⟩,⟨(R u32 Z1425 32),Z5505,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2214 u11 11),Z6886,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3106,(R (R Z7675 u21 21) u85 85),Z3106,Z3106⟩⟩,⟨⟨Z565,Z4442,Z565,Z565⟩,⟨(R u96 Z1602 96),Z5848,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3341⟩,⟨⟨Z894,Z4757,Z894,Z894⟩,⟨(R u100 Z1851 100),(R Z6209 u74 74),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2669,(R (R Z7239 u74 74) u89 89),Z2669,Z2669⟩,Z3642⟩,⟨⟨Z1201,Z5263,Z1201,Z1201⟩,⟨Z2007,Z6660,Z2007,Z2007⟩,⟨(R u49 Z2904 49),(R (R Z7520 u82 82) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3982,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u96 Z1247 96),Z5399,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2986,(R Z7582 u89 89),Z2986,Z2986⟩⟩,⟨⟨(R Z349 u67 67),Z4258,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1488 u21 21),Z5634,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2249 48),Z6970,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3156 u121 121),(R Z7711 u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z648,Z4530,Z648,Z648⟩,⟨(R u96 Z1649 96),Z5980,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z7170,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3455⟩,⟨⟨Z1005,Z5008,Z1005,Z1005⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6396 u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u54 Z2743 54),(R Z7269 u74 74),(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3735⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4050,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1333,Z5439,Z1333,Z1333⟩,⟨(R u9 Z2087 9),(R Z6807 u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3023 u51 51),(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z391,Z4320,Z391,Z391⟩,⟨(R u32 Z1531 32),Z5734,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,(R (R Z7039 u74 74) u82 82),Z2304,Z2304⟩,⟨Z3234,Z7792,Z3234,Z3234⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4626,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u36 36),Z6074,(R (R (R Z1734 u2 2) u33 33) u36 36),(R (R (R Z1734 u2 2) u33 33) u36 36)⟩,⟨(R u112 Z2476 112),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3500⟩,⟨⟨(R Z1041 u82 82),Z5116,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u54 Z1930 54),(R (R Z6484 u21 21) u85 85),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2813 u51 51),Z7421,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3773⟩⟩,⟨⟨⟨Z276,Z4118,Z276,Z276⟩,⟨(R u75 Z1396 75),Z5478,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2159,(R (R Z6826 u21 21) u85 85),Z2159,Z2159⟩,⟨Z3080,(R (R Z7654 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z472,Z4390,Z472,Z472⟩,⟨Z1572,Z5811,Z1572,Z1572⟩,⟨Z2340,(R Z7087 u82 82),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7838,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u75 Z768 75),Z4694,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u51 51),Z6156,(R (R (R Z1786 u33 33) u36 36) u51 51),(R (R (R Z1786 u33 33) u36 36) u51 51)⟩,⟨(R u113 Z2550 113),(R Z7226 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3615⟩,⟨⟨(R Z1172 u21 21),Z5185,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1977,Z6580,Z1977,Z1977⟩,⟨Z2872,(R Z7497 u82 82),Z2872,Z2872⟩,Z3832⟩⟩,⟨⟨⟨Z296,Z4194,Z296,Z296⟩,⟨(R u32 Z1432 32),Z5537,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2224 75),Z6897,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3121,(R (R Z7684 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z591,Z4458,Z591,Z591⟩,⟨(R u96 Z1606 96),Z5859,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R (R Z7116 u21 21) u85 85),Z2401,Z2401⟩,Z3380⟩,⟨⟨Z936,Z4779,Z936,Z936⟩,⟨(R u100 Z1856 100),(R Z6228 u74 74),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2673 100),(R (R Z7244 u74 74) u89 89),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3651⟩,⟨⟨(R u32 Z1210 32),Z5267,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2015,Z6672,Z2015,Z2015⟩,⟨(R u49 Z2911 49),(R Z7536 u82 82),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3998,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u9 Z1260 9),Z5418,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2058 112),(R Z6762 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2992,(R Z7587 u89 89),Z2992,Z2992⟩⟩,⟨⟨Z366,Z4270,Z366,Z366⟩,⟨Z1508,Z5652,Z1508,Z1508⟩,⟨(R u112 Z2269 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u54 Z3166 54),(R Z7716 u89 89),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R Z666 u73 73),Z4542,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1653 96),Z6024,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3462⟩,⟨⟨Z1021,Z5056,Z1021,Z1021⟩,⟨Z1901,Z6428,Z1901,Z1901⟩,⟨(R u54 Z2750 54),(R Z7274 u74 74),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4070,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5446,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u9 Z2102 9),Z6812,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3044,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z403,Z4338,Z403,Z403⟩,⟨(R u32 Z1535 32),Z5746,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,(R Z7043 u74 74),Z2313,Z2313⟩,⟨Z3249,Z7806,Z3249,Z3249⟩⟩,⟨⟨Z738,Z4646,Z738,Z738⟩,⟨(R u100 Z1749 100),Z6100,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u112 Z2484 112),(R (R Z7208 u74 74) u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3510⟩,⟨⟨(R u54 Z1114 54),Z5144,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u54 Z1936 54),(R Z6504 u89 89),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2827,(R (R Z7425 u21 21) u85 85),Z2827,Z2827⟩,Z3799⟩⟩,⟨⟨⟨Z283,Z4134,Z283,Z283⟩,⟨(R u75 Z1406 75),Z5486,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2183 u110 110),(R Z6836 u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3093,(R (R Z7664 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u75 Z545 75),Z4406,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1576 32),Z5816,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2344 u110 110),Z7098,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4710,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6180 u74 74) u82 82),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2628,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2628,Z2628⟩,Z3619⟩,⟨⟨Z1193,Z5209,Z1193,Z1193⟩,⟨Z1990,Z6616,Z1990,Z1990⟩,⟨(R Z2888 u118 118),(R (R (R Z7503 u21 21) u82 82) u85 85),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3852⟩⟩,⟨⟨⟨Z300,Z4210,Z300,Z300⟩,⟨(R u96 Z1446 96),Z5562,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2228 75),(R (R Z6906 u74 74) u89 89),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3131,(R Z7689 u89 89),Z3131,Z3131⟩⟩,⟨⟨Z618,Z4482,Z618,Z618⟩,⟨(R u32 Z1628 32),Z5870,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),(R Z7122 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3395⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4854,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1860 100),(R Z6308 u89 89),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u54 (R u49 Z2682 49) 54),(R Z7248 u74 74),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3668⟩,⟨⟨(R u32 Z1218 32),Z5303,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,Z6704,Z2019,Z2019⟩,⟨Z2952,(R Z7554 u82 82),Z2952,Z2952⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z179,Z4018,Z179,Z179⟩,⟨Z1307,Z5430,Z1307,Z1307⟩,⟨(R u112 (R u100 Z2067 100) 112),(R (R Z6795 u82 82) u89 89),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨(R Z2996 u121 121),Z7615,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z378,Z4290,Z378,Z378⟩,⟨(R (R Z1517 u85 85) u89 89),Z5707,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R (R Z6979 u21 21) u85 85),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7721 u89 89),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z671,Z4594,Z671,Z671⟩,⟨(R u96 Z1657 96),Z6044,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2459 48),(R Z7195 u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3467⟩,⟨⟨Z1025,Z5071,Z1025,Z1025⟩,⟨Z1912,(R (R (R Z6451 u21 21) u85 85) u89 89),Z1912,Z1912⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7280 u74 74),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3761⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4086,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1362,Z5459,Z1362,Z1362⟩,⟨(R (R Z2133 u73 73) u121 121),Z6817,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7644 u21 21) u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4354,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1549 96),Z5794,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,(R (R Z7070 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3258,Z7821,Z3258,Z3258⟩⟩,⟨⟨(R Z746 u11 11),Z4662,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u100 Z1753 100),(R (R Z6123 u21 21) u85 85),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3564⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5158,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1951,Z6540,Z1951,Z1951⟩,⟨(R Z2835 u115 115),(R Z7434 u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3821⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,⟨(R u32 Z1418 32),Z5501,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,Z6870,Z2189,Z2189⟩,⟨Z3101,(R (R Z7669 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4422,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1582 32),Z5833,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4722,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 Z1846 100),(R (R Z6192 u74 74) u89 89),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z7235 u21 21) u74 74) u85 85),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3635⟩,⟨⟨(R Z1197 u85 85),Z5230,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1998,Z6632,Z1998,Z1998⟩,⟨(R u49 Z2895 49),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3859⟩⟩,⟨⟨⟨Z320,Z4226,Z320,Z320⟩,⟨(R u96 Z1456 96),Z5582,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,(R (R Z6934 u21 21) u85 85),Z2232,Z2232⟩,⟨Z3139,(R Z7696 u89 89),Z3139,Z3139⟩⟩,⟨⟨(R u9 Z624 9),Z4498,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1634 32),Z5922,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2409 48),Z7141,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3433⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4910,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u100 Z1866 100),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2693 49),(R Z7256 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3684⟩,⟨⟨(R u96 Z1232 96),Z5309,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2024,(R Z6734 u82 82),Z2024,Z2024⟩,⟨Z2965,(R (R Z7568 u21 21) u85 85),Z2965,Z2965⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1242 96),Z5368,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2029,(R (R Z6750 u74 74) u82 82),Z2029,Z2029⟩,⟨Z2983,(R Z7578 u89 89),Z2983,Z2983⟩⟩,⟨⟨Z346,Z4246,Z346,Z346⟩,⟨Z1476,Z5606,Z1476,Z1476⟩,⟨Z2242,(R (R Z6959 u21 21) u85 85),Z2242,Z2242⟩,⟨(R Z3152 u121 121),(R Z7706 u89 89),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z634,Z4518,Z634,Z634⟩,⟨(R u96 Z1646 96),Z5960,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z7160,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3451⟩,⟨⟨Z999,Z4957,Z999,Z999⟩,⟨Z1871,(R Z6380 u82 82),Z1871,Z1871⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7263 u74 74),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3719⟩⟩,⟨⟨⟨Z184,Z4038,Z184,Z184⟩,⟨Z1317,Z5436,Z1317,Z1317⟩,⟨(R u112 Z2076 112),(R Z6804 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,Z7627,Z3006,Z3006⟩⟩,⟨⟨Z385,Z4310,Z385,Z385⟩,⟨(R u32 Z1522 32),Z5728,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z7023,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3222,(R Z7731 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z695,Z4614,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6064,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2473 112),(R Z7201 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3495⟩,⟨⟨(R Z1038 u82 82),Z5101,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1923,(R (R Z6468 u21 21) u85 85),Z1923,Z1923⟩,⟨Z2807,(R (R (R Z7399 u21 21) u82 82) u85 85),Z2807,Z2807⟩,Z3767⟩⟩,⟨⟨⟨Z267,Z4106,Z267,Z267⟩,⟨Z1378,Z5473,Z1378,Z1378⟩,⟨Z2145,(R (R Z6822 u21 21) u85 85),Z2145,Z2145⟩,⟨Z3075,(R (R Z7651 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R (R u9 Z429 9) u11 11),Z4374,(R (R u9 Z429 9) u11 11),(R (R u9 Z429 9) u11 11)⟩,⟨(R u96 Z1560 96),Z5805,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2337,(R Z7082 u82 82),Z2337,Z2337⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7831,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 Z762 75),Z4682,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1758,Z6136,Z1758,Z1758⟩,⟨(R u113 Z2517 113),(R Z7221 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩,⟨⟨Z1158,Z5178,Z1158,Z1158⟩,⟨(R Z1972 u110 110),Z6564,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u54 Z2841 54),Z7488,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3829⟩⟩,⟨⟨⟨Z293,Z4182,Z293,Z293⟩,⟨(R u32 Z1426 32),Z5506,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,Z6888,Z2217,Z2217⟩,⟨Z3108,(R (R Z7676 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R Z586 u11 11),Z4446,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u96 Z1603 96),Z5849,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3351⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4761,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1852 100),(R Z6212 u74 74),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2670 100),(R (R Z7240 u74 74) u89 89),(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3644⟩,⟨⟨(R u32 Z1203 32),Z5264,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2009,Z6664,Z2009,Z2009⟩,⟨(R u49 Z2907 49),(R Z7524 u82 82),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3986,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1250,Z5412,Z1250,Z1250⟩,⟨(R u48 Z2039 48),(R Z6757 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,(R Z7584 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R Z352 u67 67),Z4260,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1489,Z5636,Z1489,Z1489⟩,⟨(R u48 Z2254 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3157 u121 121),(R Z7712 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z654,Z4534,Z654,Z654⟩,⟨(R u96 Z1650 96),(R (R Z5984 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z7171,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3456⟩,⟨⟨Z1010,Z5025,Z1010,Z1010⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6400 u82 82),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u54 Z2744 54),(R Z7270 u74 74),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3737⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4058,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5440,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u9 Z2093 9),Z6809,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3031,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3031,Z3031⟩⟩,⟨⟨Z392,Z4322,Z392,Z392⟩,⟨(R u32 Z1532 32),Z5743,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,(R Z7040 u74 74),Z2305,Z2305⟩,⟨Z3235,Z7796,Z3235,Z3235⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4630,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u36 36) u50 50),Z6076,(R (R (R (R Z1735 u2 2) u33 33) u36 36) u50 50),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z7205 u74 74) u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3501⟩,⟨⟨Z1095,Z5122,Z1095,Z1095⟩,⟨Z1931,(R (R Z6488 u21 21) u85 85),Z1931,Z1931⟩,⟨Z2821,Z7422,Z2821,Z2821⟩,Z3774⟩⟩,⟨⟨⟨Z277,Z4122,Z277,Z277⟩,⟨(R u75 Z1403 75),Z5479,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2164,(R Z6831 u89 89),Z2164,Z2164⟩,⟨Z3081,(R (R Z7656 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z475,Z4394,Z475,Z475⟩,⟨(R u32 Z1573 32),Z5812,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2341,(R Z7089 u82 82),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7851,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z774,Z4698,Z774,Z774⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),Z6159,(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3616⟩,⟨⟨Z1180,Z5186,Z1180,Z1180⟩,⟨Z1980,Z6588,Z1980,Z1980⟩,⟨Z2876,(R Z7498 u82 82),Z2876,Z2876⟩,Z3842⟩⟩,⟨⟨⟨Z297,Z4198,Z297,Z297⟩,⟨(R u96 Z1440 96),Z5538,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2225 75),Z6899,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3126,(R (R Z7685 u21 21) u85 85),Z3126,Z3126⟩⟩,⟨⟨(R u75 Z600 75),Z4462,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1607 96),Z5864,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3392⟩,⟨⟨Z941,Z4800,Z941,Z941⟩,⟨(R u100 Z1857 100),(R Z6232 u74 74),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2674 100),(R (R Z7245 u74 74) u89 89),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3661⟩,⟨⟨(R u32 Z1212 32),Z5281,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,Z6692,Z2016,Z2016⟩,⟨(R u49 Z2913 49),(R Z7546 u82 82),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨Z141,Z4002,Z141,Z141⟩,⟨(R u9 Z1264 9),Z5422,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z6763 u74 74),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R Z2993 u121 121),Z7590,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z374,Z4278,Z374,Z374⟩,⟨(R (R Z1513 u85 85) u89 89),Z5658,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R Z6975 u21 21) u85 85),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨(R u54 Z3176 54),(R Z7717 u89 89),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R Z667 u73 73),Z4546,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1654 96),Z6032,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2453,(R Z7192 u74 74),Z2453,Z2453⟩,Z3463⟩,⟨⟨Z1022,Z5060,Z1022,Z1022⟩,⟨Z1906,Z6448,Z1906,Z1906⟩,⟨(R u54 Z2754 54),(R Z7275 u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4074,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5453,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R Z2104 u33 33),Z6814,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z404,Z4342,Z404,Z404⟩,⟨(R u96 Z1546 96),Z5748,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,(R Z7047 u74 74),Z2315,Z2315⟩,⟨Z3251,Z7813,Z3251,Z3251⟩⟩,⟨⟨Z739,Z4650,Z739,Z739⟩,⟨(R u100 Z1750 100),(R Z6104 u74 74),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u112 Z2485 112),(R (R Z7209 u74 74) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3514⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5145,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u54 Z1941 54),(R Z6509 u89 89),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2828,(R (R Z7426 u21 21) u85 85),Z2828,Z2828⟩,Z3810⟩⟩,⟨⟨⟨Z284,Z4138,Z284,Z284⟩,⟨(R Z1408 u89 89),Z5487,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6838 u89 89),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3094,(R (R Z7665 u21 21) u85 85),Z3094,Z3094⟩⟩,⟨⟨(R u75 Z548 75),Z4410,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1578 32),Z5819,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2345 u110 110),Z7099,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3322⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4714,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1796 100),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2646,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2646,Z2646⟩,Z3620⟩,⟨⟨Z1194,Z5211,Z1194,Z1194⟩,⟨Z1991,Z6620,Z1991,Z1991⟩,⟨(R Z2890 u118 118),(R (R (R Z7504 u21 21) u82 82) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3854⟩⟩,⟨⟨⟨Z308,Z4212,Z308,Z308⟩,⟨(R u96 Z1450 96),Z5563,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,(R Z6910 u74 74),Z2229,Z2229⟩,⟨Z3133,(R Z7690 u89 89),Z3133,Z3133⟩⟩,⟨⟨(R u9 Z619 9),Z4486,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1629 32),Z5871,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),(R Z7124 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3397⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4872,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1863 100),Z6320,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u54 (R u49 Z2686 49) 54),(R Z7249 u74 74),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3670⟩,⟨⟨(R u32 Z1219 32),Z5304,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,Z6708,Z2021,Z2021⟩,⟨Z2958,(R Z7555 u82 82),Z2958,Z2958⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u100 Z180 100),Z4022,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1309,Z5431,Z1309,Z1309⟩,⟨(R u112 Z2070 112),(R Z6799 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2997 u121 121),Z7619,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z379,Z4294,Z379,Z379⟩,⟨(R (R Z1518 u85 85) u89 89),Z5720,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3206 u118 118),(R Z7727 u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z676,Z4598,Z676,Z676⟩,⟨(R u96 Z1658 96),(R Z6046 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2460 48),(R Z7196 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3488⟩,⟨⟨Z1034,Z5072,Z1034,Z1034⟩,⟨Z1918,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1918,Z1918⟩,⟨Z2787,(R Z7287 u74 74),Z2787,Z2787⟩,Z3762⟩⟩,⟨⟨⟨Z247,Z4090,Z247,Z247⟩,⟨Z1369,Z5460,Z1369,Z1369⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3052,(R (R Z7645 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4358,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1556 96),Z5798,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,Z7073,Z2333,Z2333⟩,⟨Z3260,Z7822,Z3260,Z3260⟩⟩,⟨⟨(R Z747 u11 11),Z4666,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u100 Z1754 100),(R (R Z6124 u21 21) u85 85),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2507 113),(R Z7217 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5161,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1954,Z6544,Z1954,Z1954⟩,⟨(R Z2836 u115 115),(R Z7436 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3823⟩⟩,⟨⟨⟨Z289,Z4162,Z289,Z289⟩,⟨(R u32 Z1419 32),Z5502,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2192,Z6872,Z2192,Z2192⟩,⟨Z3103,(R (R Z7670 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4426,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1599 96),Z5835,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3335⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4726,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1847 100),(R Z6196 u74 74),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z7236 u21 21) u74 74) u85 85),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3637⟩,⟨⟨(R Z1198 u85 85),Z5236,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2001,Z6640,Z2001,Z2001⟩,⟨(R u49 Z2898 49),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3860⟩⟩,⟨⟨⟨Z334,Z4230,Z334,Z334⟩,⟨(R u96 Z1457 96),Z5585,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2233 75),(R Z6946 u82 82),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3141,(R Z7697 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R u9 Z625 9),Z4502,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1642 32),Z5930,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z7145,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3434⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4916,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u100 Z1867 100),(R Z6362 u82 82),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2698 49),(R Z7257 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3703⟩,⟨⟨(R u96 Z1235 96),Z5312,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2025,Z6735,Z2025,Z2025⟩,⟨(R Z2967 u50 50),(R (R Z7570 u21 21) u85 85),(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3974,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1244 96),Z5386,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,(R Z6751 u74 74),Z2030,Z2030⟩,⟨Z2984,(R Z7579 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R Z347 u67 67),Z4250,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1482,Z5618,Z1482,Z1482⟩,⟨(R u48 Z2243 48),(R Z6960 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3153 u121 121),(R Z7708 u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u9 Z637 9),Z4522,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1647 96),(R Z5964 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z7167,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3452⟩,⟨⟨Z1001,Z4959,Z1001,Z1001⟩,⟨Z1873,(R Z6388 u82 82),Z1873,Z1873⟩,⟨(R u54 Z2736 54),(R Z7265 u74 74),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3722⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4042,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1325,Z5437,Z1325,Z1325⟩,⟨Z2083,(R Z6805 u82 82),Z2083,Z2083⟩,⟨Z3009,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3009,Z3009⟩⟩,⟨⟨Z386,Z4314,Z386,Z386⟩,⟨(R u32 Z1523 32),Z5731,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z7025,Z2295,Z2295⟩,⟨Z3229,(R Z7732 u89 89),Z3229,Z3229⟩⟩,⟨⟨Z697,Z4618,Z697,Z697⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R (R Z7202 u74 74) u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3496⟩,⟨⟨(R Z1039 u82 82),Z5103,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1924,(R (R Z6472 u21 21) u85 85),Z1924,Z1924⟩,⟨(R Z2808 u51 51),(R (R Z7400 u82 82) u89 89),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4110,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1383 u11 11),Z5476,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2146,(R (R Z6823 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3077,(R (R Z7652 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R u9 Z462 9),Z4378,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u96 Z1561 96),Z5807,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7832,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 Z763 75),Z4686,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1763,Z6148,Z1763,Z1763⟩,⟨(R u113 Z2520 113),(R Z7223 u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3613⟩,⟨⟨Z1165,Z5183,Z1165,Z1165⟩,⟨(R (R Z1974 u110 110) u118 118),Z6568,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u54 Z2844 54),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z3830⟩⟩,⟨⟨⟨Z294,Z4186,Z294,Z294⟩,⟨(R u32 Z1430 32),Z5508,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2218,(R (R Z6889 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3109,(R (R Z7682 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R Z588 u11 11),Z4450,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1604 96),Z5852,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3372⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4763,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1853 100),(R Z6220 u74 74),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2671 100),(R (R Z7241 u74 74) u89 89),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3645⟩,⟨⟨(R u32 Z1206 32),Z5265,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2013,Z6665,Z2013,Z2013⟩,⟨(R u49 Z2908 49),(R Z7528 u82 82),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1255,Z5413,Z1255,Z1255⟩,⟨(R u48 Z2044 48),(R Z6758 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2989,(R Z7585 u89 89),Z2989,Z2989⟩⟩,⟨⟨Z353,Z4262,Z353,Z353⟩,⟨(R Z1490 u21 21),Z5648,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2255 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u54 Z3163 54),(R Z7714 u89 89),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z660,Z4536,Z660,Z660⟩,⟨(R u96 Z1651 96),Z6000,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R (R Z7188 u74 74) u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3458⟩,⟨⟨Z1014,Z5027,Z1014,Z1014⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6402 u21 21) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u54 Z2748 54),(R Z7271 u74 74),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4062,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5441,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u9 Z2096 9),Z6810,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3032,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z395,Z4326,Z395,Z395⟩,⟨(R u32 Z1533 32),Z5744,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2311,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2311,Z2311⟩,⟨Z3236,Z7799,Z3236,Z3236⟩⟩,⟨⟨(R Z721 u110 110),Z4634,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u36 36) u50 50),Z6080,(R (R (R (R Z1736 u2 2) u33 33) u36 36) u50 50),(R (R (R (R Z1736 u2 2) u33 33) u36 36) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z7206 u74 74) u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3505⟩,⟨⟨Z1112,Z5140,Z1112,Z1112⟩,⟨(R u54 Z1932 54),(R (R Z6492 u21 21) u85 85),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2822,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2822,Z2822⟩,Z3793⟩⟩,⟨⟨⟨Z281,Z4126,Z281,Z281⟩,⟨Z1404,Z5480,Z1404,Z1404⟩,⟨Z2165,(R Z6832 u89 89),Z2165,Z2165⟩,⟨Z3082,(R (R Z7660 u21 21) u85 85),Z3082,Z3082⟩⟩,⟨⟨Z478,Z4398,Z478,Z478⟩,⟨(R u32 Z1574 32),Z5813,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2342 u110 110),(R Z7091 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7852,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z777,Z4702,Z777,Z777⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),Z6160,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51)⟩,⟨(R u113 Z2556 113),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3617⟩,⟨⟨Z1184,Z5189,Z1184,Z1184⟩,⟨Z1984,Z6604,Z1984,Z1984⟩,⟨Z2885,(R Z7500 u82 82),Z2885,Z2885⟩,Z3847⟩⟩,⟨⟨⟨Z298,Z4202,Z298,Z298⟩,⟨(R u96 Z1444 96),Z5541,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,(R (R Z6903 u74 74) u82 82),Z2226,Z2226⟩,⟨Z3127,(R (R Z7686 u21 21) u85 85),Z3127,Z3127⟩⟩,⟨⟨(R u75 Z601 75),Z4466,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1608 96),Z5865,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R Z7119 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3393⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4804,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u100 Z1858 100),(R (R Z6302 u21 21) u85 85),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2676 u115 115),(R (R Z7246 u74 74) u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3663⟩,⟨⟨(R u32 Z1215 32),Z5283,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2017,Z6696,Z2017,Z2017⟩,⟨Z2946,(R Z7549 u82 82),Z2946,Z2946⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z158,Z4006,Z158,Z158⟩,⟨(R u9 Z1266 9),Z5423,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2064 112),(R Z6793 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2994 u121 121),Z7594,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z375,Z4282,Z375,Z375⟩,⟨(R (R Z1514 u85 85) u89 89),Z5679,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,(R Z7719 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R Z669 u73 73),Z4550,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1655 96),(R Z6035 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),(R Z7193 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3464⟩,⟨⟨Z1023,Z5062,Z1023,Z1023⟩,⟨Z1907,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1907,Z1907⟩,⟨(R u54 (R Z2756 u50 50) 54),(R Z7276 u74 74),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4078,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5455,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2110,Z6815,Z2110,Z2110⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7642 u21 21) u85 85) u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z405,Z4346,Z405,Z405⟩,⟨(R u96 Z1547 96),Z5749,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2318,(R Z7049 u74 74),Z2318,Z2318⟩,⟨Z3252,Z7814,Z3252,Z3252⟩⟩,⟨⟨Z740,Z4654,Z740,Z740⟩,⟨(R u100 Z1751 100),(R Z6115 u82 82),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z7211 u74 74) u82 82),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3515⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5146,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1943 54),(R Z6524 u89 89),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2833,(R (R Z7427 u21 21) u85 85),Z2833,Z2833⟩,Z3813⟩⟩,⟨⟨⟨Z286,Z4146,Z286,Z286⟩,⟨Z1413,Z5490,Z1413,Z1413⟩,⟨(R (R Z2185 u74 74) u110 110),Z6852,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3099,(R (R Z7666 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R u75 Z557 75),Z4414,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1580 32),Z5828,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z7101,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3326⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4718,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z6186 u21 21) u74 74) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,Z3632⟩,⟨⟨(R Z1195 u85 85),Z5213,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1993,Z6624,Z1993,Z1993⟩,⟨Z2891,(R (R (R Z7505 u21 21) u82 82) u85 85),Z2891,Z2891⟩,Z3856⟩⟩,⟨⟨⟨Z309,Z4218,Z309,Z309⟩,⟨(R u96 Z1451 96),Z5564,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2230 75),(R Z6914 u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3134,(R Z7691 u89 89),Z3134,Z3134⟩⟩,⟨⟨Z621,Z4490,Z621,Z621⟩,⟨(R u32 Z1631 32),Z5872,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2407 48),(R Z7125 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3399⟩,⟨⟨Z967,Z4874,Z967,Z967⟩,⟨(R u100 Z1864 100),Z6336,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7250 u74 74),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3671⟩,⟨⟨(R u32 Z1221 32),Z5305,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2022,Z6712,Z2022,Z2022⟩,⟨Z2959,(R Z7561 u82 82),Z2959,Z2959⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨Z181,Z4026,Z181,Z181⟩,⟨Z1312,Z5432,Z1312,Z1312⟩,⟨(R u112 Z2071 112),(R Z6800 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,Z7620,Z2999,Z2999⟩⟩,⟨⟨Z380,Z4298,Z380,Z380⟩,⟨Z1519,Z5721,Z1519,Z1519⟩,⟨(R u112 Z2281 112),(R Z6985 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7728 u89 89),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z678,Z4602,Z678,Z678⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6048 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2462 48),(R Z7198 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3489⟩,⟨⟨Z1035,Z5089,Z1035,Z1035⟩,⟨Z1919,(R (R Z6456 u21 21) u85 85),Z1919,Z1919⟩,⟨Z2795,(R Z7288 u74 74),Z2795,Z2795⟩,Z3763⟩⟩,⟨⟨⟨Z261,Z4094,Z261,Z261⟩,⟨Z1371,Z5461,Z1371,Z1371⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z6819 u21 21) u85 85),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3054,(R (R Z7646 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4362,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1557 96),Z5799,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,Z7074,Z2334,Z2334⟩,⟨Z3261,Z7827,Z3261,Z3261⟩⟩,⟨⟨Z748,Z4670,Z748,Z748⟩,⟨Z1755,(R Z6127 u89 89),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z7218 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5163,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1957,Z6548,Z1957,Z1957⟩,⟨(R Z2838 u115 115),(R Z7443 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3824⟩⟩,⟨⟨⟨Z290,Z4166,Z290,Z290⟩,⟨(R u32 Z1420 32),Z5503,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z6873,Z2203,Z2203⟩,⟨Z3104,(R (R Z7671 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4434,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1600 96),Z5836,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3337⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4730,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1848 100),(R Z6204 u74 74),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,(R (R (R Z7237 u21 21) u74 74) u85 85),Z2665,Z2665⟩,Z3639⟩,⟨⟨Z1199,Z5242,Z1199,Z1199⟩,⟨Z2004,Z6644,Z2004,Z2004⟩,⟨(R u49 Z2901 49),(R (R Z7515 u82 82) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3861⟩⟩,⟨⟨⟨Z335,Z4234,Z335,Z335⟩,⟨(R u96 Z1458 96),Z5586,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2234 75),(R (R Z6948 u82 82) u89 89),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3145,(R Z7698 u89 89),Z3145,Z3145⟩⟩,⟨⟨Z628,Z4506,Z628,Z628⟩,⟨(R u96 Z1643 96),Z5942,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z7148,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3436⟩,⟨⟨Z989,Z4926,Z989,Z989⟩,⟨(R u100 Z1868 100),(R Z6364 u82 82),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2718 113),(R Z7258 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3710⟩,⟨⟨(R u96 Z1236 96),Z5314,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2026,(R (R Z6736 u21 21) u85 85),Z2026,Z2026⟩,⟨(R Z2968 u50 50),(R (R Z7571 u21 21) u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3978,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1245 96),Z5388,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2985,(R Z7580 u89 89),Z2985,Z2985⟩⟩,⟨⟨(R Z348 u67 67),Z4254,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1485,Z5621,Z1485,Z1485⟩,⟨(R u48 Z2248 48),Z6961,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3154 u121 121),(R Z7710 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z647,Z4526,Z647,Z647⟩,⟨(R u96 Z1648 96),(R Z5976 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z7168,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3454⟩,⟨⟨Z1002,Z5007,Z1002,Z1002⟩,⟨(R Z1892 u33 33),(R Z6392 u82 82),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u54 Z2742 54),(R Z7266 u74 74),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3733⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4046,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨Z2084,(R (R Z6806 u21 21) u85 85),Z2084,Z2084⟩,⟨Z3018,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3018,Z3018⟩⟩,⟨⟨Z389,Z4318,Z389,Z389⟩,⟨(R u32 Z1530 32),Z5733,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2302,Z7032,Z2302,Z2302⟩,⟨Z3232,Z7768,Z3232,Z3232⟩⟩,⟨⟨Z705,Z4622,Z705,Z705⟩,⟨(R (R (R Z1733 u33 33) u36 36) u50 50),Z6072,(R (R (R Z1733 u33 33) u36 36) u50 50),(R (R (R Z1733 u33 33) u36 36) u50 50)⟩,⟨(R u112 Z2475 112),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3498⟩,⟨⟨Z1040,Z5104,Z1040,Z1040⟩,⟨(R u54 Z1927 54),(R (R Z6480 u21 21) u85 85),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2810 u51 51),(R (R Z7411 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4114,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u75 Z1394 75),Z5477,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2156,(R (R Z6825 u21 21) u85 85),Z2156,Z2156⟩,⟨Z3078,(R (R Z7653 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z471,Z4386,Z471,Z471⟩,⟨Z1570,Z5809,Z1570,Z1570⟩,⟨Z2339,(R (R Z7084 u82 82) u89 89),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7837,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z765,Z4690,Z765,Z765⟩,⟨Z1765,Z6155,Z1765,Z1765⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),(R Z7224 u74 74),(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,Z3614⟩,⟨⟨Z1167,Z5184,Z1167,Z1167⟩,⟨(R (R Z1976 u110 110) u118 118),Z6572,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2865,(R (R Z7490 u82 82) u89 89),Z2865,Z2865⟩,Z3831⟩⟩,⟨⟨⟨Z295,Z4190,Z295,Z295⟩,⟨(R u32 Z1431 32),Z5534,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2219 75),(R Z6890 u89 89),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3115,(R (R Z7683 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R Z590 u11 11),Z4454,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1605 96),Z5858,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3378⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4773,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1854 100),(R Z6224 u74 74),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2672,(R (R Z7242 u74 74) u89 89),Z2672,Z2672⟩,Z3649⟩,⟨⟨(R u32 Z1209 32),Z5266,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z6668,Z2014,Z2014⟩,⟨(R u49 Z2910 49),(R Z7533 u82 82),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3994,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u9 Z1257 9),Z5417,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2050 48),(R Z6761 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,(R Z7586 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z354,Z4266,Z354,Z354⟩,⟨Z1502,Z5649,Z1502,Z1502⟩,⟨(R u48 Z2261 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3165,(R Z7715 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R Z665 u73 73),Z4538,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1652 96),Z6008,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z7189 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3460⟩,⟨⟨Z1015,Z5053,Z1015,Z1015⟩,⟨Z1899,(R (R Z6404 u21 21) u85 85),Z1899,Z1899⟩,⟨(R u54 Z2749 54),(R Z7272 u74 74),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4066,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5442,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u9 Z2099 9),Z6811,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3035,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z400,Z4334,Z400,Z400⟩,⟨(R u32 Z1534 32),Z5745,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,(R (R Z7042 u74 74) u89 89),Z2312,Z2312⟩,⟨Z3248,Z7804,Z3248,Z3248⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4638,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6092,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R (R Z7207 u74 74) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3506⟩,⟨⟨(R u54 Z1113 54),Z5143,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 Z1934 54),(R Z6496 u89 89),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2823,(R (R Z7424 u21 21) u85 85),Z2823,Z2823⟩,Z3794⟩⟩,⟨⟨⟨Z282,Z4130,Z282,Z282⟩,⟨(R u75 Z1405 75),Z5484,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2170,(R Z6833 u89 89),Z2170,Z2170⟩,⟨Z3086,(R (R Z7663 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u75 Z544 75),Z4402,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1575 32),Z5814,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2343 u110 110),(R Z7096 u89 89),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4706,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51),(R Z6176 u74 74),(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51),(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51)⟩,⟨(R (R Z2574 u82 82) u118 118),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3618⟩,⟨⟨Z1191,Z5192,Z1191,Z1191⟩,⟨Z1989,Z6608,Z1989,Z1989⟩,⟨(R Z2887 u118 118),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3849⟩⟩,⟨⟨⟨Z299,Z4206,Z299,Z299⟩,⟨(R u96 Z1445 96),Z5557,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2227,Z2227⟩,⟨Z3130,(R (R Z7687 u21 21) u85 85),Z3130,Z3130⟩⟩,⟨⟨(R Z617 u74 74),Z4478,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1627 32),Z5869,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),(R Z7120 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3394⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4811,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1859 100),(R (R Z6304 u21 21) u85 85),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2681,(R (R Z7247 u74 74) u89 89),Z2681,Z2681⟩,Z3665⟩,⟨⟨(R u32 Z1216 32),Z5287,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2018,Z6700,Z2018,Z2018⟩,⟨Z2947,(R Z7553 u82 82),Z2947,Z2947⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z4014,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R u9 Z1270 9),Z5427,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2065 112),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2995 u121 121),Z7604,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z377,Z4286,Z377,Z377⟩,⟨(R Z1516 u85 85),Z5704,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2275 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3191,(R Z7720 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R Z670 u73 73),Z4590,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1656 96),(R Z6036 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),(R Z7194 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3465⟩,⟨⟨Z1024,Z5068,Z1024,Z1024⟩,⟨Z1911,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1911,Z1911⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7277 u74 74),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4080,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1360,Z5456,Z1360,Z1360⟩,⟨(R Z2130 u121 121),Z6816,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7643 u21 21) u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4350,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1548 96),Z5792,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2319,(R Z7050 u74 74),Z2319,Z2319⟩,⟨Z3254,Z7817,Z3254,Z3254⟩⟩,⟨⟨(R Z745 u11 11),Z4658,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u100 Z1752 100),(R Z6116 u82 82),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2499 49),(R (R Z7212 u74 74) u82 82),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3540⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5147,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1946,(R Z6532 u89 89),Z1946,Z1946⟩,⟨(R Z2834 u115 115),(R (R Z7433 u21 21) u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3820⟩⟩,⟨⟨⟨Z287,Z4154,Z287,Z287⟩,⟨(R u32 Z1414 32),Z5499,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6859,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3100,(R (R Z7667 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4418,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),Z5832,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),Z7103,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4720,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 Z1845 100),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7234 u21 21) u74 74) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3633⟩,⟨⟨(R Z1196 u85 85),Z5221,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1996,Z6628,Z1996,Z1996⟩,⟨(R Z2892 u118 118),(R (R (R Z7506 u21 21) u82 82) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3858⟩⟩,⟨⟨⟨Z310,Z4222,Z310,Z310⟩,⟨(R u96 Z1452 96),Z5581,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2231 75),(R Z6932 u82 82),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3135,(R Z7693 u89 89),Z3135,Z3135⟩⟩,⟨⟨Z622,Z4494,Z622,Z622⟩,⟨(R u32 Z1633 32),(R (R Z5906 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),Z7133,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3401⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4903,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u100 Z1865 100),(R Z6352 u82 82),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u49 Z2692 49),(R Z7255 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3682⟩,⟨⟨(R u96 Z1229 96),Z5306,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2023,(R (R Z6719 u21 21) u85 85),Z2023,Z2023⟩,⟨Z2962,(R (R (R Z7567 u21 21) u85 85) u89 89),Z2962,Z2962⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u100 Z182 100),Z4030,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1315,Z5434,Z1315,Z1315⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z6802 u82 82),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3000,Z7621,Z3000,Z3000⟩⟩,⟨⟨Z382,Z4302,Z382,Z382⟩,⟨(R u32 Z1520 32),Z5723,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6986 u89 89),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7729 u89 89),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z692,Z4606,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6056 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2465 48),(R Z7199 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3491⟩,⟨⟨(R Z1036 u82 82),Z5091,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1920,(R (R Z6460 u21 21) u85 85),Z1920,Z1920⟩,⟨Z2796,(R Z7290 u74 74),Z2796,Z2796⟩,Z3764⟩⟩,⟨⟨⟨Z262,Z4098,Z262,Z262⟩,⟨Z1373,Z5462,Z1373,Z1373⟩,⟨Z2136,(R (R Z6820 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3066,(R (R Z7649 u21 21) u85 85),Z3066,Z3066⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4366,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1558 96),Z5800,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,Z7078,Z2335,Z2335⟩,⟨Z3262,Z7828,Z3262,Z3262⟩⟩,⟨⟨(R Z749 u11 11),Z4674,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1756,Z6130,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z7219 u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3591⟩,⟨⟨Z1148,Z5167,Z1148,Z1148⟩,⟨Z1963,Z6556,Z1963,Z1963⟩,⟨(R Z2839 u115 115),Z7460,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3826⟩⟩,⟨⟨⟨Z291,Z4174,Z291,Z291⟩,⟨(R u32 Z1424 32),Z5504,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2212 u11 11),Z6883,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3105,(R (R Z7672 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4438,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1601 96),Z5837,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1850 100),(R Z6208 u74 74),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2668 100),(R (R Z7238 u74 74) u89 89),(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3641⟩,⟨⟨(R Z1200 u85 85),Z5260,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2006,Z6652,Z2006,Z2006⟩,⟨(R u49 Z2902 49),(R (R Z7516 u82 82) u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3862⟩⟩,⟨⟨⟨Z336,Z4238,Z336,Z336⟩,⟨Z1466,Z5603,Z1466,Z1466⟩,⟨(R u75 Z2235 75),(R Z6953 u82 82),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3147,(R Z7701 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R u9 Z630 9),Z4510,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1644 96),Z5951,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z7154,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3437⟩,⟨⟨Z992,Z4932,Z992,Z992⟩,⟨(R u100 Z1869 100),(R Z6372 u82 82),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2719 113),(R Z7259 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3716⟩,⟨⟨(R u96 Z1238 96),Z5320,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2027,Z6742,Z2027,Z2027⟩,⟨(R Z2970 u50 50),(R (R Z7574 u21 21) u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28276 ok28276)
