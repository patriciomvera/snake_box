import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (node (lf 3288670225) (lf 1080977171206242382) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 74769341120520) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028069) (lf 1098986069003108390) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 113260302041231) (lf 878288799225069596) (lf 113260302041231) (lf 113260302041231)) (node (lf 3825639449) (lf 8043618178033072422952) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 882783596854001678) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067245805) (lf 1098987168514752562) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 720660063086346376) (lf 1080956280485314600) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819325111) (lf 882786895388745748) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 9002893894868871446548) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 3691372583) (lf 1116991674574110772) (lf 3691372583) (lf 3691372583)) (node (lf 114912455614661) (lf 93469293740074) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 134148203528228) (lf 7047028777) (lf 7047028777)) (lf 3457357))) (node (node (node (lf 4764852231) (lf 878297594512916496) (lf 4764852231) (lf 4764852231)) (node (lf 168229171789875) (lf 981902377450422358) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432137) (lf 909801896485896200) (lf 14027432137) (lf 14027432137)) (node (lf 8523800663) (lf 1108000964973576230) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940553) (lf 963877533110681628) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 7896107283534492270646) (lf 1531963) (lf 1531963)) (node (lf 1108003719927611542) (lf 7231799298206673846292) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114816759) (lf 1108019656671526962) (lf 17114816759) (lf 17114816759))) (node (node (lf 10478164998020239958036) (lf 954870334929666092) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564861) (lf 1098966829831716886) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 82465922514966) (lf 8523603999) (lf 8523603999)) (lf 3309861)) (node (node (lf 101166882300040) (lf 1080963977066709046) (lf 101166882300040) (lf 101166882300040)) (node (lf 129207314784459) (lf 945864784204152902) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 129749620244516) (lf 68727060930637) (lf 68727060930637)) (lf 3359067))) (node (node (node (lf 92369178460297) (lf 1144003925214478352) (lf 92369178460297) (lf 92369178460297)) (node (lf 93091568025198314593222676) (lf 1117024662070427760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119860996235458) (lf 1107960283043086344) (lf 119860996235458) (lf 119860996235458)) (node (lf 113643749955258445145505848) (lf 1125993373518676010) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117110136348821) (lf 878304192522305566) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 9150666044325327929434) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 1125981278890655764) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162371) (lf 9224317901636362715206) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613844549646) (lf 927837191689322542) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1630403) (lf 93467145748518) (lf 1630403) (lf 1630403)) (node (lf 778273) (lf 7748398205363540017174) (lf 778273) (lf 778273)) (lf 3227955)) (node (node (lf 1417261) (lf 1144016570873266234) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 135250735710312) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 1108000964973576228) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342701))) (node (node (node (lf 1171471) (lf 878304192119652376) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 8043708236831480463376) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 675618011981463566) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204713140411) (lf 9076743933653255077930) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 118208171548823) (lf 878300894658461736) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 945844441561317384) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 765693307493105684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375377) (lf 9224471044914414518380) (lf 3375377) (lf 3375377))) (node (node (lf 1319071) (lf 837768497676632116) (lf 1319071) (lf 1319071)) (node (lf 5839069255) (lf 10805379110) (lf 5839069255) (lf 5839069255)) (node (lf 1876131) (lf 909809595080851478) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 97318524510351) (lf 954875282128011340) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322848423588720590862) (lf 5534689829625983565832) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132188794928) (lf 1107978974740693030) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3424633)))) (node (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 11879702697) (lf 1144027565989544014) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 891787497707962376) (lf 7583965263) (lf 7583965263)) (node (lf 139104664461525) (lf 945864778902454310) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1187857) (lf 878297595318222876) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 7822338313941447966760) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 7748515294555805351950) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104664527037) (lf 1098989367538040882) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550660253) (lf 1144021519011135528) (lf 12550660253) (lf 12550660253)) (node (lf 12819292335) (lf 141297177133076) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 9002902902068126203924) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 1384489) (lf 1144013272338382900) (lf 1384489) (lf 1384489)) (node (lf 114362699792580) (lf 115459526115378) (lf 114362699792580) (lf 114362699792580)) (node (lf 66527500509225) (lf 882798990016725028) (lf 66527500509225) (lf 66527500509225)) (lf 3539279))) (node (node (node (lf 1122313) (lf 900809545336029200) (lf 1122313) (lf 1122313)) (node (lf 33538661834789) (lf 1117010366271782998) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 1098953083654029320) (lf 14027399313) (lf 14027399313)) (node (lf 13798732086666477617206) (lf 137447141605414) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 1220629) (lf 1116982328255512604) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 9298239979323086733370) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901719) (lf 9076473705580984451092) (lf 8120901719) (lf 8120901719)) (node (lf 17114783967) (lf 7748524331441874059332) (lf 17114783967) (lf 17114783967))) (node (node (lf 12684861589) (lf 1080958479508570156) (lf 12684861589) (lf 12684861589)) (node (lf 2105535) (lf 8657354788) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 909809593067274262) (lf 14967070879) (lf 14967070879)) (lf 3424553)) (node (node (lf 101166882300040) (lf 900822190994817082) (lf 101166882300040) (lf 101166882300040)) (node (lf 1053962173398212802) (lf 1157554859894734918) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1639378441600868396) (lf 945863679390810148) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3318163))) (node (node (node (lf 2885804043) (lf 878288798956634136) (lf 2885804043) (lf 2885804043)) (node (lf 134153036562613) (lf 1135043456478969976) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158341) (lf 891787499989942280) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284664) (lf 9002893906963499352106) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116560313385109) (lf 927831144039825438) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389107771) (lf 9298276037806919712880) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 891794094777745428) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293443) (lf 1126008766681907270) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 963877534318641198) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 107756703236129) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 891795194289471510) (lf 1827037) (lf 1827037)) (lf 3391797)) (node (node (lf 11879686315) (lf 954873083104755784) (lf 11879686315) (lf 11879686315)) (node (lf 15906480331) (lf 5534662808028219293704) (lf 15906480331) (lf 15906480331)) (node (lf 17114734799) (lf 1099008059235991588) (lf 17114734799) (lf 17114734799)) (lf 3441009))) (node (node (node (lf 43432789811215) (lf 927831143637172248) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322647) (lf 6715425574329711493144) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653364932) (lf 765690004797423630) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144052860663447770) (lf 9076897056040585953322) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 117658348617879) (lf 878304193193394216) (lf 117658348617879) (lf 117658348617879)) (node (lf 16980091037) (lf 88520215789582) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 882786895388885012) (lf 8389369947) (lf 8389369947)) (lf 3490065)) (node (node (lf 1400995) (lf 918833290969448500) (lf 1400995) (lf 1400995)) (node (lf 12027664488512367419398) (lf 134148203528225) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16443613413) (lf 9076743922658138800150) (lf 16443613413) (lf 16443613413)) (lf 3293509)) (node (node (lf 12819226795) (lf 981896879892283468) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 666607518621007880) (lf 14027448519) (lf 14027448519)) (node (lf 16175177905) (lf 111055640870950) (lf 16175177905) (lf 16175177905)) (lf 3539321)))) (node (node (node (node (lf 4630683653) (lf 734170311808974864) (lf 4630683653) (lf 4630683653)) (node (lf 11879686289) (lf 981901280086278228) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 1062924286098178056) (lf 5436448785) (lf 5436448785)) (node (lf 1117027413064843444) (lf 1107994367903711270) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 82209907429036952849072136) (lf 900809546141335580) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 9371927866530652176424) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 9076689875064563744782) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513899808129212) (lf 1098993765584617522) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12483543196) (lf 837764099630121004) (lf 12483543196) (lf 12483543196)) (node (lf 17114325167) (lf 88520752676886) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 8707809040083765051412) (lf 6376087639) (lf 6376087639)) (lf 3408159)) (node (node (lf 57727112241189) (lf 900827140072210486) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 891820489163980868) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1062942977795899428) (lf 15906726059) (lf 15906726059)) (lf 3293523))) (node (node (node (lf 40133852274697) (lf 927831143100301328) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412501) (lf 1144031966183538774) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033618231379) (lf 7231889363602151653384) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310192311) (lf 882798990016790570) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29139004465157) (lf 774708756708950046) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685107371) (lf 9150566955237920948296) (lf 12685107371) (lf 12685107371)) (node (lf 5973385241) (lf 81367216193556) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 909834883848290372) (lf 1056895) (lf 1056895))) (node (node (lf 14832607389) (lf 1144021519279570988) (lf 14832607389) (lf 14832607389)) (node (lf 2105533) (lf 107762944606244) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 765694402843951126) (lf 17114587343) (lf 17114587343)) (lf 3195179)) (node (node (lf 1342104577746755594) (lf 954865386523361338) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 51132458688581) (lf 115455700910113) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127639757) (lf 945864778902454308) (lf 139104127639757) (lf 139104127639757)) (lf 3473761))) (node (node (node (lf 13758603409) (lf 878296495538143256) (lf 13758603409) (lf 13758603409)) (node (lf 31339772796967) (lf 6346364587667236257808) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 945830695518486536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827377979483) (lf 9002902914162754109482) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47830836387863) (lf 981874339568369694) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 74769206878216) (lf 4094009373) (lf 4094009373)) (node (lf 16846135515) (lf 1062930883167961108) (lf 16846135515) (lf 16846135515)) (node (lf 3416479) (lf 1107996566927245386) (lf 3416479) (lf 3416479))) (node (node (lf 122606218043535) (lf 1080971124630487086) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 108862456250406) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 1098960780235522070) (lf 1810641) (lf 1810641)) (lf 3391803)) (node (node (lf 15906349229) (lf 981894680869027912) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629957) (lf 639585917232857096) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654084772046) (lf 93461844148262) (lf 139654084772046) (lf 139654084772046)) (lf 3539313))) (node (node (node (lf 43433863667727) (lf 963877532842246168) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252279746710) (lf 7822338307344378200092) (lf 135252279746710) (lf 135252279746710)) (node (lf 1098999269653250196) (lf 1107963581577854990) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1144052309766652090) (lf 945863679390810162) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 13745439023113) (lf 918841537642201128) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341791) (lf 882794047180668942) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 81370840186900) (lf 6241820701) (lf 6241820701)) (lf 3293461)) (node (node (lf 1315075283132653572) (lf 954862087988478004) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 117661570228418) (lf 141304022384678) (lf 117661570228418) (lf 117661570228418)) (node (lf 860231) (lf 93461307244580) (lf 860231) (lf 860231)) (lf 3539273)) (node (node (lf 1450033) (lf 1135019267223158860) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 675614713446580232) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 134148203626534) (lf 2007157) (lf 2007157)) (lf 3309947)))) (node (node (node (node (lf 2617319431) (lf 878288798419763216) (lf 2617319431) (lf 2617319431)) (node (lf 16174686353) (lf 1117009268907638868) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 765686706262556680) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 1098989367538040870) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14026940559) (lf 927848736091652124) (lf 14026940559) (lf 14026940559)) (node (lf 12416524441) (lf 9150666019036560490540) (lf 12416524441) (lf 12416524441)) (node (lf 135804116066455) (lf 1107963581578412046) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093889002893577470014) (lf 134148204068914) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 14631256222) (lf 918828892922937388) (lf 14631256222) (lf 14631256222)) (node (lf 1056831) (lf 82470351675414) (lf 1056831) (lf 1056831)) (node (lf 6376054863) (lf 9003074038853966594068) (lf 6376054863) (lf 6376054863)) (lf 3522847)) (node (node (lf 57728185999397) (lf 963870386754863158) (lf 57728185999397) (lf 57728185999397)) (node (lf 1486230763086635018) (lf 945863684692525124) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16846250187) (lf 108856349179940) (lf 16846250187) (lf 16846250187)) (lf 3359063))) (node (node (node (lf 92919001391241) (lf 981874338628845584) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987297813) (lf 1135026963804553306) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505596499) (lf 882780298319118344) (lf 185823505596499) (lf 185823505596499)) (node (lf 139654554370230) (lf 93465468092458) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10182981059645553156100) (lf 810737553727979550) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001528610987) (lf 9150666036628746534988) (lf 138001528610987) (lf 138001528610987)) (node (lf 1794139) (lf 81370840072212) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 9002920943954426413126) (lf 2105599) (lf 2105599))) (node (node (lf 1302559) (lf 900815593925050414) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 17247830052) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 945838390623125526) (lf 778333) (lf 778333)) (lf 3326251)) (node (node (lf 8633913991695816810658) (lf 981891933633462330) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12249124504285802504260) (lf 1108000967859552338) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104396091565) (lf 111057654333476) (lf 139104396091565) (lf 139104396091565)) (lf 3178861))) (node (node (node (lf 13691486352) (lf 878300893584719896) (lf 13691486352) (lf 13691486352)) (node (lf 65425170161715) (lf 6715326490739862650896) (lf 65425170161715) (lf 65425170161715)) (node (lf 121510330785941) (lf 1125974681821446152) (lf 121510330785941) (lf 121510330785941)) (node (lf 1702429936701104218) (lf 9076707904856236048426) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 47832447049751) (lf 1144003926154002462) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 74775448043528) (lf 12685107373) (lf 12685107373)) (node (lf 16846151899) (lf 765693303869227028) (lf 16846151899) (lf 16846151899)) (node (lf 3547567) (lf 1098993765584797778) (lf 3547567) (lf 3547567))) (node (node (lf 270367) (lf 1144009973803499566) (lf 270367) (lf 270367)) (node (lf 1026937276964839618) (lf 141300800765990) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1712289) (lf 9002893895968383074326) (lf 1712289) (lf 1712289)) (lf 3440961)) (node (node (lf 26941189349391) (lf 1135017070347386952) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 7748272096877392019464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139653681889454) (lf 945849385739436070) (lf 139653681889454) (lf 139653681889454)) (lf 3342709))) (node (node (node (lf 113810124972175) (lf 1116982327987077144) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655849) (lf 7379517371482252951582) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 78072305205262) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658419772) (lf 1126007667169984562) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84122774184073) (lf 963862690173468712) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341879) (lf 88520618442772) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 7305793440084505690132) (lf 14832853205) (lf 14832853205)) (lf 3375385)) (node (node (lf 25841275035655) (lf 981883685752750132) (lf 25841275035655) (lf 25841275035655)) (node (lf 57729259986953) (lf 891806195512819754) (lf 57729259986953) (lf 57729259986953)) (node (lf 581671) (lf 111055640772644) (lf 581671) (lf 581671)) (lf 3260747)) (node (node (lf 7583703087) (lf 954876383787122766) (lf 7583703087) (lf 7583703087)) (node (lf 14966972615) (lf 7305586267904576503816) (lf 14966972615) (lf 14966972615)) (node (lf 68727329169461) (lf 909834881834975270) (lf 68727329169461) (lf 68727329169461)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 7583703081) (lf 1117005968225271886) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 765686706262540296) (lf 1712209) (lf 1712209)) (node (lf 139104933028053) (lf 1107993268392067110) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113261375783055) (lf 756694358065217564) (lf 113261375783055) (lf 113261375783055)) (node (lf 8120639541) (lf 9297996775047603634216) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 891790796242960398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245789) (lf 1107994367903711282) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 828750302635278484) (lf 1116985077504344104) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819325103) (lf 909815645347594260) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 9076680871163843870740) (lf 16980353237) (lf 16980353237)) (lf 3522841)) (node (node (lf 3154436103) (lf 1116999922052169780) (lf 3154436103) (lf 3154436103)) (node (lf 110514274869385) (lf 141298653528106) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 135247849373732) (lf 66528037642313) (lf 66528037642313)) (lf 3359055))) (node (node (node (lf 2617434119) (lf 810737552788455440) (lf 2617434119) (lf 2617434119)) (node (lf 168229171806259) (lf 981902379597906006) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948557) (lf 945830694041731080) (lf 16174948557) (lf 16174948557)) (node (lf 8523800631) (lf 129749620686886) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 981874339434151964) (lf 14027202705) (lf 14027202705)) (node (lf 33539064487979) (lf 8855419042361449857082) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568553853078) (lf 7748308132271480815636) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204578889951) (lf 1126034055449444402) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1279072875734892573) (lf 963864889196724268) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1564857) (lf 1107967979624341526) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 765694402843934742) (lf 14967070935) (lf 14967070935)) (lf 3326245)) (node (node (lf 12349472937) (lf 1116992774085738550) (lf 12349472937) (lf 12349472937)) (node (lf 981897982156300482) (lf 108858631045153) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 68727060930605) (lf 134148203626532) (lf 68727060930605) (lf 68727060930605)) (lf 3391835))) (node (node (node (lf 109961364504713) (lf 734172511369134104) (lf 109961364504713) (lf 109961364504713)) (node (lf 134702591025301) (lf 1135039058432458864) (lf 134702591025301) (lf 134702591025301)) (node (lf 119861130453186) (lf 7305793433487435923464) (lf 119861130453186) (lf 119861130453186)) (node (lf 113643749955257345633878072) (lf 7748515309948968140842) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 98966516727957) (lf 900809546275553310) (lf 98966516727957) (lf 98966516727957)) (node (lf 4094124085) (lf 9298239996915272777818) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185298) (lf 765693303332323348) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3195139) (lf 1062958370959196230) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550765582) (lf 954858789453594670) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 141298653020198) (lf 1663171) (lf 1663171)) (node (lf 729169) (lf 9002776802378071228438) (lf 729169) (lf 729169)) (lf 3277107)) (node (node (lf 26941055131685) (lf 918844286085726280) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980293) (lf 141303753916520) (lf 13758980293) (lf 13758980293)) (node (lf 9298240007368016167084) (lf 1126015363751493668) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3285391))) (node (node (node (lf 17043571204107) (lf 900809545872900120) (lf 17043571204107) (lf 17043571204107)) (node (lf 93696104730989123407855638) (lf 6641539518842936737816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 7305586271203111387150) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067032763) (lf 1098971775352242218) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 118209782161559) (lf 819747502097350696) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 74773770280968) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 8707628896098669903892) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 9224480056511715786868) (lf 3408145) (lf 3408145))) (node (node (lf 1319069) (lf 878304193998700596) (lf 1319069) (lf 1319069)) (node (lf 4899528711) (lf 8657895462) (lf 4899528711) (lf 4899528711)) (node (lf 1925315) (lf 9002920917566147346454) (lf 1925315) (lf 1925315)) (lf 3178821)) (node (node (lf 11879702699) (lf 954875284275494988) (lf 11879702699) (lf 11879702699)) (node (lf 114912858300615) (lf 666607514057605128) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161131920359472) (lf 1125993373518610470) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3449251)))) (node (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 11879702673) (lf 963886879429279828) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 909801896485879816) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 108858631045158) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10035244966473436872712) (lf 810737553593761820) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416639157) (lf 8043699242826365239336) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 7453376396575170412558) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664395965) (lf 1107996566926999602) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698143901) (lf 783720904101576748) (lf 14698143901) (lf 14698143901)) (node (lf 12819292319) (lf 1098959680723755028) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 9076689878363098628116) (lf 16980353181) (lf 16980353181)) (lf 3473693)) (node (node (lf 26940786663461) (lf 1144021519816441908) (lf 26940786663461) (lf 26940786663461)) (node (lf 936859236700815496) (lf 10805379122) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941739) (lf 891806189405683748) (lf 1941739) (lf 1941739)) (lf 3162451))) (node (node (node (lf 40133852209159) (lf 900827137522073616) (lf 40133852209159) (lf 40133852209159)) (node (lf 33538661834773) (lf 1135024764781297750) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948497) (lf 1107960283042988040) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672215) (lf 1099008059235991590) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29139004497941) (lf 1134996726765027356) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665770) (lf 9298276008120105762874) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401625) (lf 9224047658170929299476) (lf 5973401625) (lf 5973401625)) (node (lf 17114783935) (lf 891820485338775620) (lf 17114783935) (lf 17114783935))) (node (node (lf 14832345237) (lf 1116987276527599660) (lf 14832345237) (lf 14832345237)) (node (lf 1548473) (lf 93469293232164) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 82470351699990) (lf 14967038159) (lf 14967038159)) (lf 3457321)) (node (node (lf 1400875) (lf 900827140340645946) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 945866983227408458) (lf 1679437) (lf 1679437)) (node (lf 1639371844329504812) (lf 107759119400996) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3375457))) (node (node (node (lf 5033287691) (lf 756694357796782104) (lf 5033287691) (lf 5033287691)) (node (lf 134152768102548) (lf 1144050655733727352) (lf 134152768102548) (lf 134152768102548)) (node (lf 46734814781461) (lf 909801898499457032) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477880) (lf 7453376411968333201450) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 116560313417877) (lf 954852741804097566) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094074925) (lf 17247289377) (lf 4094074925) (lf 4094074925)) (node (lf 14832853203) (lf 909808493555662868) (lf 14832853203) (lf 14832853203)) (node (lf 3318163) (lf 9224471024023693590598) (lf 3318163) (lf 3318163))) (node (node (lf 12819095695) (lf 981880387217866798) (lf 12819095695) (lf 12819095695)) (node (lf 1459208065542299652) (lf 107762944606246) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827025) (lf 909809593067388950) (lf 1827025) (lf 1827025)) (lf 3424565)) (node (node (lf 12684992683) (lf 954873085252239432) (lf 12684992683) (lf 12684992683)) (node (lf 130306155323589) (lf 639585916293333000) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734767) (lf 1108019656671526948) (lf 17114734767) (lf 17114734767)) (lf 3457393))) (node (node (node (lf 43433863553039) (lf 954852741401444376) (lf 43433863553039) (lf 43433863553039)) (node (lf 104465954168982) (lf 7896017195049270280216) (lf 104465954168982) (lf 104465954168982)) (node (lf 990909030104334484) (lf 78068681310222) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1144052860663447738) (lf 9224471008630530801706) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 117659959230615) (lf 900812295390167080) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564735) (lf 78073982910478) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 891794094777843732) (lf 6241869853) (lf 6241869853)) (lf 3522833)) (node (node (lf 29140078370853) (lf 918841538447507508) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 135247849373729) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 1107967979624923158) (lf 15906676933) (lf 15906676933)) (lf 3342661)) (node (node (lf 11745452175) (lf 981896882039767116) (lf 11745452175) (lf 11745452175)) (node (lf 114912858267791) (lf 9002677715489687502856) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174948529) (lf 115454224252966) (lf 16174948529) (lf 16174948529)) (lf 3187075)))) (node (node (node (node (lf 4630814725) (lf 878285499884830736) (lf 4630814725) (lf 4630814725)) (node (lf 16174686381) (lf 1080980469741125716) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1098953083654012936) (lf 7583965257) (lf 7583965257)) (node (lf 1135041811574325428) (lf 1126008766681628710) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10035389090458612408328) (lf 900827138327379996) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12416622761) (lf 6862999537914772619308) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 9224263827654508593166) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872510601273245884) (lf 1108000964973576242) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14631026844) (lf 878304193461829676) (lf 14631026844) (lf 14631026844)) (node (lf 17114325151) (lf 882794047717539862) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 9002956945263654748180) (lf 6376087631) (lf 6376087631)) (lf 3440927)) (node (node (lf 57727112241161) (lf 918834390481076278) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 891820487016497220) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056427) (lf 1098971775351734308) (lf 2056427) (lf 2056427)) (lf 3342675))) (node (node (node (lf 40134926016521) (lf 954852740864573456) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864357) (lf 1080983768276009050) (lf 64325255864357) (lf 64325255864357)) (node (lf 1522266157846528083) (lf 7453250292487068925960) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139654621749462) (lf 891806189405749290) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 46732801187861) (lf 878296495940796446) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393259) (lf 9298276015816687157320) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901705) (lf 882786895388770324) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 1107993268392362052) (lf 1056893) (lf 1056893))) (node (node (lf 12684861589) (lf 810743601377476654) (lf 12684861589) (lf 12684861589)) (node (lf 1515697) (lf 111061479538724) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 82466727837718) (lf 14966972575) (lf 14966972575)) (lf 3244331)) (node (node (lf 1342104577880973322) (lf 963872585778118714) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 59928551710789) (lf 115459526295634) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 108858631045156) (lf 130307900154029) (lf 130307900154029)) (lf 3490145))) (node (node (node (lf 13758734481) (lf 783715955561054232) (lf 13758734481) (lf 13758734481)) (node (lf 65424767508531) (lf 6420151563962208682000) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400518164) (lf 1062924286098735112) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827377979451) (lf 9076689890457726533674) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30238247673863) (lf 1080953531370700830) (lf 30238247673863) (lf 30238247673863)) (node (lf 8389107757) (lf 88519813136392) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 1098959680723795988) (lf 138003676356819) (lf 138003676356819)) (node (lf 3449251) (lf 9076897073632771997770) (lf 3449251) (lf 3449251))) (node (node (lf 122608365592727) (lf 1116988376039227438) (lf 122608365592727) (lf 122608365592727)) (node (lf 954875284611965122) (lf 108860308766758) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105565) (lf 1107967979624480790) (lf 2105565) (lf 2105565)) (lf 3350935)) (node (node (lf 1062952877965025450) (lf 1080973872671359048) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14832738501) (lf 7231763262812585050120) (lf 14832738501) (lf 14832738501)) (node (lf 139654084772014) (lf 882798990016725030) (lf 139654084772014) (lf 139654084772014)) (lf 3178869))) (node (node (node (lf 81605370651179753903570950) (lf 981874339165716504) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 135252682399894) (lf 8043564129339985739806) (lf 135252682399894) (lf 135252682399894)) (node (lf 1761367) (lf 765690004797440014) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 107759119401010) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 927833893154439208) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341883) (lf 909815644944941070) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1062930883168059412) (lf 8389369933) (lf 8389369933)) (lf 3326229)) (node (node (lf 1315079681179164676) (lf 954870335466537012) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1646665) (lf 93469293297706) (lf 1646665) (lf 1646665)) (node (lf 860199) (lf 3355754532) (lf 860199) (lf 860199)) (lf 3162443)) (node (node (lf 3288719405) (lf 1144026466477916236) (lf 3288719405) (lf 3288719405)) (node (lf 14966972619) (lf 6272568599774962565128) (lf 14966972619) (lf 14966972619)) (node (lf 68727597867093) (lf 135247849472038) (lf 68727597867093) (lf 68727597867093)) (lf 3342715)))) (node (node (node (node (lf 4764803079) (lf 756694357259911184) (lf 4764803079) (lf 4764803079)) (node (lf 8855234388183685070992) (lf 1135023665269669972) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448521) (lf 74770146443272) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 1107996566926999590) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697059465) (lf 954852741669879836) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622825) (lf 8043708253324154880046) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951430) (lf 675621310382129172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138711704186634616894) (lf 135247849914418) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1286173) (lf 918841537910636588) (lf 1286173) (lf 1286173)) (node (lf 499745) (lf 88520753217558) (lf 499745) (lf 499745)) (node (lf 8523604055) (lf 9076861015148939018260) (lf 8523604055) (lf 8523604055)) (lf 3178789)) (node (node (lf 57727112224777) (lf 963877534855512118) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486237360156401674) (lf 141300398358596) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16846250155) (lf 111055640870948) (lf 16846250155) (lf 16846250155)) (lf 3424599))) (node (node (node (lf 110511187435657) (lf 1080953530431176720) (lf 110511187435657) (lf 110511187435657)) (node (lf 93089501971846011145191444) (lf 1135026965952036954) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120410953392339) (lf 891787497708077064) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 1062942977795964970) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 878300893987373086) (lf 99516339658901) (lf 99516339658901)) (node (lf 16845889723) (lf 9298276018015710412876) (lf 16845889723) (lf 16845889723)) (node (lf 51133398278219) (lf 1062930883167944724) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105597) (lf 9076707920249398837318) (lf 2105597) (lf 2105597))) (node (node (lf 10551816850933027094542) (lf 900827139535339566) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 2105521) (lf 135247849357345) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 82470351716374) (lf 778329) (lf 778329)) (lf 3359023)) (node (node (lf 1053937981860438178) (lf 1080966176089964602) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 130306155323595) (lf 141303082745960) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 1098989367538040868) (lf 132507057627309) (lf 132507057627309)) (lf 3244397))) (node (node (node (lf 13691617424) (lf 819744752580083736) (lf 13691617424) (lf 13691617424)) (node (lf 30239992635415) (lf 8043492064049366286352) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 9076897037348888281096) (lf 134704470319301) (lf 134704470319301)) (node (lf 1702428837122097210) (lf 945849387216158762) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10256632915856673923078) (lf 774711505823563816) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685107357) (lf 765700456466169864) (lf 12685107357) (lf 12685107357)) (node (lf 14698569931) (lf 7231889370199221420052) (lf 14698569931) (lf 14698569931)) (node (lf 3211529) (lf 1108000964973756498) (lf 3211529) (lf 3211529))) (node (node (lf 270365) (lf 1144021519413788718) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 115454224154657) (lf 1630279) (lf 1630279)) (node (lf 1153043565163184288) (lf 9076680872263355498518) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 3473729)) (node (node (lf 34637770743847) (lf 1144024267454660680) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 639585920856735752) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 93465468026918) (lf 1974385) (lf 1974385)) (lf 3211639))) (node (node (node (lf 113811198713999) (lf 1134996726496591896) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 7600878300367170224158) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 1062927584633077774) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658288700) (lf 945864778902454322) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715094462613) (lf 963877533915988008) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228243487) (lf 141297176576020) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 7748515297854340235284) (lf 14832853197) (lf 14832853197)) (lf 3408153)) (node (node (lf 3154452519) (lf 981891933230809140) (lf 3154452519) (lf 3154452519)) (node (lf 44535120437257) (lf 909820594022334506) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121098345) (lf 115454224154660) (lf 8121098345) (lf 8121098345)) (lf 3293515)) (node (node (lf 3288703017) (lf 963883580894396494) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 675614717875765256) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407239156768852) (lf 945863679390810150) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3441021))))) (node (node (node (node (node (lf 141837671120900) (lf 3383707) (lf 141837671120900) (lf 141837671120900)) (node (lf 7583703057) (lf 1135020366734786638) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 74770146426888) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028021) (lf 1126007667169984550) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927837191354318991) (lf 774708756574732316) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825541145) (lf 9371783751342576058408) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 78072305303566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067180253) (lf 111057654333490) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 828750302635278472) (lf 1134999476013858856) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325087) (lf 945837291111456788) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 7748524305053594992660) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 3691307015) (lf 1135006073083625524) (lf 3691307015) (lf 3691307015)) (node (lf 114912455614601) (lf 108862456250418) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 137447141064740) (lf 66528037642281) (lf 66528037642281)) (lf 3408207))) (node (node (node (lf 4764917767) (lf 819744752043212816) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 1080981569252753494) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 74773770321928) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 134148204068902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114910844559497) (lf 981891931620196380) (lf 114910844559497) (lf 114910844559497)) (node (lf 67624059232307) (lf 9150566947541339553850) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401685) (lf 675621314945531924) (lf 5973401685) (lf 5973401685)) (node (lf 17114816735) (lf 1126035154961088562) (lf 17114816735) (lf 17114816735))) (node (node (lf 10478164998020239958036) (lf 981879287706239020) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564849) (lf 2550431777) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 82466727821334) (lf 14967070927) (lf 14967070927)) (lf 3211559)) (node (node (lf 11812544648) (lf 1135007172595253302) (lf 11812544648) (lf 11812544648)) (node (lf 1053955576194228418) (lf 108862456528966) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129722466349) (lf 135247849472036) (lf 62129722466349) (lf 62129722466349)) (lf 3440987))) (node (node (node (lf 109962438246537) (lf 878287699444989976) (lf 109962438246537) (lf 109962438246537)) (node (lf 134702859460757) (lf 1144046257687216240) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 882780300735184904) (lf 1744981) (lf 1744981)) (node (lf 136905775554745) (lf 882798992432857130) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 116558702772373) (lf 900827138461597726) (lf 116558702772373) (lf 116558702772373)) (node (lf 4094124077) (lf 9298276025712291807322) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844770185290) (lf 81367216209940) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3227907) (lf 1098987168515031110) (lf 3227907) (lf 3227907))) (node (node (lf 10671546511) (lf 954870335063883822) (lf 10671546511) (lf 10671546511)) (node (lf 1728707) (lf 3355754529) (lf 1728707) (lf 1728707)) (node (lf 663585) (lf 9076563778673043652630) (lf 663585) (lf 663585)) (lf 3309875)) (node (node (lf 59926672416811) (lf 918844288233209928) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629963) (lf 141304022384744) (lf 130306960629963) (lf 130306960629963)) (node (lf 8855504637150434525356) (lf 135247849914404) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375473))) (node (node (node (lf 43431850270731) (lf 900827138058944536) (lf 43431850270731) (lf 43431850270731)) (node (lf 93696104730989123407757334) (lf 7822176175558769311768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206549) (lf 9076473702282449567758) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204578660539) (lf 1107978974741200938) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 118209782210711) (lf 878301994170105896) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 141296371826696) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 9002776801278559600660) (lf 6241869909) (lf 6241869909)) (lf 3440913)) (node (node (lf 1319065) (lf 900818892459933748) (lf 1319065) (lf 1319065)) (node (lf 5839118407) (lf 17247830054) (lf 5839118407) (lf 5839118407)) (node (lf 1925283) (lf 9076707893861119770646) (lf 1925283) (lf 1925283)) (lf 3227973)) (node (node (lf 11879702671) (lf 963882481382768716) (lf 11879702671) (lf 11879702671)) (node (lf 14027448523) (lf 666607514191822856) (lf 14027448523) (lf 14027448523)) (node (lf 111225898279994892218925104) (lf 107756703334438) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3473785)))) (node (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 16174686383) (lf 963886881576763476) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 945830694041714696) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982748884) (lf 1062958370958917670) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10035389081661512728584) (lf 819744752848519196) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416639145) (lf 8043735271623384268840) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 7748524301755060109326) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131196) (lf 1126010965704917042) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698373277) (lf 810742501865848876) (lf 14698373277) (lf 14698373277)) (node (lf 17114325175) (lf 1107966880851607572) (lf 17114325175) (lf 17114325175)) (node (lf 9298154428528259072156) (lf 9224263830953043476500) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3490077)) (node (node (lf 31338833174565) (lf 837769597188259894) (lf 31338833174565) (lf 31338833174565)) (node (lf 114362699792520) (lf 135247849472033) (lf 114362699792520) (lf 114362699792520)) (node (lf 16846266603) (lf 909820588183601188) (lf 16846266603) (lf 16846266603)) (lf 3227987))) (node (node (node (lf 40134925950983) (lf 918823943845543952) (lf 40134925950983) (lf 40134925950983)) (node (lf 29140480991253) (lf 1135024766928781398) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855378520966094717072) (lf 1125974681820905480) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204444672183) (lf 1108019656671526950) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46731190542357) (lf 1144003926019784732) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751533025091634) (lf 9372062984415078187066) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973385289) (lf 81366410887188) (lf 5973385289) (lf 5973385289)) (node (lf 140204310257855) (lf 9002902928456405270596) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1548445) (lf 1135001675037114412) (lf 1548445) (lf 1548445)) (node (lf 1548465) (lf 3355738145) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 1098960780235407382) (lf 17114587351) (lf 17114587351)) (lf 3522857)) (node (node (lf 32438747504683) (lf 918836589504331834) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 111061479784522) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639378441399271468) (lf 1098986069003108388) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3408225))) (node (node (node (lf 5033517067) (lf 878294296514854936) (lf 5033517067) (lf 5033517067)) (node (lf 134153036538004) (lf 1144052854756982908) (lf 134153036538004) (lf 134153036538004)) (node (lf 64327135158293) (lf 8707773004689676255240) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200461496) (lf 7748524317148222898218) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1237015) (lf 963859941058854942) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 725160912994074632) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 945837291111497748) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326211) (lf 9224480031222948347974) (lf 3326211) (lf 3326211))) (node (node (lf 14966579343) (lf 981891932828155950) (lf 14966579343) (lf 14966579343)) (node (lf 1459212463588810756) (lf 141300398063654) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105567) (lf 945838390623223830) (lf 2105567) (lf 2105567)) (lf 3359031)) (node (node (lf 15906218155) (lf 963880282359513160) (lf 15906218155) (lf 15906218155)) (node (lf 14027432133) (lf 639585916427550728) (lf 14027432133) (lf 14027432133)) (node (lf 16174932143) (lf 1126034055449444388) (lf 16174932143) (lf 16174932143)) (lf 3482023))) (node (node (node (lf 43432789794827) (lf 954870333587488792) (lf 43432789794827) (lf 43432789794827)) (node (lf 135252682408119) (lf 7822338305145354944536) (lf 135252682408119) (lf 135252682408119)) (node (lf 1098999269653364884) (lf 78072305188878) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372081034554964132026) (lf 891820483057057842) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 117659959279767) (lf 900827139132686376) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228341815) (lf 88520215805966) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 909808493555761172) (lf 6241820749) (lf 6241820749)) (lf 3178773)) (node (node (lf 24741763391493) (lf 927840490224205876) (lf 24741763391493) (lf 24741763391493)) (node (lf 113263121064130) (lf 141303753916454) (lf 113263121064130) (lf 113263121064130)) (node (lf 16443547845) (lf 9076897045045469675542) (lf 16443547845) (lf 16443547845)) (lf 3342663)) (node (node (lf 12819226767) (lf 1080976071694614604) (lf 12819226767) (lf 12819226767)) (node (lf 14027448463) (lf 9076464691784659927048) (lf 14027448463) (lf 14027448463)) (node (lf 132507057660081) (lf 6979731494) (lf 132507057660081) (lf 132507057660081)) (lf 3219847)))) (node (node (node (node (lf 1006706695) (lf 734172510832263184) (lf 1006706695) (lf 1006706695)) (node (lf 11879653521) (lf 1080980471888609364) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 1107960283042971656) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 111057654333478) (lf 2023543) (lf 2023543))) (node (node (lf 9731956873) (lf 918823944650850332) (lf 9731956873) (lf 9731956873)) (node (lf 12416622745) (lf 8855256905078282829868) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 9076707889463073259534) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089087) (lf 1126015363751493682) (lf 2089087) (lf 2089087))) (node (node (lf 119859250970780) (lf 900814494413422636) (lf 119859250970780) (lf 119859250970780)) (node (lf 9371806279240076607646) (lf 891801246972297238) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 1062930883168501780) (lf 8523604059) (lf 8523604059)) (lf 3473695)) (node (node (lf 26940786647049) (lf 927841589735833654) (lf 26940786647049) (lf 26940786647049)) (node (lf 50032947060747) (lf 909834887673495620) (lf 50032947060747) (lf 50032947060747)) (node (lf 1925323) (lf 1107978974740693028) (lf 1925323) (lf 1925323)) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 963859940119330832) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661720085) (lf 1117012565295038554) (lf 33538661720085) (lf 33538661720085)) (node (lf 185823237144659) (lf 765686710423339016) (lf 185823237144659) (lf 185823237144659)) (node (lf 139654621749430) (lf 909820588183666730) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 10182836931263069331460) (lf 783715955963707422) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16845873339) (lf 8855419052257054507084) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 891794094777729044) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 1126007667170279492) (lf 1056889) (lf 1056889))) (node (node (lf 14832345237) (lf 819750800632234030) (lf 14832345237) (lf 14832345237)) (node (lf 1515681) (lf 115459526115364) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 882787994900414486) (lf 17114587295) (lf 17114587295)) (lf 3260715)) (node (node (lf 102816082665643) (lf 963877535123947578) (lf 102816082665643) (lf 102816082665643)) (node (lf 59929625469003) (lf 141301337882706) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091621) (lf 1098987168514752548) (lf 139104396091621) (lf 139104396091621)) (lf 3514795))) (node (node (node (lf 13758734493) (lf 878297595049787416) (lf 13758734493) (lf 13758734493)) (node (lf 34638307680295) (lf 6862873421732043227152) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785989) (lf 1098953083654569992) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727731871803) (lf 9224263843047671382058) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47832447000599) (lf 1116982328389730334) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 74769341095944) (lf 8389107741) (lf 8389107741)) (node (lf 14967070931) (lf 1107966880112754708) (lf 14967070931) (lf 14967070931)) (node (lf 3482023) (lf 9224480033421971603530) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843072142) (lf 1135002774548742190) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026932878649893058) (lf 141300532297766) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1810593) (lf 7305793441184017317910) (lf 1810593) (lf 1810593)) (lf 3375425)) (node (node (lf 1433647) (lf 1117002669690388552) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 7305550239107557474312) (lf 15906480325) (lf 15906480325)) (node (lf 131957100495022) (lf 891806189405683750) (lf 131957100495022) (lf 131957100495022)) (lf 3277173))) (node (node (node (lf 81605370723245044522893318) (lf 981891931351760920) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515577) (lf 6715425577628246376478) (lf 1515577) (lf 1515577)) (node (lf 65426915254355) (lf 882783596853903374) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084845) (lf 1098986069003108402) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210760) (lf 954855490918711336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 88520216346638) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1098959680723894292) (lf 6241755165) (lf 6241755165)) (lf 3211543)) (node (node (lf 1315079681447600132) (lf 963869287243235380) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729259987013) (lf 141298653085738) (lf 57729259987013) (lf 57729259987013)) (node (lf 974919) (lf 107756703236132) (lf 974919) (lf 974919)) (lf 3195211)) (node (node (lf 3288719401) (lf 1144026468625399884) (lf 3288719401) (lf 3288719401)) (node (lf 122609439694991) (lf 675614714251886600) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867061) (lf 137447141163046) (lf 68727597867061) (lf 68727597867061)) (lf 3375485)))) (node (node (node (node (lf 1543626759) (lf 774708755769425936) (lf 1543626759) (lf 1543626759)) (node (lf 32439284441139) (lf 1135023667417153620) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 882780298319020040) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 115455700910118) (lf 8121147479) (lf 8121147479))) (node (node (lf 114910844559503) (lf 954870333855924252) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622809) (lf 7896026217641687826484) (lf 16711622809) (lf 16711622809)) (node (lf 999917328870719638) (lf 675621310516346900) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093889002893577273406) (lf 1099008059235991602) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1279055281669775380) (lf 927836092177694764) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 401441) (lf 141297311350806) (lf 401441) (lf 401441)) (node (lf 6376054815) (lf 9076897043945958047764) (lf 6376054815) (lf 6376054815)) (lf 3227941)) (node (node (lf 89462576903014139050622984) (lf 981884785264377910) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1486237360290619402) (lf 1098986069003108385) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15772246187) (lf 115454224252964) (lf 15772246187) (lf 15772246187)) (lf 3473751))) (node (node (node (lf 110512261177481) (lf 1116982327450206224) (lf 110512261177481) (lf 110512261177481)) (node (lf 93091568025198314593337380) (lf 1144034163059310682) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 981902380739748034) (lf 74773770420232) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 66528440393833) (lf 1098971775351799850) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117108525703317) (lf 819744752982736926) (lf 117108525703317) (lf 117108525703317)) (node (lf 16845856939) (lf 9298276019115222040654) (lf 16845856939) (lf 16845856939)) (node (lf 67626206978131) (lf 1098959680723779604) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105593) (lf 945864780378947654) (lf 2105593) (lf 2105593))) (node (node (lf 10551960966121102950414) (lf 918829992434565166) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 9445588753034933305504) (lf 93461307244577) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 1107967979624382486) (lf 778321) (lf 778321)) (lf 3162419)) (node (node (lf 1053944578930204834) (lf 1116994973108994106) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027432139) (lf 141303619682408) (lf 14027432139) (lf 14027432139)) (node (lf 139104127590605) (lf 115455700910116) (lf 139104127590605) (lf 139104127590605)) (lf 3260781))) (node (node (node (lf 112161730035856) (lf 878301993096364056) (lf 112161730035856) (lf 112161730035856)) (node (lf 65424633258023) (lf 8043564121643404345360) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 666610813532012558) (lf 117112149942421) (lf 117112149942421)) (node (lf 1702429936633724986) (lf 8707809052178392956970) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10256777044238889312262) (lf 783718705078321192) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091067) (lf 882794046778015752) (lf 16980091067) (lf 16980091067)) (node (lf 16846119123) (lf 7453250299084138692628) (lf 16846119123) (lf 16846119123)) (node (lf 3211535) (lf 9076861049233799479378) (lf 3211535) (lf 3211535))) (node (node (lf 270361) (lf 819754099167117364) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 115459526115366) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 891795196571336726) (lf 1925349) (lf 1925349)) (lf 3506497)) (node (node (lf 25841409253391) (lf 1144024269602144328) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 8707502788712033533960) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188991568) (lf 1062942977795899430) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3252619))) (node (node (node (lf 113811198828687) (lf 1144003925751349272) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 7896107270340352737310) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 1107963581577871374) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672121417788) (lf 108858631045170) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094462601) (lf 981877088682983464) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 81366410862612) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 882786897804951572) (lf 16980353243) (lf 16980353243)) (lf 3424537)) (node (node (lf 3691323431) (lf 1080962877555081268) (lf 3691323431) (lf 3691323431)) (node (lf 57729259970569) (lf 945849391041364010) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 6979633188) (lf 7584161865) (lf 7584161865)) (lf 3342667)) (node (node (lf 3288702993) (lf 963883583041880142) (lf 3288702993) (lf 3288702993)) (node (lf 13893165199) (lf 9002686722688942260232) (lf 13893165199) (lf 13893165199)) (node (lf 1675405039931916340) (lf 107759119400998) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3473789))))) (node (node (node (node (node (lf 1589410) (lf 3408255) (lf 1589410) (lf 1589410)) (node (lf 11879702701) (lf 1135020368882270286) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 882780298319003656) (lf 5436465225) (lf 5436465225)) (node (lf 136905641074869) (lf 909835981346619430) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113261375897743) (lf 783715955829489692) (lf 113261375897743) (lf 113261375897743)) (node (lf 8120639529) (lf 7896107275837910876200) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 1098956382189010958) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104664527069) (lf 1062960569982206002) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 828750302635262088) (lf 1144006675268616232) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17114325179) (lf 945844442366623764) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 891794097059708948) (lf 16980353229) (lf 16980353229)) (lf 3391773)) (node (node (lf 10846928735012546469894) (lf 1135014320561684532) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912455598217) (lf 111061479538738) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 93461844148260) (lf 62129453998121) (lf 62129453998121)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 837759150552727568) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579237) (lf 1080981571400237142) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 1062924286098194440) (lf 16174948553) (lf 16174948553)) (node (lf 7986667575) (lf 135247849914406) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252850312) (lf 1080953531236483100) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638576115755) (lf 9150666026733141884986) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401673) (lf 9002686729286012026900) (lf 5973401673) (lf 5973401673)) (node (lf 17114816703) (lf 7453376426261984362564) (lf 17114816703) (lf 17114816703))) (node (node (lf 1286293) (lf 981891932693938220) (lf 1286293) (lf 1286293)) (node (lf 1564833) (lf 10804838436) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 891795194289356822) (lf 17114587355) (lf 17114587355)) (lf 3309863)) (node (node (lf 12349415560) (lf 1144014371850010678) (lf 12349415560) (lf 12349415560)) (node (lf 1053962173263995074) (lf 141300532576326) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 68726792233005) (lf 891820483057057828) (lf 68726792233005) (lf 68726792233005)) (lf 3490139))) (node (node (node (lf 109962438312073) (lf 734173610880778264) (lf 109962438312073) (lf 109962438312073)) (node (lf 103366442524820) (lf 1144046259834699888) (lf 103366442524820) (lf 103366442524820)) (node (lf 48933972369477) (lf 7453376393276635529224) (lf 48933972369477) (lf 48933972369477)) (node (lf 140754200477940) (lf 8707746001783609655338) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 954862087519273109) (lf 918823944785068062) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094124061) (lf 9372063002007264231514) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 882786895388786708) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 1107994367903989830) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 963865988708352046) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 10804936742) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 9224137731262988501014) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326259)) (node (node (lf 59926403964965) (lf 927851485340483656) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832738507) (lf 1157560360003092588) (lf 14832738507) (lf 14832738507)) (node (lf 9298226494919463764140) (lf 137447141605412) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408241))) (node (node (node (lf 25840603766799) (lf 918823944382414872) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669463) (lf 8855211858086892765208) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 78067876003854) (lf 134704470204565) (lf 134704470204565)) (node (lf 138004481663163) (lf 9003074050948594499626) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 100066162573463) (lf 837761900606865448) (lf 100066162573463) (lf 100066162573463)) (node (lf 16980091053) (lf 725162012908371982) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 9224137730163476873236) (lf 6241869901) (lf 6241869901)) (lf 3457297)) (node (node (lf 1319057) (lf 900827139937992756) (lf 1319057) (lf 1319057)) (node (lf 5839052807) (lf 141303082745894) (lf 5839052807) (lf 5839052807)) (node (lf 128658162860194) (lf 9002956946363166375958) (lf 128658162860194) (lf 128658162860194)) (lf 3260741)) (node (node (lf 105015105904783) (lf 963882483530252364) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 666607514997129224) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177937) (lf 108856349179942) (lf 16175177937) (lf 16175177937)) (lf 3506553)))) (node (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 11879686313) (lf 981901277938794580) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 74773770305544) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982748852) (lf 1098987168514752550) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10035389090458612408334) (lf 837759151358033948) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639129) (lf 9298140890235679752232) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 891790798524825614) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 115455700910130) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698373279) (lf 819749701120606252) (lf 14698373279) (lf 14698373279)) (node (lf 12819226783) (lf 88520752660502) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 9002920916466635718676) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 22542605918217) (lf 900819991971561526) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362699776136) (lf 891820483057057825) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726091) (lf 93465468026916) (lf 15906726091) (lf 15906726091)) (lf 3277139))) (node (node (node (lf 22541666230281) (lf 918841536031588368) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 1144031964036055126) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 765686706799460360) (lf 1728595) (lf 1728595)) (node (lf 136905775308983) (lf 1126035154961088550) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801155093) (lf 756694358199435294) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751533025091626) (lf 8855419050058031251528) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901717) (lf 765693303332306964) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099733975230) (lf 9076689904751377694788) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1810589) (lf 1144008874291871788) (lf 1810589) (lf 1810589)) (node (lf 1548449) (lf 8657453092) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 1107967979624366102) (lf 14967038111) (lf 14967038111)) (lf 3162411)) (node (node (lf 1342097980676988938) (lf 927843788759089210) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 59928820162635) (lf 141300801011786) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 1107993268392067108) (lf 139104396091627) (lf 139104396091627)) (lf 3440993))) (node (node (node (lf 11611119761) (lf 774708756306296856) (lf 11611119761) (lf 11611119761)) (node (lf 1499191) (lf 1144052856904466556) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9002920909869565952008) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 891806191687614506) (lf 2056315) (lf 2056315))) (node (node (lf 30238650343447) (lf 963877533244899358) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 725162012505718792) (lf 8389107765) (lf 8389107765)) (node (lf 14832853195) (lf 81370840088596) (lf 14832853195) (lf 14832853195)) (node (lf 3350935) (lf 1062960569982451786) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 1080959579020197934) (lf 14966841503) (lf 14966841503)) (node (lf 1459212463857246212) (lf 108856349081633) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1826977) (lf 1062931982679687190) (lf 1826977) (lf 1826977)) (lf 3522871)) (node (node (lf 15906250925) (lf 963880284506996808) (lf 15906250925) (lf 15906250925)) (node (lf 15906513101) (lf 6272532570977943535624) (lf 15906513101) (lf 15906513101)) (node (lf 17114456239) (lf 1126035154961088548) (lf 17114456239) (lf 17114456239)) (lf 3506545))) (node (node (node (lf 43433863536647) (lf 963859940656201752) (lf 43433863536647) (lf 43433863536647)) (node (lf 1107989974287310998) (lf 9150566928849641881624) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1098995421161226388) (lf 1098956382188896270) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135045110511911098) (lf 909834881834975282) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1253401) (lf 918826693899681832) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 765700456868823054) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 945837291111596052) (lf 8389369941) (lf 8389369941)) (lf 3277077)) (node (node (lf 1315079681447624741) (lf 927848737702264884) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117661167575234) (lf 137449758998566) (lf 117661167575234) (lf 117661167575234)) (node (lf 974953) (lf 9224480004834669281302) (lf 974953) (lf 974953)) (lf 3457353)) (node (node (lf 855780697969082510) (lf 1117004868713644108) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 122609439695047) (lf 675614713312362504) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011597390000) (lf 129749620244518) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3244411)))) (node (node (node (node (lf 1543577607) (lf 734173610343907344) (lf 1543577607) (lf 1543577607)) (node (lf 16174686377) (lf 1117009266760155220) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 1125974681820889096) (lf 7583965201) (lf 7583965201)) (node (lf 8523817079) (lf 1062960569982205990) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456911) (lf 927831143905607708) (lf 11879456911) (lf 11879456911)) (node (lf 16711622837) (lf 8855401020266358947884) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068439) (lf 9076743918260092289038) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093889002893577470046) (lf 129749620686898) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 14631256220) (lf 900827139401121836) (lf 14631256220) (lf 14631256220)) (node (lf 516129) (lf 909815645481811990) (lf 516129) (lf 516129)) (node (lf 6376087583) (lf 1098959680724336660) (lf 6376087583) (lf 6376087583)) (lf 3490079)) (node (node (lf 57727649128485) (lf 954863187500105782) (lf 57727649128485) (lf 57727649128485)) (node (lf 1486237360290627659) (lf 945863679390810145) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925291) (lf 107756703334436) (lf 1925291) (lf 1925291)) (lf 3424597))) (node (node (node (lf 79790579942186610048679940) (lf 963877532305375248) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64325524299813) (lf 1117012567442522202) (lf 64325524299813) (lf 64325524299813)) (node (lf 185823505580115) (lf 9002776794681489833992) (lf 185823505580115) (lf 185823505580115)) (node (lf 136356019486902) (lf 945849385739501610) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10182981059645284720644) (lf 878297595452440606) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819325099) (lf 9150566957436944203852) (lf 12819325099) (lf 12819325099)) (node (lf 8120901657) (lf 945837291111481364) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 909835983359918150) (lf 1056881) (lf 1056881))) (node (node (lf 14832607389) (lf 837765199141748782) (lf 14832607389) (lf 14832607389)) (node (lf 2105529) (lf 6979616801) (lf 2105529) (lf 2105529)) (node (lf 9371950412022486253726) (lf 891795194289373206) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309867)) (node (node (lf 129205167038635) (lf 981886984287633466) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124504285802504266) (lf 1098993765584617505) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104396091597) (lf 1107994367903711268) (lf 139104396091597) (lf 139104396091597)) (lf 3539297))) (node (node (node (lf 11544002704) (lf 810737553325326360) (lf 11544002704) (lf 11544002704)) (node (lf 34638307680279) (lf 6198817656675055681552) (lf 34638307680279) (lf 34638307680279)) (node (lf 134705007206611) (lf 1107960283043528712) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827243499579) (lf 9002920928561263624234) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30238650327047) (lf 1134996726899245086) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685107381) (lf 88519813152776) (lf 12685107381) (lf 12685107381)) (node (lf 14967070923) (lf 1125981278890672148) (lf 14967070923) (lf 14967070923)) (node (lf 3514795) (lf 1062964968028962898) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1135014320159031342) (lf 1318945) (lf 1318945)) (node (lf 1026937276696404162) (lf 111061479538726) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2105553) (lf 7748515298953851863062) (lf 2105553) (lf 2105553)) (lf 3408193)) (node (node (lf 26941189349415) (lf 1135017068199903304) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906611405) (lf 7453124191697502322696) (lf 15906611405) (lf 15906611405)) (node (lf 139654084542638) (lf 909820588183601190) (lf 139654084542638) (lf 139654084542638)) (lf 3309941))) (node (node (node (lf 96217938927759) (lf 1080953530968047640) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 7896017198347805163550) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907539) (lf 891790796242862094) (lf 65427317907539) (lf 65427317907539)) (node (lf 114852675792889672658419804) (lf 1107993268392067122) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252200188107194376) (lf 954870334661230632) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309023) (lf 725162013311025172) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1125981278890770452) (lf 8389369885) (lf 8389369885)) (lf 3277079)) (node (node (lf 30239724216359) (lf 963877534721294388) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 882798996258062378) (lf 40136939708425) (lf 40136939708425)) (node (lf 974887) (lf 108856349081636) (lf 974887) (lf 974887)) (lf 3244363)) (node (node (lf 3288719377) (lf 954876381639639118) (lf 3288719377) (lf 3288719377)) (node (lf 13893197967) (lf 7231799291609604079624) (lf 13893197967) (lf 13893197967)) (node (lf 66528305913909) (lf 891820483057057830) (lf 66528305913909) (lf 66528305913909)) (lf 3391869)))) (node (node (node (node (lf 2617368583) (lf 783715955024183312) (lf 2617368583) (lf 2617368583)) (node (lf 168228903354419) (lf 1144030864524427348) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448465) (lf 891787497707978760) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 1098993765584617510) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11879456905) (lf 963859940924637212) (lf 11879456905) (lf 11879456905)) (node (lf 9150418326558640242840) (lf 7822338320538517733428) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1108007568553951382) (lf 675621311321653268) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14093889002893308837950) (lf 1126029657402867762) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1279072873855819796) (lf 954857689941966892) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 96718788214909369626001440) (lf 1062938032812687382) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 9224470996535902896148) (lf 8523604047) (lf 8523604047)) (lf 3260709)) (node (node (lf 89464347826477860678582280) (lf 981891933365026870) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410416455883) (lf 909835987185123398) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 6979731492) (lf 1941613) (lf 1941613)) (lf 3490135))) (node (node (node (lf 110512261243017) (lf 1134996725959720976) (lf 110512261243017) (lf 110512261243017)) (node (lf 93091568025198314593337364) (lf 1117024659922944112) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117661972979906) (lf 1098953083654127624) (lf 117661972979906) (lf 117661972979906)) (node (lf 113643749955258445950812216) (lf 1107978974740758570) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117110136316053) (lf 837759151492251678) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004373065261226) (lf 9298276023513268551766) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 52232909905995) (lf 1107966880112738324) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105585) (lf 9076743949046417866822) (lf 2105585) (lf 2105585))) (node (node (lf 10551960982613844549654) (lf 918841538044854318) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1614019) (lf 93469293232166) (lf 1614019) (lf 1614019)) (node (lf 1056863) (lf 765694403380854806) (lf 1056863) (lf 1056863)) (lf 3195187)) (node (node (lf 1053944579064422562) (lf 1135009371618508858) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849541) (lf 135247849914401) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127393965) (lf 1098993765584617508) (lf 139104127393965) (lf 139104127393965)) (lf 3309933))) (node (node (node (lf 13691617436) (lf 837759151089598488) (lf 13691617436) (lf 13691617436)) (node (lf 65424633258007) (lf 7600878292670588829712) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319253) (lf 9002677718788222386190) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204713140443) (lf 9002956957358282653738) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 100615985504407) (lf 810740302842593320) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 909815644542287880) (lf 12685058221) (lf 12685058221)) (node (lf 16846119115) (lf 7748398204264028389396) (lf 16846119115) (lf 16846119115)) (node (lf 3293455) (lf 1108015258624950376) (lf 3293455) (lf 3293455))) (node (node (lf 270353) (lf 878301994975412276) (lf 270353) (lf 270353)) (node (lf 5302198343) (lf 6979633185) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 9076689879462610255894) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 11142112670088899641358) (lf 927853684363739212) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12322848423588720623630) (lf 9224011622776840503304) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13577380161132188991536) (lf 1098971775351734310) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3408249))) (node (node (node (lf 95668115996815) (lf 734173611149213724) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825639465) (lf 8043708244528061857822) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907527) (lf 1125977980355788814) (lf 65427317907527) (lf 65427317907527)) (node (lf 114852675792886373586534460) (lf 1062958370958917682) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101715094446217) (lf 981891932425502760) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341855) (lf 81372517810196) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 8707745989688981749780) (lf 14832853149) (lf 14832853149)) (lf 3473689)) (node (node (lf 2751782919) (lf 1080971125033140276) (lf 2751782919) (lf 2751782919)) (node (lf 99135754527527676485877768) (lf 93465468026913) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032777) (lf 129749620146212) (lf 8121032777) (lf 8121032777)) (lf 3440973)) (node (node (lf 7583703085) (lf 981897979403911246) (lf 7583703085) (lf 7583703085)) (node (lf 14966972559) (lf 9076473698983914684424) (lf 14966972559) (lf 14966972559)) (node (lf 1675407238955171892) (lf 1062957271447273510) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p33853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d8c3bb877b0fba1ea43a087bf043e089c117822d076a16b43b0c6730cdd1d7e1ce87770ef61f743d487410f1a1efc10f84370452089c117822d063e1d7c3b08801076a16b4277867a876b0ed457e4b698bb60f6c2ea4afd87560ebc1d98afd16930c7c2a38f650ebd2bf65a48b6915fa404e2b6846706b140467b6812f022d403e2228434a01b14241ec47558eaa0c7a805c31f0ec21d7a7a5c22303661d0e7a58742a01305140405007812a016a336c5930cda19cc2d485db0ba53d261fe8a728e77201439d4f2986860ea40878086974f05a42c881cd03791b1e3638004958712e41508f0c95672acc5aa857116c92ace2bc8573174d1b7e3d486de95631af435d8ab30ca22ac23cec7870f9a1e72548c6bd0d72291c563858515212a8e35f86bb148e2b0c3298aa28cbb197479484388fe7051407647398e7219743a987f294e705140434a5d8cae19545274a5b809a3d223b8c77114b601c452e477180d201ac539470381ee0dfc3b887028c1318242b350058a5a126a801c42b0432029a800c2e90d213dbe20c8f6e9fff108427d855a8bc71adc2f14ffd82ca03840aa4ffb83f217827fcc60b0a061a3a7fbc2d50cf93fd638786f88e3313a4359851702b20b2432a82f10e3219f2071c0e3051e040a7f9c56b06a93fc62b583589fdf14ac7b64fed8b1617627f5c349081a0ee27f4c4ab01a203ca092c15f09ea04927f3c6b309de17e433f4ceb845e08e46754fe5868a117c22041a9870606a24fac9f506993f8e1e180588dd71bac3b8c7610ee13f8605684f10da13f7e3e786e98f6a1ba27eec205082e023a527c6b90d76293452780069fb7071c59c4fd986820e0c1aa4fc78ada3f1a7ebc7ff0e1b1ed43864fd58706011a7e9c56d0acd1c6640081410db31b6438c4fd18ad2170a7e7c585050e2ab679685e4950b291c35e86b9155a16145424fcd8d7e1ae42e84fcb8706010a7e4c2d509ee048e0ad81228243056c090472b8f9a1caa368c15d0da13f1e35e86bb08b618327e2c31f01ea1d6437ec7e30df93f0e3ac831e9f83068c0204f839f060c7a7dfc15d01ee024c7dec6fd0fc61b923a7c7e904ca1b643a74fbb83de174a3a6c8050e99291e35f86b9148a291c0034f639ec6048a3f3c7e70e031ed43804fb981c604127dbc2d502491b9e04a84008dab1b54373470f900a1c3a7cccf990f2d3ed62c585d28e971d2c11f4fb382d2001a7d8c0f901d53ebe2608f929f373e6c1a64fad818218327d5c34f1f533e6c0b94fa788123cba7aac15b1ea93e9612a8f2e9f470d2c4facf9b02e11f2e35c89f513e6001a3b7c6d50f951cb63f287cd0edd1c1e36c872c8da303dc37d86d10e0e048236bc15b09ee0b5433f87ff0dae1c340924fa1840a105c2f247f78ff21fda7cfc013069e3e763b5872302e93e6e39087698f521da23a5c74b1f331f8c3fd4f979e621f7a7cac04b07313e4e1548f0c9f230afc08c4f8f88723e36002878f0f861b1a7c5c48f06e13bb611c8eec9f13130421b4f878b020d327c2c6b90a62156a7c1c6d30eb13de62108f789ec3151c7b084529eff151c7bf869a9f03151c79b8f7f90061eaa7bec8471092001a7bbc16309fe3dda3a4c6d10e9209027bdc16305b60c0419e4f5f85963d7a774c33306463ba257cc00900162be27bcc35107153dde292855a9eeb0cfc2928afb1ed93d6635f8f589ee715342a7833c9ee31afc2f74afb89f213ec1ac4af995f62be419e4f6f873e1002326c6bd0c991d5e3ab831e9edb106c2ad4357867e0d5a7adcf5b063d3dae0938cbe9ed3096c66a4f678552088a7b2c6d90f6d1f8629481168da71b4c3f04f638a8e1c1c3fc87ac84770bb411d4f618f5a1e563fc87948f671b5c3d985469b8336dc23d8dc09ebf0c7c79b8f5b8eaa200e40288028deb1fb437a423b858609dc10e831f1eb608ea7aec7f90e913d6e3a487f90ead3d6621385ee9eaf16342e34f55824a09043848f538fc61d2a7a8c2df04913d3e16f820f06792dd62108351071d2dce5ba8b7306792d0e59f8b4306793d361a080069e971f0c39a4f4987323bf677e81b09e8f15ac2b3410582ca0412754c3dd1d513d1678e878c9e87166c2b34f418b3a159a79ac2d51e693cfe2cb85669e7b164c2b34f3b8d4218e279cc6a10b26174234fc6b10a3e1a7a79bc6b10d3d3cd635984f71e670c7c09287571e631fe43834f2f8d6e178c796c31f0f961f343ad4f2b8d661adc2d44f298f1a1fbe3ee87ee8f3320143cc4783900a1e0a1b8c34106e11f5e21b86cb8f2217fc36587d68f731fac3dc46f78f861bda781cf0307393c9e36280049e4b01341ce8efd03653c8e02481dd03651b3e36787389e431cdc78fc0050d961b2236ec7ed0db93c763ee87768ec71d8c3f5873c9e37004c0ba47238d9e1c8a78cc34307860d6278bc71b0e5d3c5677b878a9ddf001477781748ddb1fac3764f1384423c2c21b4f118f521e42787c7c30f1d3c3621c82231e171e443d487449e131cf438dc7eb0e353c1e11782209e0b1f0c3a14f03800a1ddc3ee86c49e0301341cd4eff802605c277ccef906953bf639b8efb8f521dea77cc7731def1fac3b14ef58d7a1ae424686329de702540414ef182e60014777c71b0fd61b02776c00f02e91cce3ee87329dd7025402147258fda1c92774c16903dd3b9e20982030b0e178a772c36b0711) (ReplayFast.packedGroup 6 0x2fd221ec57708793db60e988b09e6b109c1c4443d887a3cd2269c4c909a6156a79ac5750ade382a5b2c00f198d10f621e816f009a2d941b68fcd0e6e15dc2b78f6d204e123c1c18d3b1e6a30927e6c43d16ca0db42c98fcd038e167c02681b1035e0a840ea85d50bb23d6421386a50672156c81084c90cde140c2204b6587d214ac8108b65204f15dc812c56f1bf92d962bb856f16c22d942ad84c920471154220502182de3db280fc56d06a93db62bb856f1c3910f60b785770ade0dc41b78e1d16ca2d846fe83f91eda132422a843ca03b025c02b4805824e189c08980c501960ad415d81611009406e7f4834aa033005c00486c6a02f164c3f650158226058c097855aa027113421a46df8dbe1cda808c2c31691403e17780130e363bdc3dc817502e20d2c2d582c304fe07d42098f2ea0071b3c0d7500187020db279ac00b1e693ff638b831e9ff71e1c3d54ff98ea21d5a7f9c3b31fe53fde07c80469fe70d2c5b487649fe3004c0058c1c9fd708bc10f4fe99dee00127f3c26d1fc30a3c074416f8b3e15dc0b74fdd838e05d27e9c1dd035d1d8604a80448def06c42d682a10ec103760788009002e037437b86c69f9f3c7c3a2821e9f6f051403f4fa1856a3e827d3c425014d3e8615d833c9edf0a840d84f658fbe1fdc33d4f558f5a1cf27a7c3d306b11fae1d9844b0fd53d261b6878d07b63c741ce4f35802e3c7a795cf110e412da602687331e3a1ebc0d783990b5607545b44ee785ce1a3a5b1c37307b60db257ec6830cdd2bee7848174900b0a5419e47f98eca1ebc2d647ed867e3f4a3f5c011069d05be0b787e38ade35f23eec4350fb73c541a74627824e045a25fc5d909720f6c1ce416f82de15bc6f6416f82de15bc71143b5824e032a129c76f0f5505be026864f038e0ed412f8253035e1cdc3978f110e361ee479585750c4e15bc21a84391c162d7c69d844509ca12fc0b78225043a08bc11682291c4a333c3ed8a5b0b5a16ac339867b0812184c3ff856d0f66111c6fe416f82de05d40c48013001e002c6fe8ccf184a03e47ea425384a60ed60e3804d0c9e0ed480881af05421cdc39787351df61ee4782821f0ade08bc1168e25199e164c3ed839b0b5a12e43b047db87560ecc6fe84670ada0d62381c4b50e051f561018fce8fa70b347aa47cd89623f823e1c15b1e691f0635b8ffa8f7b05747f447bb89da3faa3dbc6b31fed1ed60ad8fb68f530a4c7a747a7851a09aa321c6b50c85190635a8640823b056c08e411f82b6047a34dc6b10d351a76358869c8d2f1ac434b46998d621a62045c15f011502360af808c8c7f1ad431f46798d6619e2049c15f0125023e0af808e8bbf1adc2ef45dd8d6e17722f2c6b70bc903de0ae80f681e7057407940f582ba03d233dc6b30cf519fe359867e8cef1acc33b467d8d6619f22f0c6b70bc11e7e3da87a68ea71ed43cf47178f6a1c5a366c7530d991d1e3a987468de71d4c37946f18f521bc23c3c7cd0f0d1e063e687808f371f8c3cd47978fc61e5a3d1c7f90f451d463fc87508f4320143d047b18f861f52377c7c30ddd1ebe3ee87ba8db71fb436d47ad8fd61f4a2a3c7b70a8d1eae3d885468f231ebc2a3475d8f5a151a3adc7ab0a8d0c7e3ae831e8d831d6c18f40058d820012366c6cd00091b0e36180048f1f0cfc003413d82b204f209fc159027d05060ac81408277056409d409182be02420a1c15902851dee2978ffc8ef314947b747778d763fe23afc6bb20011d6619f8ff28e570b3c7f34729867e3fc2364c15f1fb91b1635b8fa08d5f0cfc57d469385263d42053c167014d0d5619f8354874b0d0c1d2415582c205520dcc16903710d4e19f835286b30cfc1ac443f868a10fa21ec34508791a4635b8ee686df0d041b7436d86820db2220c3450881110e1a2844287530d0c1d4410782ca041a080c1650201040e0b2810287470d0c1d143a786860e9a347c6bb0d25192e35e864a8c931af432446478d7a191a0dec169037906fe0b481be837705a40dd468d8d721aba336c6bb0d2118a635d868e8a871aec346447782ce400a071c16501c511d60cf82a38c520c7a129c25304be09640ea85750ade189c7058d3b05463d2463c42a396c62d7c0e3804d03b211d42a187a90e421cdc0d882a3043a0c7c23b86298eb217be3f187288a871b243c8900f0ef111de0ba816f0016067a23ac1c70eee1dec3ee87a90d8a1c7439b875f03620a8c10e831f02de1d6c395819e876b07542ba856f1c162d941a0859308ea0ed463c83fd010617541b68429043217ba1dac34108ee12fc25c804d038e404415382a30542164c5b18b5f03aa07643368629086a1e3c3c887c30f521ef43a283b5043e150c1138f2f0ec216a2314c34116c62d7c0ea84450ef21b0c36686c90fda1d4c3d487db0f8218a41da477986821d7c612877907320f6c037836d000a0e0c0098dfc8ef30d041d583b31bfa0e0c1a9475f8016005400243b58e8a1efc10f8227045e08b41da85ab1f4e0e62336c5930eea1ddc3bd8afd0fda1f743d487db0f1a1efc21a86298cda12bc34a862888ef10e43c787910f861ea43bc87451e02087c1d583b3045e08b46fe8e252026333a23ac04d038e4044153834116c62d7c239847708ea0dc41b783db07fa0fe463c81d90ebe12e47b2501184461d0c0d84f6596c22d94150901095fb)) (q (ReplayFast.packedGroup 6 0x37655981a91dea2db406e41a98352037606e8ac5170506a62a9864f0a9a138456281a881e3046c37680b881bb03c406e81ab097206a6327833b066e0cc419482bf03462a02078c0dd0c9e154c2a680f109c22acc77a8b6c81e3037454286bf0d7a155c2a980f107b22ad407880dd15562a9c1d98573169903c6559900301e20eac7ec80dd0356193c19d83370352068454041a986620ca415f40f181e227a43c740f181ba03c41b581ab0c9e0cc4194835103520afc540436ba00615f435f8ab10af62aba0d4cab320060cec19b81a906ad03c606e86bd0d72291c2bd8ac681bb2aac02681ab0c9e2acc8018a8517760dac1ed837108e61f2c52e85fb07561b7c1ac8445155203745da862108661e343998ab881bb2acc1b6838315ca0dc42398aab0d7a0cec19b8331065210bc77a8f8b08ba2c245e18b1b020a0374078861b14dd17ee5598a5d150a2eec32786bd0d76154c2a685fb09c23bd47e38bc3177a19d452786171492411a2fdcaab0f9601341cd877d0d9e1aec55c85fb0ca628e4823862094bb1f2c559836b07b60db41b98a8517762aac0268b9b07660e6c3b98ef720e62ce23e5cab306d60f6c1b68a8515561aec2ab855309720e4c2608bb51dea29741ec87cb0ca227c48234a5d97862a145dd86bd0d763f1c5de8675149e11041a8861715750dae5428bbb155601340d5864f0d760cc4194836b20ca0e7436f84c114ba19445da9047057e26fa1b5caab009a1df4367836b15722aac5da84c10aa6193c2a684e10c4217ea55ccf43036118865558bb50982154c327854d09c22acc1a086bb0ca628e400345fb95660d0435c8a3d000d0dae3be86cf0ee61eb45428bbb15661af435d8ef5178617ec7e3836b177a19d45278617157917ee5428bbb1556013435f86bd0d76155c2a983d917360ecc3e5861715762ae432985a303610dae5598ef517862a145dd90030d7a1aec7e38bbd0cea293c30b8621157e17ec1b5844506ad41ee2f18fdf01212a668018a98978b166c8314ab7893209b255acab70af62ad2560cac117892a9e5428aa68dd71bac1bf4fa3801e3e8a584cb0908ba2ed2839c01306953c06782821e9dfb013477e8f00a0d7049c02f50038ac2157c0034fdba0e6174a7ddcf371ec7203438b813e9e872a147ed8bba978f08941da4baf8f5e16aa36fca470b42293a03ac6df00e92dc626d844296cf00c47df4b5583a6015a564c1d300b515f65aa857d15322b062b98b7095330d045208a98954f15cc5b34a998d7e1ae42c985d10d7e1ae419d832907fa164c7dd4a4182d23d0a2bec57d148215fc54286bf0d7a155c2a98a3f15721e3c1ec4a4195822b242be8a470ca61afc35e85a70afe2a9c54c86bd0d7e290451f8a8506760cc42b381b703a52b262be86bf0d7a1aec5644ba982b60b447b14547827e1b642a34ac18afa1afc35e86bb15822b262bf8ac8958315f4523864f0ca22a1435f86bd0aa615342b8856f0afe2ea45e3906b15812aae5558bae9e4b004c1a74b1d85423c9206ecb8315ca2c74584804d01b93ed60d180449f4708e40b9472f9dee1cba77cc0131f452d6678a8434950b2a14562cab306823eca555c57316b12a165428ab29553154c2a68aa588761382541c04d15052a8e0098ef8952315a42b34a8f857a2e9a541d00307312a065408a82950b3ed435f86b906760ca40f7858b07fa1742541ca8514ba2a42540c6bf0d7a1aec5408a5d0ca22aa4555858515052a0635d8aa3154a1614547865315012a9635e86bb158a194c5524b6d8ade15cc5b6507987aa1d6283bc58b0acd41d677b834ca0e71afc35c833b065207bc1fb85d096ab15cc2b88b54a0e33c840d94f9d9f3a0d2a7d5c0131f551ce639c81b2a0df10ec234506d8b2207340dd506b9dea1382834c7f70eb9419e2608438a0cb01341cc5063857a06fa813c3470026409a830c5791685417e3b7880aa0bb163c1e483a49f6b1afc35c8fb4a0b7163c1d250598522192a82bc03f0532041a82ac30920a70a3c1364b1b963a2c6c19e50518fee1d5a827cf210361413620e8f70a09700745b1504989ba110a823c345000d411626e8670a0870b7c103833ca083182c337503f88463dc281ec44919a540ee7ad869ca0733c741cd503788e60dc27f4c5d50432020a3f5c0111fd21faa81ac445097210da819c43506e611cc1b75003a0061df2818c00d180140be00680171e4d40b61d9834e96c73c9c80d8f1d16c51d8e3b18220a057088c814cf050d8d409e813800d001232ca813cc0700222f8a807c2e30d1d3fce148864888eb11d402c4b6989ba11025adc25f04452b2e39981b08fc706c43a1822084e70e0c1b7427184e60c8c13846f789720eac780447585ca074a0b7c57702dd10f622d835682df05bc3f1437b9fd20d3a129c459088105be0b7804d038e10f41d980130aea15dc2b786f716a62d3c2c98b691fe61c743b2817502e20d3c256837b0e6e1cbc77d87b907320e6c2d584070a261394129869086f712b413f83b3038e01340d881af05860bbc80781f50ee611d41cc839b06f6144c2728b488def013400983b320422d6c0e3804d035e06c400983b30b263fcc1b9836d07b60fa41cc87730f72403c37b81571596134a5adc1c7009a06bc0d8801307662d6c2c9900f1fe61dcc5b150218e6e1da477d834b16c72d8c1cc4fcd84ba) (ReplayFast.packedGroup 6 0x3f7c86c50f18966160c32050ef840e07ba3abc15d05021d5a876c2c304ee1b02875c20921d30c240f750e785fa12ac06a862502ee03d4132874d0df1199e33381b7057d43961448640a1c70b140fe900a8f2b02b407b84530f2a1bea870c49906dd3f1625b82891f89437e2da8566a1bb105c86c4aad840a105c556467789d219da86dc58b15211b2e11786cb08692a6e350867094ff16dc2e84a6182ce058453f8a6100ce2a6a86cc2050bc1435e7eb8122a19b163c1e483a6822b05840b18114a18f43340d74285850a431a86ac1690fd93cfe0b48f3ea1a707040de50d183ba2a0a867c0a9024143360ea807e8a9b14842a64f659eca190a865c62b0c9543262cd866ea18f00bc10090a9a15203da131c7550e9a098a862c79121871e6c2414f438d423d0a5aac339065e058c0b38b54a18313ec57e50bfa17e32f42258daca17f11242268cb29fa701247e94b5f8a461272571c295017e041a56acb5f15c6064456a4b5f831e066c5af50bd8b2e175259dcb8d045e2cea85dc047014d42e62ce83a4a16f0a5c303864ca16b118419e50b3838e2bec0d850b18b2e07ac0df509f804e1b32831c36f08360dc281bc1b11e2f3c5c0ba4bc185be091a03ac07503652eae1d3841907512e962c686810cdd2e2e3be839c97131d043c68221086e089422280ca96fb3c3c5624b7b8a6a1a325b7c60d052e184a1d1c3c307452cd611681750442070415081bc95df10644028abf08852b16225843688672a0429283a680c715542a78433085e018c2708aef158a2c1e2cd81eb20c52b160b3816101020ff45624aef886610bc2aa854f00c613840b0816315de2bd615e811080c7018c1cf8ab782c6059c02c4a7b9e5605d21d0c33502c20c9c0b280e7156e03a2031c16702c202041d08af517160cd41978339064e2d842bb857917822e94527826b1636096c03143a1874210cc0b081630ab20ce425c85710ae62d4482e84df1ee22dbc2e88695206e427c32e4a5f854208821d0c16702c60cbc19c858f0b3a0e840e9805c94b305a40b38163065e0ce482e8b5480db11f4786406588e603a2031c16702c2019452f806314f501960b3816100ca01b452c4af388962db2570c16702c20202219c43309b6058c0b38ae100ae070402c83ab15e605940018b3517122c1c0ba87210ed20d2c1b98042960f058c0b28225045a030c5834ae188662bcc57083f102ce058c7f18559071e0db2579c43302ce058c7f18af295c32dec0b3816316fa2cd4570837700b2015c1d581c11df2066c5d94b7d89b610ca5bdc43309b62e825bcc18f1df12bce26d8b9895df2bcc026804b15dd2bce5bd804915e52bee0018aed95f60882219c43316f2012c576857315e92de65ab8573175910ce0b08163065e0c9c5848b79009a10cc5be4b7982c2058c1978327175610ce21982bf02212b165628b78a15f08b411050619e3a0e5a5bcc335065e0ce4193906116f12b160268ac4a15b2de41bb8ada96bb2d742bc8ba0a157048409f870f0e093e760098f9ca1531bf47e150a78a420bfc0a050a585aa19ea851c1c100b93c9e0b08f26a1430bbc18f509f85420442793c163022500ae37887691e3e02dc015834c976b00841ee8bb51e4d4276023804108520cf284dc205082e178a84cc55f0c1a1844171829304993ef614484b701ea3ef40485097867e0d042a88388a12b0d141a0849aa127019c17d8142a1230d041a1841b08010ec619f83410a960e221d6c3ad07621e42847c2890c7d423629a8154a117007c00a8c1e9e2b10d478a834c8eef0b8c3bb50898d0219aa843c5990acd42162ca83f70749420e23d8434a10313f4336507f8bea354283ec66d0c2541a61ba834aa0b711245b650438a4e19943465015861a1a327ffc5d10bb23fbe1068f709fb70db41b88fd98a461aea7e3c28f04d537d62608df49f5319d42ff4fa1a0d219ea7c5c59703753dfe15e81169ef70f541c74f779cfa0ddc7394f758a020cf27a2c2e100bd3d0e3268634977b13045de4f418a4a14ac2214ef5837e0b640dd4bc38b2e06f2151c2a303392ef61ce8f4508710ace15981bc97771d945dacf1d1f292e7e0df8b8303752e6e18580e50a5e05525c2c5330a6a17625c1c20f05b209325b6c34f169b3c5421b4b398af22e12584c1eb15cb059c0b0807e958f0eac02c4ac5973e15e45ab4ac18a0e18a255fc52b06792af6350863293eb004c4fa4abb8ba201ec2e94ab98c5e3fca54cc5a315312ad621d849e95670a6c3264ab185da09dc3ab4aaf89ee169c555c1231fae19f2554c0df02052a9e14185f50c7d2a660ff85e0950b14b418686310d192a061e0905a94df0b9c2df866c94bb0a740834a4f89320dc2523c1bb060606f2402c4fb0a0211023e5c05f00b2084405347a98196031414a810481bb037482146df81ba201235fc0dd2029134e06e84d28d7b03747d046bb81ba3ffa35cc0dd1fdd188606e8f748c2f03747bb45fb81ba1ea22adc0dd1ef50cf606e855a849b037419e424b849a0cac12540dd81ba0d0c80185fb02d23d022fdc0dd0d7e1ae42ca8fda8afb3cac21b457b8e8e0882198c0131f520d3206ec33101ba2b022abc52105fe3dfa2a9c1690f1d153617f869c88671374089436b8aca19a4087866a8677166c15e81bc866f048c36486d50e150cc654c8ab28653178c0d4c76f0fc9))) (q (q (ReplayFast.packedGroup 6 0x342e2bb85791a1548862ba8d36a43f0854053521d803a012c366521b803a48660258f1e9db715cc76d5115a22a464a90bc28d04d9485602392138086484610a81a29e17004478547db889600441d283a9075612e43ed520f8d02184a3edc7db158948362c88a90a41711ac309520985320412903c4cf074d40ae02682a9205548163cc8484a40701341ce5201803e0aa40248f20a3ff1414235507586e641d28fec21122a947ee7c1863ea3f334c412f8de09e17112c21b8f0b069d47de12d825f1c414796307850308d53c0678091929fa701247e94f0b8972479260bc2a9182d2d6e23e8f0b16b547d6026804b18e547ce79b91f182861b6636c880ea3df15dc74551ed88ca184a87ac61121ea183a8f5c6110c1e1a0c2354fa984623ea25b1c04b16c53f6e2ca8fda9b6b08c46da51e983820cea8f3d007038227d27e9c01f1fa547961d590fca3c7126431b4f219e423c8a8f0c25b1f9d477e2b98d06a3bb15cc678472d8c820dfe396837ea2cb0f3c8b251db838e06ba8ecc5731c9d475e2278cdea3ab0cac08151d395fe0c7a8e8c493239f0fec1b851cd8ae63af28e5c3fd18e547262b98db2872b000c3b48f11072a0d3a8e3c32503a540e681c834e81a702dc069821ea38b0cf48e1c49323830fe41b851bf89be0e9a535c55d0d4229ac33483f907d21a1419e500da01a015a8dec5731c7146ee2b98e84a37315cc75b47eb80961faa7e9cf1f1fa52ebe5d7834e8f730b9c33545ab9dee41cc3dc871b0b5546de04a8058a097012c82551578752455c1d351b583de1752883d107069d40ce3c9876b2065441e8838436a367113421b51b18432085c022504d842641328d7c23122850ae615c81bea35b42c40e082a115f5351e6a38f3b1a891d0e2b88d3a8e771d0c78341df8e76077a8d5c1eb20d9449e3cb84509c2b15c470a4f9789ee0b547cb8122a23f113c8934e9d84723a723d0c44b06c61b3488f43678f4219f21b1c36706c63c528d4c2e503793ca685881eb07ee3ca28d0c44b2341469e22584491a311e7e3cf87fea34b084c7b84f099e120882841c44d2105468e348819f0e0e1f42672c22f045a33923d0c7f50f4213128d0c44919c9467e225911ea33b34040078daca33715c46674e258af215c471251998026004465640db81de036a8cbc013002232f28cac4df0751464e007822d02e54646013801b1845463e1168ce2a31b08b47774fd38e6e3f4a63ac021004e31d28c5c5790ae237f28c4c00f045a42ca7eec00f045a3f728c3c2d102452cd60078b34a30b02540205183812a015a8c0c5711bd92d665ac8f24a2ff0b1c3e6517d86ea303a8bdcd9f032635ca890c44922413be6021804106e6062477c45ab8b56161c77f51799f0a18ca8bbc231016d45d62bc85711af943de87b8044a2e715c46075171820601025d7cbaf0ec945be105824c9f2f3e5c872516d8ce619a28b5c3a9074a12e41d58b6ca07340e43b251698a9212728b3c1c9037945961eb833ca06740cc1a65163a24e1e2a8b0c1270189457e1d98bdca2bb154428087caa2b7084c10c805aa2b317241b6515787de0ef27d3c0571f4e017a8aac2df03a50cc61be819b0661454e0b1816700ad454617082df22760cb417082df014e015a8a7c2d70491449e0099126a29b0a54062514b826a031238ec1750b5a1ebc38e5103a1fe440c63b4f0b9e1610d28a4c5791921451e1e780a100b545161eb813500bd450e8148220a2830ddc80d513f87b21f2a89ec3110c6944ee02f9139884a015a886c30104990ef61de910c957f0ea45d58abe953b15242384a778aa211c253ac6a10cd129ae2ae85d10b6a19a2534ca9d14ea03445344a6394c629dc0678a6aa26f0a3c0814a6381b20354531513580b20b9402d512f887e44bc2215133861e0552898c1350195321e0b281630185317e10580a698bb317462f822d190d44be27c8470a25b04b4126512b82e63c06780871ea25307440e7824c98bb08bc11c8c5ca24f1c6c77b87ad02e60d342c485fc9eab3d542ff51258d4218d2891c2a11e0d44861178013086a1b2c3c5871b1dee05d42d38f24a23f00441b0c7930ed610d41b0834ca23b13e428083a6a237149c2e8511987ca0ef41d251178e361cf47834395872a10da88ac17d043d444e0e0906a990b15cc64250b38552071c78b90b2a22311cc127863b0c6d443e1d58f24a1ff15e487f42b383960aca886c3c70679442e10681eea213041406151078972441a7edc3f1074a3f6c1d4510787560e9a882c1c100bd440e2b98c8ea20307240f181ba9f1b3e3421b50ff8ae231e23cac4b10f293f160ae8fc4955b057c556428582be0a125dac04b176901d602480748aaf05642ab4ba989ea2ea2381c15d0e051f5635a87d4a1db0bb487650e784f2439a871c15f21c52ac61618ab086a710641a950d9840a4362333c2d90ccd10ce1e08432955f0b4c55746d78d661b5a872c4b721c9429627b90a4834f15b42338356834b069c19981a4a1170084845508f896e423a554c28f15512ad62918ab48f6f13dc3db47b589ee1ed23d3c3090f4d43f62ce83a696f70c4c5bd508d8626423287dc29d0c9943e614e8102a0870c1c8214a6f8a0e29ba3afc50b0ebd43de14c8102a1eb0b9c281866c8567166c15943538aa2106c1aa83530ada11b2879c325066609aa86cc417011e) (ReplayFast.packedGroup 6 0x1fbc08c82a10cb51b2e6e88565167e1ae41d48dd708420cf4297852d075635c433882a1022618f40288cc3010208b40078c730442012c5da8f050d8e375400e84951a6118f6093811287032cfc6e88d710ac215946ef83810c7a2b8c23987b11ba649846ec87ad06b23f64365844d1986498c78387451e2210e49338dd70982378c9278507067a1ae42968671056a29fc347524f8cd219bc29682b5067a1424062924f0195499e7ec83bf0d720ea2931c6cb167e2b8c31e87b11ba615843d683591fb20e046e88d711bbe08bc2b282a124c625e49338a390cde17cc6f18a350ca60a5c51e92698c561922933c50705c60cf431492658a5a19c2931c2a1167e2b8c31e87b11ba615843d683591fb249846ec83810aca498c283833d0d7214b41d486711bae13046f15263967e2b8c31e87b11ba615843d683591fb23fac15092611bb20e042b2866f1bc6195c2608a4d1bae14b41df833c9fd70a842b286731fd51b2e59f8ae30c7a1ec46e985610f5a0d647ec8dd124c237642398ddf1ae2159421a86cb141e1e4c33987471e0e0a847f5c6550cde378a3d6d2611bb21ec46e98ae308e618f46b8844506a210d43c587ad00163fac60c52618f62374c571863d1ba235c46ef822f167e15842b2911106a210ec22a845d074e1ae41258dd712da25e41c98968a2230d647ec84408f6318f4571847306e60e046ef8b3f1ae244446ec87b1088a110429184cb06791ec66b88dd11bbe18f41b98ae308e644446ec8013045e0d343b587670e461d1c3d881750bfe498c7838ae3087619cc6e88d711bbe08bc2b282a10cde378c32a897924c2092a931c67303822b8c31e8b3f0ac215942208fd913c2171c2d38ddca4c30a84060843b022d44462248f1495c718f41b98d711bbe37441178ae31ba6004c9308dd908923c541a6876b0ece1d1c78787b1222217f2930d26104960e0459f843f0886116426a833ca4c335c45718dd3002618f41b983811bbe37441178b3f12ea4984222834d0ed61d9c3a38f0f0f6217f431d91111bb2110c27c833d0a4e262431986191bc144466b88dd1045e444410f861f1bc149866e88d71045e10fc4b884491bb12b8e6e88d711bbe08bc571843f1bb249841258cc3089a25c2930cae324c637441c08d711bbe08bc93089750196185c1b8896d06ca3752930cae324c6448c21f8dd924ca09241458297052a498407586371a6211f46f0526587022cfc17082d7067a14a40885263887e37646e88d711bbe08bc931926712f2499492fcdd105160a5c14a80eb24be2672933c43124cd498e6e88d711bbe08bc4b8926304920a2c14b829501d6497c4cb52679ba235c46ef822f12ea4984932c24924c70b8416b8116a4c337441458297052a2664075925f8c6e47e2891c5611e9d2b8e31e8dd11ae2377c2b0835115c61abc23185051986003c3d6873d2246045a571c63d07022cfc19e8ae31fd70e0c92d4ae38c7a0d446e88d711bbe08bc60c800b0f5a1cf47f5824f15c647e431c8f070a6a149c9294ae38aca03b407585330a522b8c4b683a912f225a41c98dd68f5b11146b88ddf1ba208bc2b085650e361eb40ba85ff038219cc2e38ddd0b4e25a412580c100bd3fae6e88feb1ae118f631e8ddaa2c744140ba463d8c7a0db4825512192ca25b41ae89748c7b18f4825c5711ba918f61c08ddf167e37446b8856106de11cc295863d1bb2412c6e98f7586ae3dd41aa463d9bbe3744247848d04e247e46f0863d0c8e268a825c22f0892458c21a43819bb60e042b88dd507d20db21c0cddb1bbe412c6ee8dd11ae215c42b78dd51bc2418c246838108e637648908dd2a0971594210841b084e376c2a885610b8a170417386290ade3ce46f04fdb9ae2004c0058dd3070e30625b1c6a90c691f863f081108fbb49649228dd516c60eac2b083571ba60dbc239904b1bb21f746ef836d0a5635c40098b3f21c234c48e5801d1fb60fa46eb833d0766012c6ee8f8f0d0e12e491ac12f0a192d8e2b083571ba60db46b88013167e49148708d31239600747ed8b631bad412e1b6836f1ae215841ab8dd300262cfc6e8848f091a09c469891f91fb6265c4c791cb1bae0d2482547dd9ba235c411780130ac21594224912120661f743658ddd0e460eac91a525d86de496e6ea92598ae2376a92bc3c306a949564a7890b0b4625528ebc44923ad29661548f1287e30d0c1f88fdb14b2001a7d3c1271f4d1c9612d80230e4946761b98f148f2b13c43ca4aad8d6e2ab22abc6b10aad421e1a19086a32f465c8ce4f298b2a3ca2219c58f086544662ca911880570044015525385420462392c0490d86478439281dd030e05ac7e95251824e0442927c2950491493626b83a8a49707747a5524986863eca0f1c1e30499491e60f8573189149166f0856f1bb548360b4920ca4871a0433452418ae6399291fc5731d8d48f62ba8c2aa47715d46f050d38542434c77751e180464782888c449045e17f421a9111043d441e3c9876b220d48e62958638a46f0d0c0034f578d023d5a631c01f18c548d60ba92318ce648c278ac0131e2948ce210833ca46307042e351bf8b3246fa8cac599232948be2bb8eba969b13045a6522d9b4241746cd522b838e13041d98efc969b2d3481652298ae238a2913c5950acd48963fb867e8fb70fdc3ed52238aee3a0a036c25f00d9)) (q (ReplayFast.packedGroup 6 0xafc37889b714fe02e238ec381072e35c46e8857f198608b44bc860b02a227a42228565074e375c59f8561208219a415082d71e26091c6ec829524be0a4c22b845b10e614b484e88fd1ba60cf460c83b3006a37744e884270b8115fe1228a35072e11141c08d7108ce117c6e98dd9002610dc3c58ef7069a15fc6ed4397848a15940a883a71bae0e042b08359088218343088dd31bb20b8c1cb83b31bba1a046f184c1141e112c66186cb8c4e18f432cc305057d0e5e6b881510ac20d646e98013048a0e0430882250c1a19cc2208dd90aca0e9c6eb89e113d2112c2608cc31bc61a046ee91130e3909160a883811ba235c42b0824506e619641ac8dd3072e089430286cb13d227c48398feb0ec51b2e1cb8297070218140a885610cb20d646e982450aca0e9c6eb8b3f076637742e385c11782109c1c4864b23860cf432dc1350a190e5e32c84411bb205442b083591ba615941d38dd7070237446b88613072e0ecc6ee86811bc613044bc822d076a330a1cbc659088237640a8856106b2374c4f0844b072e330a32cc56502a20e9c6eb83810be237446b884450c06181c32c89e913e225a47f584e9045a089c11489ad1986119c22f8dd31bb22d64260867b0ff61ffc37e870d0242225405e810910ce1ef446346598702181c3018445048a0dcc2b28151074e375c59f8d710ac21964661846508ce117c6e98dd90766377478a85c108e6109c1c491c106791966222856502a20e9c6eb8381167e37446b8822d001e25e44c283931fd625b432c8dd9098208843a2873d0de21c6c05c8aaf02e9196622184570d7109162b28151074e375c1c08b3f1ba235c42b083551ba649741228dd908823f9432d84570c06181c66183b3045a37744bc85c1072625b4295841d0679091692e8473048a1b2c21a457b876637721cbc3810c0a0ed2122c78b1dee1f742b28151074e375c1cb84c11bc60914217925d1ae215841aa8dd300260e042228603205a19a46ee900522b217021cbcdd124ba11cc6b881510ac20d546e980130aca0e9c6eb83810be210e44f489d10f160d241d9871b141e377430186070b8e28e44bc81c1045a05c436b81891146013c022883900663062122d25d08e635c40a8856106aa374c0098565074e375c6ed8245087227443c983751baa0db487091cb243a34c2122c38124ba18ac0a88565074e375c2608de30cd2180c3ee4151967e15ec2218dd9048a0e5c6f08b5b0cb2375c5378151067a418c92d4a6f8af6110c6ec839716b603b43f8c0e9051e09b4180811882a314cc0a8837118e637541ee847913f519662b283a91756091459f86588f5b0c2c1364397848a2cfc2b283970f5919661f9833c872f0e042bd83970c66091459f85650cb219a430192590fba375421091c48cb30e042bd83970c66191431c8afd088637646e88d711bc6130451c86030c0a29bc4bc8925045a05ac66188fd019206940d180f921e50e5e57e82450af6110c6ec83ab167e159434a8ddf1bae1a846f1865909821fc45108efb072e0f6c1b88dd506ba274435492328cb3130432c4afd848a15ec59f85650ce62bf41508feb0cde28846f18653147a046429a833d0842106483189d113fe0d746ea4fab8c1e183431b82e1051603041234afd8ce609142bd84431bb22cfc2b28afd0cde26dc6f184c10ca2375c4e08ddf97563e141d44afd8ce62bf46f18ddf0ce62bf46f185650cd20c1c2bd83810ac23eac91d826d05160a44307523b8702158407591230c1e183416b8295017e091a891c29d0c953eae3398afd1bc6159453a4ddf8aca19a42bd84431bb21a845adcd311ba2378413891f916b52bf62bd84431bb237443278afd02260b6c15f8307060218e40768de123f234c45adc47d13312bf632782451ba215ec2218dd907022cfc2b08565060a0afc19582d705b2184c2228afd1bba170c211833d029214d4698826b0c722d6c6f04afd888a15ec57e8dd306a2497257ec2450af6110c6ec8b3f1ae215940098b4d0f5b49646eb8dd517560ea41f7833c848b15ec2218dd9070217c42b084e30a12140428391230c26374c3d68a0f114628e422582d519860914090870d0ffe19ec32787ef136e1ec615f830502251eb63d68dd71ae215ec28091231ba615841c085070c2608946e884431bb20eac2b284c11bc62bf415082210e8a1da4839837324b91eb62a48b3f077915ee59f857b0a92142428088050a0e1eb41de8dd68f5b15841c0860d0c260a5c1128dd11bb215242398565022e0a8411087451e2210e408982d70982091c6f180c50cd20384315849e8af711cc1d583811ba235c42bd865b1bb21ec41168cc3034e374c1d587ac8f6337441d5857b0cb6376423983811ae215843d88dd3034e0d5c6618445001e10d43c587930dda2ed63a38ae38172088453fc11b0fdf0a8408b47b1875615ec32d8dd908e61eb66b88b590d9711143ee465b870237446b884411fca111422d8cc31ba600441168f251f561dac0c486f3016e03bc0238c190336376a2bdc47307562cfc6b88421067a15ec22283511ba63c943b38f0f086a37642438489247637522bdc565167e1ae41d48dd708420cf42968473070237442b084411bb2196c3098669044a378c2608439147a28e43c986530af5196e2b28b3f0d720ea46eb8421067a14bc23986730d96378c26084390f1a) (q (ReplayFast.packedGroup 6 0x11023a6c28f1f711c7e3b787c08e3b0bec0a0461d851644322bdca6314d1123e27c8527067907a605f810283c707a40f143e5a23a2afa1cbd1a902210e061c08dfb1c0211346634381870240f46664381889e112c70f4265852a039a0ccc2c30331069e2858628833309fc3aa41978612083412641518b2629d2078c5650ac235c41c080f1097206642228397032e374c00981510c16069c1ed8419083a17046ee83e51bae40b41d990610ec9069e247925a82a335c40cb8dd300260e5c2a580f1033213e422281a70aca09942478dd50af6448421d8dd908d645ac0a884e08af709942478dd5034e25b40cb8dd3072e152c0788b3f0aca1aec2138429074a25a44be88231bae0ecc1ee90d8891f49140cb8dd3072e06642228d7120c612341b68473233a3762132d2451ae2065c6e98013072e066422281a7083610744b2897d1bb60dd42c38dd502e6418c2468723206637620cbc3970a9606641c0846708b60d4c2479001093606641c0845b091e0e5c2a5846706a6400424e80cd088a37440d380f1097237647898cc3086e1e4c3a3821f05da35c4007878b0dda02e416380b704f61c6c59e8b410c2a09943a687551bb6065c0b9448f834e37440cc838108b637642338cc301e212e422284370f261d1c10f824f1ae2003c3c586ed016e03bc1cb906301d637546988b5b08f618dc85b8974872f066422281a701e212e41c08b3f1ba235c412283970a4e14a42478dd308ce116c6618dd9001e10dc3c587930dda1d1c05b821f01de093c074863916b5123e0cc8445034e03c425c8d71002615ec6ec848f086e070453d457b81e213541cb448f9ae2004c1a380f1033213e422284b91bb211ac5b683ab20d50e5e078819909f22cfc19e424589f2148c19e419981e206646ec84cb048a06646ec8ddb072e1c7c78285711baa123c0d38dd1043e15ec8fc4397967e03c41228523067a0e5c0cc8dd91ae2376c0d383810ac205cc0c4819b183242742bd861d09460e14022841f06d9187607c80fd0c9618442bfc60d05c6091a2bdc245091a412a152d11106ad06666b88ddb01e209142918473034e12e41c08b3f1ba2158421784390f161e4c38d87470442087c176824f0332184430684fd05c60cf41cb817502e60b140c4819b1832427414a824701f234c424f825f0c6a15ec32f84e08333069c6e880f10972091423984390f261d1c10f822105da1e2c38d842f1ae2376c2918381167a2d0459f82a509fa181419e857f053a192c30a862b13120e5c0ba8173058a065c0cc857b0eaa1384401864f0d310e5e6b885610c390a9617682a11ae2376c07882450a46069c1c08b3f1ba215842b28613052e192c30a862b0cd6378c1528397067a13842bd81730c3b004c7ed83571ba515ee12280f1167a2d046b8819b032e066460c87550e9a09940668b5f070a0f8c1b64397834e03c46b885610d5e13fc27d8dd3220a3c6a122c0f1167e1584122857b072e49646ea906306de0cf430b86bb0d5e0e3c01d80588af715ec0784245a2c210fc6ec857f048a03c459f8cc3048e2f0419082e10c3a1c7427d913906791c762b08359220a374c225891e8c3b03c4293852901d22d6c13586388aff069c0788381167e158430980c912e2215c661844b015a374c445835706b20ba435d83d509b24202122c43f1bb20e042b0857f0c22191414882448aff0a2c14b8637048b03ac5ad41a78afe09146b88dd1045a330c11280f1167e15940d386bb074a106c19e8617223a032a0d3c57f048a35c40d38dd3002603c459f856509b6133c6ec833d0fba11141f2916a8aff091426b80f0848b15fc1228d711ba208b466180f10702187427c845f09c118766b88dd1045a2f1c661457f81e2148c2bdc525072f0dc492d41a79ba209146b8822d198608940788381167e15842b281a708ce184c06583590ebe1aec2db8525223509161128d711ba208b466183b502a303c425c8381167e35c42b08565088a13e4233845f1ba637640098b6d075605446ee86810b82091419e842b024e0162122c4d901e105461d583b3237e375a078c381167e35c42b0856502a20e9c6eb8245072e1114078857f19861194233845f1ba637642608de30af6089430786811bba0ecc5ac89ef24b211cc30e8dd506e2378483191788af715940a883a71bae03c41c083970afe330c22f8dd90982378c6e88d7108ce374c00982450ac215ec307866f01820a848828aec8af715940a883a71bae03c41c083970afe330c22f8dd90982378c2338dd30c161a042bd89688aff37446b88565045a15fc6f1871d0de21d143b18a5f0ce11d8e38e86ef0e3e15fc6f18d71001e374411680f1072e15940a883a71bae0e0459f85610ec60a848208ba512d237741c983b312da05d46e985310b4a0d5485a842712f91d8e38e86f10e8a35c48578dd08e3b35c40078dd1045a0e5c22280b914fe3c2408d8d71001e3744116815122c515fe6b8800f1ba208b41cb84450afe1bbc7828ae28aff35c41cb83810aca05441d38dd701e213046ec845b1ba6374400784450e3e1d9c8c9834d0b02376a078c397088a0e046e88d710afe330c116800f0e3a374c22d8dd9086e3c4c3c580f10fdd1c7638e8381072e35c46e8857f198608b44bc860b001e05444f484450aca0e9c6eb8561076637742e381c105be2f040ba83230e42) (ReplayFast.packedGroup 6 0x58c0b081670a9e0c9c56d80590756019435f84b90d9a1df41cd816702c6018c02c83ab1fc6015c52f8161064e019456d86cd0efa031c78f874502220a841978164818f2b6c0638b8682cb0e84581406580ca005c011806302ce05941fe8fcb15ad0cd62469048864f0cd452a8326866b0cd4031816302ce3f8c197433580c62adc1ea8b54865f018c56185b2864f0c9c569800f15990c9e19a832f06720c9c57c417b89822bca031c17b14e2018c5cc8ab702ce058c53680570792297a031c063085e16cc53e406382c2058c0898063066a059c19c81651662002c7e08adc80c72adc1cf806315c22bc2031cab7073e018c032801d1f1e11cc23d83711721009623d80251f1d15562b48f5687fb0194011802516a10e86110822d1665031e538839a80cb294c03280c7162e059c0b18fe3162605ee0bd8ab6822b163419f8f46818f031c1c88a7c818f0e44032854f0ab229041fe8ae707422c5420083dd1f2a1dcc063855514e204541c8816102c60444550816902ce0c9c02b86670acd045608a8771036a454a2aac16102c62bd21d0ca7107220ff41d08a4107361dcc54180c780ca2c7c1c880c716420cd40b38163065e15642aa8339064e15b458d8b0f16260f6485185aa95070d0479f43fd87fa01945414a4194820e445508065018e48345904a7189723c9a520c065018e2c842b48b0915ce29c47ca83dd162a0d045204a7180ca2c3c5388b130026031c59086810ad21dcc38d8ef71e4a1114309822523d205d2538c065018e2c842c890d4818f0cd419785f10492031a536c16102c62b92063c0c714a70eac55b40c7990e031c0328a53162617c42aa8af708e205ec0b18165153e29c40558a6c818f01945298b1302c60594222844f018e2bda0bdc17b22a5294e032816702c62b3c5738fe300b2454c5848a52959f01946438af715d201946438af7161e003c0b1816700c22bf45678eef0382015a567c06502ce059400a8021159e3f2c58a4afd82ce058c7f183a095d308e45874ae589b6044a09dcff502752a0e5418b1087430194573804b162d019603283a095c7007c79043a1968e0e8459c4173802605ca53eca5f22a50196032833502c20c9c0b28a7d01d12b7e1168f0095b705840b1806302252b0e0b1816508ba031253ec0e7092209b22b7c00b031e3bc2032c06506b62d740b0816501ce03a4239824f14f901962b7824f00c915be0b0816501cd01962b7816102ca019453e4a918b1a2a4253ec16102c6044456181128adf2e8453e856e9543153c0b081630aaa0d1456d4a7d82c2059424c80e894f329f455080d114f129f606a80cf14f92b6e27081128adf2ee42b78bb2955f0e4c7c74a838af22c5253ac3ab1df9298620085d487fb059c0b083fd0101297e5298ab68ee3059c0b0877114c1294e0bd8339065e074c1ea8a5315ba295619a8167067205947e04a5382f60ce419781d307aa2e545bb804d166207040b3816100162d2c00c8fd31e3e2bc439b90c68b67153c0b081630aaa044c08882bd09c105ee2d9924902f516ce0bd8347079315642aa81cd07b105ee0bd83ab065e0ce40e983c914a5160600d914082f715542ac834707220f642dd85b3039a07041d5832714be43bc2ea83db02f62c9c59590d115d105ee0e08335065e0ce41938a5502f62d0c56d8b7906fa2e020bdc013150641943b9871b1dee05c41a5858102f62d8252fc16702c202041d585590aaa0d1c1c883d9039a07041ed83fd15ca07545418b2b14aa0cd41978339064e2b6c5a190ad16f129560e08a5494a707045998a5314ab059c0b28ef894a72b7c5998b5716f20df45d64a5188c60cf23a7c74f0c8126de2a190810ec619b2394c729071122ce86d8f709103140c19e48558c6e1a32428c2950176040a422c66116f5204e13b821d047d1ef6235901f08d91bae25980330b121bac04847678726139c3ae87078f4613122a2c35d07c10c5e2a2831d062e15042f1905f0d39055e383815702b2056c43f88808e0f1c1c1478a7a8e0f055c0ad815d10862114003419f833e1c1c3f4415791660c2c0ab828f14e9055e0ae815f02ae02544098811000d055e459830b02ae1ef404f912d0ece06ac45987bd013e0424027830b02ba217c42a800703de214242acee9109e06b4429485190a206b442a485f90be218400347bd91660c2c3b381ab02ba055c0af87bd008229448758a53035a042452a48b382ba22cc0ac8f7c91830c248b7479f8f3e19ea459ca5f051e26dc459812d0ece055c0ac809f0ab609341848aaf118206b445b4aaf82b21d9c0038849035a22d2459c159116526de0af8159009e26da52fc15f02b226de40b89b6918b230c4628006916722c44598006909322fc46080068ecf056c0ae8a5f0ece2114571476795fa21243b38109155d2bf63b3884915fa04245e14afd90920c2c52f81570f7b010414687bc9093057452f815910922b8e7d98766955f165c02781bc94ff142c3474a5f8ece0a3c52f8a7b861629d606f826a94bf0a3c0b4815b02b2297c4408169013e013c003855b0ac606f2537ca6f172e2c142278bb694df29bc580844d173929be224844b161529a65d18b1908f62ec2440c881000d298e2b19166837f0adc0df4a5f82d2057c0ac89b79032001a3eec30b242d1ef6172824d041e08440204767967a15cc5bf476388ae))))) (q (q (q (ReplayFast.packedGroup 6 0x27c0b9473d8efe15943da8aef21820b5c32d80bf0ac2183414b84fb0cd20c1c0638ad1026a086402b417982d203c457a80bf15a2196c2b087b50c1a0a5c3bf856515de430416b8247018a03bc27d8669060e031c15087ef026a08947a78057011208641058215013e495439f818f02f230bc39e82208e7f24142d189008e7b05a4078873f0db605cc6188037831e002c01b41738e7a1c6c0b480f102e62bde0c7819118692bd63bf85650f6a2bbc86082d70cb602fc2b0860d052e13ec3348307018e2b4409a82250a9205a457a80f11b0e17ec7a783c700ae025c6c88d891b1a0864105809f18d2012c92a8c03003e06040068fce95eb2bdc57a877f0aca1ed457790c105ae196c05f85610c1a0a5c27d8669060e031c56881350a9217ec02b80971b4208641058c6b03ba495257bc2250efe15943da8aef21820a8411087410e662bd416b865b017e1584306829709f619a418380c715a204d479181510aee40746384af58efe2bbc27d865b0a9217ec1e38d7f1af205bc0a88d8295e717a42e14aef8efe13ec5688ae7022d1fbe3bf84fb15a204d457787ee95e33f5c8524ae782d22b9a577c1350cb624b4568888505aa1dfc05f85610f6a183414b85f109c6159432790c1214a0b5c3ff82470e1a433a3f7c1690fde2444573c2d70f611dfe568877e95c3435c8524ad18cb602fc2b087b50c1a0a5c170812b048d1ed6125812b0f692b3e0c88f648f6b02fc12580c5052a092416b877f0f2f13ec08b477f826a017a32dc0bf05c6142c32d824b229a092233bc89b06922252129c03f034104d612981350cb7141c28586870ec5094e05f824b1ea20a548a5413585be02fc2b0860d052e091c09a84b90cb615240b482530bf64552129c67702b6114c05f82df0ac2183414b8247026a02a42f884e30aca0c940f88211040e083c3cb877f0c961ed450d8a430d6e105c12985d30c5628aa3dac1690f6a1c2c38686d50ffe42943278655057e239c4dd89a9082e00cc049479782d220fc3da870d0ffe42943278655057e209a3bfc0bf05be15843068297048e02a409a84530cee081c192815b0a1212e42f881690efe1ed438687ff15c242923bfc561017e3d3c2f8855109c6286c52186b7082e094c5158ee50d2715942ea46778a9217ec2848453114e22ac35980bf11360b7c2b0860d052e091c0628135097202a42f884e302d245547a78053064a081c107881515a6221c441815f082e094c44f86771122221c40a85510aca192c772862f0c56225c041888d0cd201ac0bb8c7e8cef220c40a88a706e600cc2c38045184a1d340bb888c88a705a410985bb22a904d633b81350a1213ec451413585be02fc2b0860d052e091c05485f109c60d6409a876300b2031444d88950b3e1a4c22988908cef0b7c05f85610c1a0a5c12380a90be2138c08d80c50cee28e450d84fb0d5e27c43b180590b3e1a4c4eb8453895a0d243dd84530f2e1dfa349c55100760e3a33bc11b05be05a436b87b50b3e1c348aa87ff0ec60c9485284fb15c1094e2888431094a449c3c840bf8d2613e41298acf0a0a140c28085650aa215242b08ad1017e171c2e085f108ca181c5e082df064609d4149829505162b9c45188ab1086220c454888d15a612dc33b87fb0da61bf484786430c2a187c2c4889f1122127c1c780cd005203d2573c5f109c615940b4815b15d22bbc4f88a3914921ad425b811715ce0afa577c5f109c62b72574c87b15bb0b5456bd0d70cfd1a4e28285010b3e1d8a05fc24b017e02a427c8acf0a0a140c28085650ac205a456885c70b820b7c7a88693064609d414b8ad715ca2b74439887b0f6a1c343ff87b70c9e195415f885e95cb05a451a8a490f6a1c343ff87b70c9e195415f89bc95bb056c2b286b5096e2b944f88a3915ba2b9e32786690ece17245024add82d22b72572c1690f6a1c343ff87b715c3193c56ec2bf022d2b6e0c788e695af138c2b28169114622ac44a8843110622a4359815d096e2b4c56b87fb0cfa0b2444782bf0cd21d9c2e488968ecf144c202876695af12dc2a886fd01ee00a401a838f11212b4e0b4864f0caa0afc4474ad18a0a14043b1c16900b247f402f425384a61d8c1254acf8aa215242a786bb04952b3632782be95870cb41998246957f329c669825b19e92ade6128c5704ba30f2550c15715aa2c940c98ad0953f0a1c2c28640953707e48504a83840a024253ec45d00c529c61b8906314db14940b0406581d201940764a6b828a03a252fc11305b60afa1cbc2b1072d295607c80e894a7294c6028c1304622f8a529ca53187e08e45f34a53845e08b45f54a5198aa303c1178c3c9483164c54d46bd8a560d5420c86bc938b1a1c30948c180960f745de406380c610fa440c41b084e3ce2152c9c3138a159a031c06305491dc603188c083c7018c0f146bd80c63dd235dc06314a11ae60318880832f018c0cb43e580c60f92310c063157d123e031848e848b018c122461d80c618722fdc06322c916ce0318a6a8b57018c8ab43bd80c60ef22acc0632251153e03190b489a7018c84c43fd80c642721e4c0631fb10e860318aee873f018c5cf433d80c62e0a06ec06301b90ce603184d2865f018c35e432780c61aea126c0630d71059e031862082cb018c7c2416380c617ea0b0c0630679031e031824c80cb0a3c08340638ab2) (ReplayFast.packedGroup 6 0x138c11c80ab15d11cae395822d04723a62395c7b51a2d1c7e16c87b08bbf00b438f85df0e5613e44518501012e222c45582cf0f12085c271856102d2068c0d2832304ea0a3414d829900522b4c44688a90c1e030c421867d0bea12dc02c80950ff607bc62e86d30dfa221c55380f503ba097c6f8472b9156085c04b888b0ac2184c44d8ab30e5622a43fd8283095e1bf40d181a5053200a442180af01ed177e016871f0f12025c44584fd0a06032c2ef87ee8f13085c56b471f8a9215842b287890e3e2b8e2fd85c08e3f025c4458789005a2b44280871f15bb0cb456bc32b03452b462b0861301960f7a38fc09711161e2445582cf114e00b42718ad10186032c232829909f2228c38f87b1111e195474f822f1dc11c7e44a840f11561594327866f0cd219f4183871f0ff92b464538895081e025c445878911560b3c01684e30ac215941ef85f10c26183c33f84f905361ff4568866f0cd20c1c38fc0c704121c7c4434ad189f21fba3c4c0970f12222a492c68b0fdd00b604b802d09fa140c06580bf1116220c2ef816b110a0b9c3f747c385ce05a42dc873b8426074a05fc5610a06141c1ac8097019613f422087c312e225e405f832d0666249434186850e761984089898915a202b442b8103155203844ae89750c7218942188edc95a333fc8d38d10924b13f43f7c7b1022d1f0e04b87898a06032c27e85df0e760b743d8473b89fa045a2efc6830d0a0f7e1ef822d1d390f7e679822f1a31063667b822f1a3d02fe27e811709fa141c0b482dd0f621a140e9805e805b025c01680bf0a0213e43e183df130a222c46f82d502b6062c0c681910bbe1ec4382c2d900bd177e04b89850d66138c2b2864f0cd219f43fe88010ede402c0ed89330b96177c4be43df8f8602fc27c85010aca447401684e30ac21cec0c5818d032205ac38285c7125a221448c892502b60f7c492892d0aca24bc33486511d3e08b411786d687bf0b3c35984e30fde24a42e585c9121624740ee81db0a2610141c9900b0f120f7a3f7c2cf081e177c79787c703b61fdc485867f0b9e08bc48e83931d0d1c1627185610aca05a416c87b100b2193c334821103a617043f7822d045e08a456b81230dae1c144f88a390f06172c2e4895515a2281256bc5650ac2170427188ab112a228c33e87f50f06172c2e48887112e2b460ee873c8fdf15942b085c109c61fbc44a88a31d0a17241c988968fdf15942b085c1059a048c38687ff0f6e27c451c85c91d0a0e4c502473b920a220c167805f05b21cec3d8c1690f611f0e09a80be8e7b144c0b9c40507260f7a05fc02d012e032c05f81730e7a23d44b881910f6b08bc678479985d61f0a39ec173017e025c065873d19e61cfc674844919de1dfe26584408e7f15841e883588e7b05cc05f809701961584309802d09c608bc4c2888b11be1acc16a85f3031606340c789810e7a257455c8ff30c5a25d44c484a502b6025c27181210da21c3442b831f15520bfc45c473d831a062c0ad82d50d6609547994173817e025c2b086130472261439f888a817f00b404b80bf02e6237c44180b311e905ce04b80cb031606340c881730e7a26140598a1a8e7b056c04b84e30d660b5433f87f510021e6480582eb0e7a08b412a897112ba02b442b80e3051e2aa489b857912ea09b445c80cd0a3a129430a84848e7b15843098e9882e7064404b85610c26222c1168e98817f025c065802d02f2025c2b086130322345a016c097005a237c48282cf1106138c56b8239017d00b604b802d02e608e44c2888b0e7a17c404b873f92e217cc056898121f6215a39ec50109f2017c08b84f9012e222c32cc16905b2044c32c8097130a0b54271873b8c9e2aaa0b9c02d001e15442a485610aca05a40b98445223a140427c873b02d608b46f88def1bd2153c08b81130b8e17040268de505420b6418281b1057e1cdc33487691bda0d342e4837506e60db46f3473b812e138c4c28add1115196e16c811682e702a404b85610c2638ac6f8822d12e205cc40283d1070105ce04b85610c260d6428684cb070105b62b086130196334a016c0bf005904d627c8116817f025c09a8def19a20ed405f8501220904d604b85510a9215842b285fb00be17040e081d1042602fc66283b501861aec88e84f91bca37a40898117009a0c1415081b1018e1ccc07d80ff1a6640bc60d40bf812e138c117898511160b54090870d0ffe1edc1548afb0e7606c2016c5490ac2159405f85fb00be07040e8802d22b61702016c0970aa215242b08565005a334c309854f088a447427c8cc71996045c009804d054206c439b87691f0e333a016c0970aa215242b280c30196119435d8445223a13e47008e190226045c009804d060a0a840d880c70e6e03fc3b48f1f185200b41a640bf812e334471584650195025e2b08565017e04d432d87b50c1a0a5c3bf84fb15de430433482d7060e031c579813515a21dfc2b287b515de430416b865b017e1584306829709f619a418380c715ea05cc3f781c7048e02a415085f1044a0f1c02b8097042a027c0bc816d0e7a37bc70b8c7b184e0884026801520511cf60c78c4d17ba01345714179920a1b5c441417395ea1dfc2b287b515de430416b865b017e1584306829709f619a418380c705422b4409a822502d205e439e85c31c763d3c02b82211c8e)) (q (ReplayFast.packedGroup 6 0x141c04b85610a02184c1178509019605b427d83ab005a0f4c119423595e20482119c04d038e08b41178d01232e15e4684811720423dba0c6c02d038e05e4116822f0b3e025c2b08455046608d41ac86130d1634041d984c709723bf415484d10319131e016859f08aa48d211ac02d0b3e05a426641358a0a04d2119c02d0b3e05a4266802d0b3e11540bc822d045e025c2b085650c261a2c9038d0e82f300b42cf8179046a08cc11bc50708a908d60bc80970ac208d428385090a02184c4b880cb078e0f4c7378ced089e3a2211ac02d0b3e115404b896902f200b42cf856102d226142d085a712fa243410981d306560b9416c888b00b2045c27c86af0c2625c406582350a9e33b46748cf5046e131c33a84491d29153e04b800f015a215c0838095007625941a48de51fa6320211ac1691c6238f42278cd882f300b42cf809702f2153c38f8969046a24342d3845513091c7e04b856102d2201428385090a0238dc3098971019638f42268cd88a9f05e4016859f012e15940b481c7121a08d41d584fb0a12045c15082d914b6074c1ed82070426175211ac1690b3e025c2b0896908aa0ecc4c285a112fa084c0e982e505b2045c27c86af0c2625c40658ce91cea113433a8e71099239e20bcc235005a167c0b4845502f2133627c850500be01641088ae288ab05a4285805f00b20b9c3c44179846a15841ac802d012e05e430982391cea0ecc4f0844b01663a4444a84ff088108d6016809709c615840b483ab100a141c284850102f2184c11a800f04723a4471e8df1038e3f4c22a805307a639d42258baf10660cdc44d4455923e02cc442423382f208e404b85490ac208cc2808613077a3a22119c179047200b42cf80970ac205a4119805900be08440e982d908aa04d43094455847215949038e888467025c2b085650a0a13fc30983a71d1105e604b81792262025c2b081790c2600b467a82330cea17e40c68f4f19d208dc676854f076613ec4f042378a9215941de84cd074d08ce04b85610c2633d450d8f4f19d211246778805088227c426383b319d905e6016856502d2111488e850109f205e411b8cd919da1c7c6748455046633bc33a84c114711c7e02681c70766177c4f889e90eca195456542378c9e13e428285010aca447401685510a9205a423286bb08b208dc33a89f114721cbc71a81c7125a1c7c08b472f8766130473842379cea3a2474883b3098227a20bcc565223a05e411b8e8908ca33b211bc23309f21114016856502d2153c2328e3d1cea08dc751454f8aca05a466c8cf719d208de0e3872e846715442a4854f0d7633d20bcc237046605e48ee8cc48bbf004c8164179805a05e427c85050a02159488e84450aa2152427186bb0bbd1cbe337804d00260a840d8872f2059177e2ef8de90e7e3a323ccc0590f1308440e9473f82a247ba2efc5df1cf205bc0a88e768bbf01340e38013076640b45d788950eca1adc0ad81210e661c340d88a9b035d05e627c816901e239042bb81511c7d00b604b85510ac215940b4802d01e2177c3c4911d0a02140c28284f90e7e02a42328459018605e41178e3b1c6a38dc2e085c704261e642608e41022e044c197829901fe01643e58c2f00f2063c479839311dd1e662b285610b8e17041098233045e05a407888a3147217d451a8ab3053a074447e8b7303161e620bcc0a902d2395c72f81791cd613044e241798aca15840b48e670b8e170410980a901e219bc33482d9060e2b5c06380ff186e063c0bc473f8f1213e428285030a02159488e802d0bbe05a407880970ac21cfc2e085c7042626dc116822f19ca3374307845719be27142608ce7022e0cbc14d8179032233824e2c8a30dae28e24dbc02d02d246f40784789805a177c0b4868b0e7e1e246728e3d047233623c4c0970ac2271239fc169231e38ea345c0972261177e04b87892262025c3c489710ac205a439f85df0c261a1c34185070d16338c4db83591cba112c723473f8f121dfc04b878912e205a4553873f1cba11346714aa7a3ae390c2268cda8f13025c28085030a0a13e4572888a8bbf05a473385df1cbe201426584410a0a025c44585610aca140c27c85c70cb2045a2efc1691cce025c2b085650bbe447428085030a0a13e472b85c7111625e426086590cde39aa2efc09702d225c439f80bfa3423922016c12f012e15840b4802d0bbe1e2456880bf019625c4553820f03a63d3c19582d90342045c27d896900b22b5c01e885712ca02b41a48cfe954f025c3c48aa7017f177c05f87890a0213e4572c1170cb2017a568c7890bbe02fc2b0856515a2140427c85c70cb204d4568c5df017e1e24016809712e2158430989850a9217ec56b8ad0954f25c42b085df017e184c4c2802d154e2b465598857130202b42f986d6954f025c3c4802d0196415c4b28299020e00e44118415005225c42b085df017e184c4c282d509c6243455981c31302024c2f992250dc51e262ef80bf0f122a9c04b85df017e00b40b48ad10a0213e402f820f15c7196c0e94ad78532017c02c820f15a700e40d04aa78a9222a62b0856515c51e2601682170f121ed614c81a28f1300b410b81a30bbe1e2405f887b005a0a6c52484b701560a0416684e30da200a40d24789805a085c2ef80bf03460c8c195829b05321e2436b85f50bf2285c27c8ae48f13) (q (ReplayFast.packedGroup 6 0x54c1388d5f04b6266432c85270a52174445e820d01a207bc42d830324a2040a32cce830b5601342b28443133a3afc2608f4b1d9a0a84352867082a705a42b2857f0a6a054c2e3d10b0ba116ae0b4924101e115fe2b2854f81d2132c07685d90a1b0a3c282c30d04d9138e10481ee899f197c2e044cd805a0dbc1b6852b07d20582265c0e920aa03b2264c5791abd131e2bc8d3c890f10fc291844088c3121c1b885250885115e69e85731ad508de014802f046d115620884f3011e19f43fb86e287ef004c7cd817487a70694016803905320f260d18161041e0f1e20c805a86cf00a40c78237834a237a119c0b3015e210a115c41f00b1076e5248a1b0bee26120e2c56104960a542bf412b805a10841c4812b07b105e66568cb317c632e41be819311d504d648089030b0623aa095c02d084205842b283ef0b560f241b84123808615840b4915503a6030c19582e7034220fc4eb860f130a24140198a528163280c1ae89d4812f0b7415f402d805a1404282809700be159401685050a06140427c812b09c615840b682d90f62167c2e0864f0cd202c42e48123112e22ac44a83930a260b3c1b34123816200b428185010256138c16681230e161c343c087ff0f6e27c45028393080a0eda058c02d0a0a140c27c812b09c628e445182cf1555025e09a802d805a025c2b080b10a0e13f428583590882032c0bc818d038a247c17387ef0d0a11520e2c0b10a0e142c8824179816213f42858178816300b404b85610c2604bc06580b10efe3d3c0c640b1825600b404b85610c2607146d1812f019632f411584e31436226c05881db1b92169c4f084fb100a0f1c5078dbf1b76130457041db816207042b0856507ae171a058c12b012e04bc06585610c2600b40e28cbd1436368c11584e3016219fc3ff870d0246226a058c91f03b6176c0958097025e032c2b08613005a071465e889b015621ac0588d810466167c22c8fd31e9e0cac6378dad020e2ebc04a8ac683b704ac04b812f01961584309802d038a32f444d80b11436368c1158d810466138c50981db123e08dc2d08fd313c2014c19b8832846f00b404b85610c2607142b28dc907ae17020edc5610aca07042d185c31b91071604b85610c2600b43bf812f01963d3c0c6812b143617d450b83f7022e071411b87b0838b04ac016877f012e04bc06585610c263d3c0c68a1b059e138c44d81230e1a1ffc1fb850d022e0f5c1e985f5142e056c35982330aca193c33482b50cfa115c5098ab311ea09fc22c891f038a0c7c2e581db128511660b4873a88af05a42d1891f00a6074c4198207066e07744a143f7805a1dfc04b812f019615843098f4f031a0fdc4d884fb13c208cc09584d1099e115c22c82310552330222ccd9b1b420ecc6cb4457825600b43bf8097025e032c2b086131e9e063450d82cf09c6226c091870d0ffe133c1fb89b109720f4c2fa8a170466167c3db8ab3055223d46ce8d9b196210dc02680b10f2605fc36643f78efe04bc27d805f012e032c1e9802d0ac2184c7a7818d0256286c2fa8a171136056c16786b30466138c0b482d9156623d413f84d102460afc38682eb06060c7c0eb894287a704ac0168d73046232b211bc32b0c9908d61188da08467025c2b08613025600b40b48d871b2608c48988cae825704ac01680970ac2141c27e85030a160d642208971019606340bcc683124904ae01680970ac205e430989710466142427f8359088204ac0c64233812e05e44b885610c2600b40658235046608dc35784c9031908de0bc8097019625c42b08613005a110428683d3031908ce04b80cb12e215843098985005a08cc4bc84410a1a1ec4089818d06420cac1e88237198237342268dc2846f025c065888b12e200b43288989046e215c0568cbd0cea32ea11bc54902062aa4070864d10a908ce0168561046508d604b8179019625c42b08613005a045c119c6af0996063685f8da91b7e113c65b417989f2141408b80970a0a222c28084f90ac215940bc859f0cb2171a0bcc5050a02017c0b6c16905b21e62016c0970aa200b42cf816d046e26140bc81c7121a0634280850512d201642d082111ee225f20c6c169005a167c0b68097046e05e40e3890d130a138c2b0861312e21a2c7a7818d12d213ec402850900a60e04445882305aa045c16c81d3040e084c499897d03ba0cda0c6c02d0b3e05b404b823702f2071c48689850aa216848d2897c82f305a40b680970ac205e44b488050a1214043098971019606341e98aa6831b397c8d083d31c9105e604b816d130a00b42cf85510b42169c4be91a5121905b61fb868b07ee08dc0c6823302da05e41168229045e00b42a8854909c605a422285050d76119422c8e49046a397a1fbc237031a08cc0b68179045a08a4117802d012e138c2b0816919ca184c2308457088a141466d8cdf046b004c1d98b4d13e208d444a43bf9fae048211bc02d0b3e08da119c16d02f208b404b856502d208cc28384fd0a06142c1d380cb19b908ce0b68179045a08bc04b85610aca05a40c68233223a0e9c30984ff01963392119c0970ac205a466e91ed1cad06360b68179012e15840b485090a02032c3098ce482db05e4116822f005a025c2b08565038e063427d85070a121404065816d0c2608cc68783bf0752465c7e983f718b908ce0bc822d031a) (ReplayFast.packedGroup 6 0x1f340bc467786da15841aa80e7094219dc027873f0f221f4c89087ef11d627243ffc915015e05ac0bc47ef8ffe0d7447987ef12391ffe47c89230fdf00d40b58bee8fa712843c887f10fdd1e463ff8999019e233239fc0e706da15841aa885b10c6219c435886f10d2211c1a4835d01b2355233bc36d01ce12840b481130cee1cfc33182be8cef0db407384a10ac20d543e987ef0fe215ec3ff87910ced1ffe06880d511791fc66aa8d5d06fa2fe23f7c4a114f223ac4e681f91a4e063c5fc47d386da12842b0835522421d743ab878902f229e447589cd03f21f360c78be08f2b087464f47898f220d7447989df0f1227da3c8c8f9141627943c4c03506921e523aec891113e0d7444b4757815e02ac44d46778ac20d544488677113608cc67c473f90b6215c433886b10de211c42f884309da08cc17b80d9058e42aa37cc0b3005a15842b2816906560c8c2148161071a0e3c1b883590a4614bc29686030ead10264bc88b90e32258211dc9a5130a21ec51c88d7137e22ac27582f7019e0b1c05590aa816719142f8802d05360a5c148829d04ea0cac19980290082011c21481610a1e02cc301823b0e7e0e241a3835108b61cc407587890eba1024515887b120a035425581f901ea05dc37c89550e1e3ba403b806111ae0bdc0a14409808e01041958333059e1e44204886710d213cc20287cd02d2167c2d085a71eb2074c533479193f6279427984050f221f3633f87fd0f331e041dc479182d20cac199859f0b42169c7ac81d3152d10260ae802904ea0ccc06a84ab03f203d437d86fd0fee102427988ef02ee08fc49e44098d661e4433f859f1eb21e644ef840913d91e66202840f14011d760b4885b132626944cc899502ba13cc20286b3059e12ac3ae87f70cfe167c2d085a71eb2074c54a47898aca05a419583230a4a14cc29887568e7f00b40238041085205842308fd508d61cfc061477f8a5e14b43abc6691f211cfe027805120d508ee0168047008210a40b0802904ea257442b88df130a08ec1c4823f12661cfc1b889750a62439c4c4473f8aca1cee295852d0bb108fe04a8ee884771acc42b815d12ba143c01483510706116c4b4873109e603ac4ba80d5095603d437e81f90f2205dc202840f126625b42e6897c83f334dc69e84791a7104ae01681610712118423540b3805a0a7414d8047008210a40b080290c8a17c42b08297052209d419583330646184c24380c902560d6404a8ee903f202cc11f823b12ba24cc46f8177204a380a11dc04100521cec42d823b11c51cee384873b015e340c12e8ce88e77212c0bb88528e1335d4663822d1bc902ce2f88169023613c402f81d30d020afc15180b3059a04843e6870910b6217c7a988128547215c8bf8960847f011c02085f10aca05a411f895d1266237c4458177009e03c448681ad12c20afc2aa86611eb2174a11fc04100520a8c471884b11ba220c0ae84b1015e0bd402780f711b61bec38082cb03e63d7418f823f15fe097458642a38476216c421885302ee013c427816b195a112c6bd423b82ba12c405780f70df61c047ae823b05960a8c39a8177198a08a4656423b848205ac15181f504761cd6487804f11190a8e485804f110d08ee0bb82f523a507e606480410052265c4b888f510d627844a1815d03ea05dc17a81f91136013c48f816b05962ca415141f9859a02ac27a812115fe3cc43ab412b8ac2184c0168047008210a40b080290be205a413a832b0646014c02880951dd21cd409585b70d020afc0fc88f51096237c46d888305961f320fcc73f0e76221c44688851116229c421888f03f205ac119823a8e7713c43bf87cd0e751dfe16382d1059a2a4a39fc943132e25c448f8a1310d6226c4d881f9015605ac11dc6b702ba08ea39ac0c9090e011c014834707061cd439880eb0e7e250c4cb897110d6282c44d817701561dfa39fc0eb0e7e221c446888b113e210c0bb82330eff035464e473f89e21e5439dc857109e08cc0b587d28e6b23d4425879511051cc629780e709411cbe19585070842058414886470d1e18a435186390b6e14ac2e8471f854e148438f4505851a141238fc2a90db304fc36c869a8db714742908a2e892b17dc141863e82a702ec1234037806e1494299852b02a612540768456892b1fc413841b38602414a0a9c0370a6614942d581530af212540d983f91d0512560ee83f91921054e1ff803782a6053401b837102a6021c26584c7006e054c04384cb04e2075424a80610a1e16ac026825b117a3d2c17882a10552050438b880d0d36269c345c5270231125601b83710e1900de0a985230a5e021c0ea8037036615cc74d41b38b56013412d92531e9500de0a9852f010e0754040820b0a5a148c2d5804d0aca1a2c338866905420c0c16e81b31ee61cc439b873502261b6c7888f0508ae125401b824f0af2088c74144c7898e357a01bc0890a5e11cc24a848b01ce03f407780fb052a0a7402886e3006e1c362bc8e828dc715e475f40378ac210d4110844506b2184485f8a53003200da345c52f0a461a1608c867582d20c0c52f41538aca05a40a985230a5e14b433a85d1041a07bc341c303023119d60a9852d0cb315942ec41538af216ac2b28371192207740a985d90d4a149c76684431296130475f41538b5615e41b88c9103ba3a0c2b281691dd2)))) (q (q (ReplayFast.packedGroup 6 0x2044434840b09e6219c33b884f03a601541ea83cf01860e3c384877f8066218a33bc29d00c604744348811081613cc433829b10960a5c42b829110b602cc322856102d619dc3098b7506da218c0198887112d19de14d829d00c6212c14b8857023a21a4408840b09e6219c148885b0166191430180c90cee1c2640987348cef05ac016803310c610840b08677090e1c2233fccad032632e2279c29d10220a6c425829710ae0a4442d80b30be209d4195833306460eac279805b02d2074c3e1859f0d0221dc15f885f043a0bb41618735155a066c8bd44f3902208040af816904ea0cac199887b0d660b3c27984b1109e074c2cf867f0ffa200436a900b011e0bd40308ee910a512c61d5843d8382016a031c29b0efe23cc08e881b08160a4421e80b30c8a158414e84b100c623ba258c29b10360a5c46f829111c6057405985f102d209d4195833306460eac02d81d30f32180c34087c311ea0afc48084b109da239c35b820512951e662cf83ab0ac215942e0879912091dfe3bf843d023a02cc32285f10ac215940b4829705220a7413a832b06660c8c0178825104620c4441882d00b610140e9859f136e180c41f85c10f330b3c27984270cfe0e3c3fe83470f3126de411815d0ac205a430988330d021f0c25884ed057e20ec41386b70406252e176901091071584031c421071e0e341a880630e120dc23bfc43d023a02cc2b0856502d20a5c14e832b066604ac06484670c06220c1c742458322302a095c0b30c8a0a6c14b829104ea0cac19983230256180c12288e311be23d440980af17cd091639a824510261dfc4cb80af17d206445f142458e6a2574411896d114625c42058201185612c412f80f50dfe1b54049412b8ac215940b48613048a116c09588838842109c2e08ac8848b091447188df156e204c2b98c1a90271dfc12e888318291dfe600822d17c90916016846b0e6a09141c6894b0a9630ac60f8c0117ca308c24d822d08f225d2122c02d0aca05a41b89001048a1dfc0b0443d823a02cc322856105360a5c148836d087a0d5c23389b7131e23ac11d8813156e252c4dfc191180926de4db80350062206a4dbc36d1026252c62085751875252e451891f110608b4471819117d1247e2bc8c089147257446f8ab704ba064460a481386da30ac2ba8c1e887b0db408e80b30c8a0a6c14b8291087a118440987ef11c6206c0188789156e223c116888317c9223e61c83751875220e116825d17d9204e4ae88df04760b343c487ff129630923ffc191183a0dd460f47ef84760b343c4822d17d21e7e0c88be48f1330248be8c0688c302cc14d82970522263c4758965047611844d4821d0e6b220c6024461852e259414d88eb016605a4195833306460afc23086030d0227240e987fe88c3193c4b285f1005a158430989d708d60b3c21784dd13a213a43cf84c2887b0a5c14e81788547043447e423b805e00d4414411d852e0a7408e8179824e030a08ec0b30c8a00b42b2816905360a5c148829d06560c8c0bc846106da10f408e886310b6215c425823b0c060a8c0b082cd043a217c15f904909aa1c662968668859b225c44d8882854721ec2b085650856109443b88670b8216842c38edf1d2e0974711423b88c2218c016848710d60584215842510ee219c2c383491bfa31140c78daa823b02cc0bc846106da19142f8816905360a5c148829d04ea0cac1998323123e07040e9804f00a626dc15f823b0c06121c21f84a3019a0a8c3ab840901e61bec7988f5d023a223c39a82c310250476166811c881312c425a89c88547237c4b2888b12e200d4151423b8b3e118421e836d0be200b42b085650c261704215847702c2018411d82450a5203ac3c884090fde2594890878888130db4448875d0f1108ee221852f0476102438c80ab0dad1c6644788a30e3221fa4dbc02d0ac2159434085c10856058419c86a50cd1247e0bc80b308c210f41b68645005a159414d829705220a741958323123e412426e8b690c0619a42968161094610ac07381451dd2175248fc169057e247c4ae88df12c2259401a8843110624940c8894b84ba315a492c16901e20aa4616491f910a238c47588e7043a22ae44d8c3918760dd461e489b9eee0de41be8e6c912f30146cc83791b3d22164428911131a26a40b58035180a221e60a825d1801221644287f1006a087448a816b22f52216421816b121e0874441cc1b032230f2421c1691806305c6024461805a10a41c6846102c110f62b0843c8f9b23740b5890a82f302cc016833302f210940b080a7029a1f32402c25b04ba32a23f8c8e3006a263a3e6c0b302f2109419980a7052e014401681610f9a149c08947ef815632742b98ca48f9b109401685610aca3ffc55d83d50b6e482a384c02d02c21594297852d01ce12841b68f7b1ffd1be629181128cef21a442d837101d621bc1c6886306ba36dc693825f1b3105e605986450be200b42b0829b052e0a4414e827506560c8c37c835506da1ef430986770e7e03ac0bc885b10ae218c433886b10de21a41a4835d0e12355412d8e6c8e7f14bc24d417986da15841aa80eb0e7e1e240bc89648f131fc43e98035248d1cfe1b6856106aa44840bc87890eba013c3f7873f0f9a1f4e47180d511f11f3601a816b22e51cfe48e835d124505e64c788eb139a272406a81f9015e) (ReplayFast.packedGroup 6 0x14b42e8411d84c60a5c14d88df053a212c031829104ea04ac08e841f083610742018041103623ac4808a53096a0814439412b853600b40b4829d06560c8c384857b008e10a40b0812b005a1c2414e829b0af6011c214816111e60a5c46f884b0522238c0318565120e18e424984970a5e148c1c488af075223f406787d3072623bc3978351120a19a406488f50ca202bc65547d39ac634a41178d4a8af71c2413182970536237c031802d0ac20a4414e8a530af60324061862b0fa60584249848900a20e341aa84688fa715943ccc42b0ba11c2614d88f304c60a5c46f8063005a15842b28291053a01045298a51019215ec31587990e0614bc0b08423084e0e94477835506da23ac2348789111e10ec11788fd0726313a381c81b008223cc42588e301ce22bc04080cf00d22f222bdc84b01d61f4c5f78bf5045e2ff2131c29b053a212c0ae829711be0a44471827506560c8c2bd840911e61c0c30a870908521084213881b11de240410286b70f3218ac47c87d309561fbc473821d05da0b0c13147ef82d20afc332864f0ece23f23ccc5650ba11c26425840911e6152c0ae88e30ac205a41b688eb096a00c440d842b084a240447783550d6e226c10e88e7057e193c3b388fd0cca043c26e863901ce1272381c0630c8d1bfe12e86a39a9211e46a6457b80c6191c14e8291053600b40b0850f0052212c471832b06660c8c30a857b092618ac297838d120e22bc47582f9019e00c440d80a700c247ca2bdc02d02c205a431c812b8d46149c29a8f90823b00b40b081652472212c471802d02c20594299852b120e039c3c888f90c4a02ce6a98d2f045e35b2031c02d0aca05a414d8291053a0cac191864500c6047434a812b11c6212c059840902c21494299852b11fa110c07388af0f2223e43128d451aa635a438f843111ce23d415f86030cd1102620f841b07f7206c120c03111d502ce14d829d0256212c08e806301661914016829107f60584201841f0482106c25a88ea87f7212c47185330a56039c3c888f90c4a2ffa120c12b0536206c14b88df053a212c03185610aca05a413a832b0666107420c8901040a016c0e985c10c063efc05788f48257047434a8063016619142f885610aca05a414d829705220a7413a832b06660c8c12083fb0806152c20f841b083a1064204823b025615ec27980e70df61c2406480c30c0617040e9810b021219a444246fb84761cd4412898f1342080425a8587181e08b47df457b8e6a03342a084a3131e26841ad85870e0611861168c0e8257107c20d823b0e6a158420c8355083a152c83180eb08c213cc11682290f22055403e8541133212ac095454184be096c61543fb805a0584299852b01ce0fec42d884710de036429f43fb805a058429585330f2214fc279802f0fe220941c683fb014d13ce2798bfa8a7f0d9c55b84f397de06445f84367832a0d9c690838f833634ea1b3c18f071d0906016895d10ae09040b085330a56039c2bd89750c4a34f4697836717fd090620f841b083a08ec4b284f312f9047603180b30c8a0a6c14b8291053a09d408e853f083e106c20e8409048208ec4b2897d09e6257229fc02d02c2059429285330a5621f44d380e708861e4451783f9071a07e44ed80350e6a09745ff424180c6106c266824089e7161c55b4241816609d414e8291052e0a6c3228063023a107c20d840904761cd42b0841906aa1184114824113b6269c3ff8ab688c33054600878904ba263a204c0630832107c201829d09e6219a120c64500c6173c2b0841b08320d5420e841f016617c414882750476090409580a90e121fbc4c742418ac2018c20d841906aa107c322853b095612d420489cd08c2117c802412b847603dc37d86ff1eba1dbc120812b131e1a444d0412b84762adc3ff8191105224e456c82f505090476016856111c6212c46f890702ba05942e7841f08360fa420e841911ba206c475890106aa0bd40fb84b500621e2435b8ab7111e08b411490a880c702cc32285f1005a158414d829705220a7413a832300c6143c29c853b02c2047409588df11e6147c28c8513120e23e447e868d2086197c32788e70c262414161843b156a19ec24d80cd0ff6400437e846b015203ca095c02d00c6143c0b085410a7e14e432285f10ac20a5c1488275064604ac4ae896d0a3e1464289898912ea25e434690430cbe193c4b08613130a0bb4164843b0cf6126c400836d201610a4100882282570c8c13a829d05220a5c14d85f10c8a02cc031811d005a143c0b087fd0f32147c09547998e6a265410e8709135e030c086810913fe145c464412b81660a4414d864500c600b42878161064609d414e82970be204743fe87350a7a14ec289881308521e64095820110e702a47df481380c6144c28c829105361914016850f02c20c8c13a829d052e17c4059811d0ffa0db440981790e11204e2b0899d134e2664346849b0cbe10ec30947fd806a00bc0ca86770a3e144c3cc84290fe2276c4e8821d208626a23ccc825108220e410e9043104d19de4e3842910610e3e0c9825d1b8906568bd818f033637b208ec5410a7e14e4287885b10ae212c434851f0a2621f4439868d2086197c327885f10f6087417682c30e6a19ec8bd8801032a402a031c0b30c8a05a414d829705220a741958333023a018c42d88571096)) (q (ReplayFast.packedGroup 6 0x212c0f981591e6e09fc7ad4b4180c6192a402c805193d2a9e2b28ffe951b2a2c3c4837d06ee36ca545cc071b56064c6ba479f97d21e7c5f14a1b881a13b450d4a658d6240ea459c4ad096a29923ddc6030c8d180614d81a28b6b1ac417e851b169116c627684ad0f561e043dd40bf954e02fc72f405d8b620ccc326805d0c023cf22d8c05d0b6a3cf22d7c18d0e5606441c04543996e344c1178cee80bb01742a185af21bd150e7b8832d0a85017630088b30ace0cb410982190b5e16c43af805c95132a2427384ed15192a2654584e5151103de01a80f68b63141c2d8866c8c0b0a5c3028248967f0bfc34d4b3d8a961272244c4891e72108c0b04b3986ea23aa599c569241d2cc62c692428faf113411c87d695470ecc551839a9657106c21480809653125c0b0455d9e320f0c2ae83a48eff13543bf4b278a020582592c50902c101ee20f807a9643164c79c85d9041a43a252cc4c114b12c7e180830b02211f8e11b830f0221000e00182a90fc52c6e23b80a7084a17121b4c36908620e7258cc2c3043a2ac43a882ac962f0e040c7818c962b07ec165831e962709ec06a80f288a319ec7cc845096230c0c19e461d85ae1872587c525083205821cfc20906660c942cd839e8da313dc3684b0d87864212585c321065a07ba03dc07b18bd1abe866905d0a4a15ac1a986af02c12c2610481a1064607ba582c28b04da0c841244b0383c62f12580c06304ce18da57fc0f915fb011c020842907112be60898985022d2bd6196833304912bce87d863695e3137c7bf43e589b60f942214aef81320162574c45f16d10f962ae84db07c92b967548c8895c7026c0404ae186e2418c0b24ad988860f961f28440837307540d681b91b1d27de28d89f6910f146c4434ad18e1e04fa565c217051a031a563c6a10b26174a55ac03b020915162038544955b17dc507419f8b0a067c54f4aab8a4201c48f94a9b8532068254bc03104f612d407a4257900a095c64e4a9586221a32549c2dd018d2a0e1a2833f08d2032a53cc3450686299e29384e09473426c7ef8812946b14cc29580e8943328d44b985f5143128d62fc85f31305286e25683491ec10dfe2c1837f21e1283e1418642940708142c18f2e8b6b16d47b849ff8c0619321c5d1cf071527de30c869a93bf180c32449d180ce07dc04844af819e09ec07a4495895e12524e2c4310a2243124dbc29d020926161828154929714042108160918b401c1728058912f0d540288044911f0a7432448878c4a1a6a207c40f0bc1151628c8544910b057425b87b29027105c541477f8912110a30bc4190c2d08de16b811d8606031a031c29100c608dc08e85310a5618e4323411d846e00b408e86fb8836058208ec29705221dfc4ae829d10b608dc08e802d053609d402381610806107c20e86fa8eff08dc08e8063005a158414d829705220a740b08403083e106c20e84190c8e1ff41aa823b0efe208c4be88130b0e2592409c201184a204c439c17712651dfe39a802d04c6294c12d80c909e611a424880ea8af7215c43b88630b0e294211dc23b0efe204212bc25f1ed108fe2a08734846f00b411b816104ae047411f873510e608dc031829705220a743e9857b09e60db412d8263183e215c89080cf0a5e22e211fc23700c600b414d829d047d220e43e884f108e1ac417c869f059607ec0ac8f5a90e7095c11b8063005a0a6c14b8291053a2574439823f04c521ce14e823700c600b414d8873047f01043238161047e21ee2b286a90ba108fe1998f710d5208fc7f6487385220a5c4ae825700c615cc52845db8bb63f345ff4867840607ec49447d381ce14bc07545db8a8209846204257846e0474031802d053a00a40b082570bb62044019857b10c5176e11b802d02c2095c014811d00c608ec2bdc647071a124e249837084af095c2ed80630aca1744354864684af0ccc11b8029014e018408e806305360a4414e864704ae18543e98867006a1fc44e98f710af63fb44ed807705f21a7c3f788c490cf018442d88770af621f40a682f90d3e211c3f7c80d0e2e429a2bdc5350b96021a12bc64723a20e3211bc11d052e0a7412b87ef10ae08dc01a88230852259212bc29d05361ff408e8063005a15842b282970af625b4439836d12ca095c215842512fa0e941aa89690b0e31146248c4b069244841c9897120de25e212bc29d052e0a6c3fe857b10ae21cc4b284b512da0a444ae8403023a018c13a882310ce080477480610122191c39a86e10dca1ba430a88030dfa1f3c07a869104ae25f434f85cb131121ce14e829705361ff42bd88570522257408e80630aca109c2e886470c5603ac4ba80d509e5219e411896d1266020c0bb806b1799204e774806120f51ff60208429008d1fbe3f78429053a0a4414d811d0e5e018c0b4832b0646191c0ca8881043a0afc3fdc827005e217a3f7c29d05220a6c08e872f00c60cac1918647032a08740b487ef006a08ec4d4842b1e720afa3f7c16910c6217c01982bf102210ac79c47d390d200d44e3472f90b61fc40178429104915ee14e82910af603ac0318263023a05a419583230c8e294439a84f30c721a840c8825b057e210c4c6457b8af6018c315864684c7098c60d4709828a039a2bdc56502d20cac19985d10bce10ac2118ac884c730a41178c00823b018c08e86468257) (q (ReplayFast.packedGroup 6 0x29bc256840d09da0a121bec345067e21a444185af14de12b44788a8912122394206828585f20e32131c05d0b720d0c19f8687109906e60dc850b02c106e6344805d06860cfc34383450a06111c30085630b7206f41a0838902ae06e402282191ee21a041318e731b56391475a82a91226258c0b588e884c71a24300805d06820cfc1c481b9008a08641d6864b0d522d342b1828506121c0a0dcc3ad0c961a242f8805d06860cfc34383450a06111c30085630b7206f40dc81570682098c3a4824f0c5a2174430837d0f112186287833f068221842b88c4290c30cfc1a0819b06f223dc47088f1171e2e4c1168a1a90bb31146d58e451d623aac005801b009a3c7c3a28f671d6a1e5626c86708e9301741a1833f0d0e0d1428184470c020d041428dfd0c0b15e475543ad8d1201741a1833f0d0e0d1428184470c0206e40ab8341053a0a44322860515fa03243a483ad050a21841168cfc8d1301741a1833f0d0e0d1428184470c020d041c4815721f6193457e80c905222174142897311c22c5c62245038c06140c23446878a0e25e2223c601037201741a0833f0712055c2dc879510ca18143268447043201145464605853a0a4430244479ee21a1c0b086810d1201740ab81b90c0216e443285630c962d343548447032e1c0a223c60100ba055c1a28343075a0a1431c8db91b7a371c29184c1088d16e610985b91ee121963ca886502d625cc1a4896a90cb24841a4891a8f2b23dc1a488f0850b01740ab81b90a1605843ca860522461aa4142437d867e0d041bc837d1b4d181619f834115fa2a3430288e08f2b142c0b0805d0ac621943ca8b8502311e5602e850b02c2055c0dc886511f61f843af85b914f21e5247dc5630d4a19c4455c5250bb1142e27e850b022d21960dc805d02ae3fbc2db85b90b961e54426c1610a16017a3cac33f06820a1489187bb15fa03243a4886111061e540cd87fe8e930d141a08730850b0a1431c444792f626e410e899e875b01740dc8341067e0e241318afd008a0a7487d912304322d347b886ab0d0e18e40b082858a5e1f32131c33f068222aa0dcc05d06820cfc1c481571356259c0dc8991043a0a1487d8ab315fa23b40ca8a51137e098a142c05d06820cfc1c4815712ce26ac0dc8991043a0b0c30189cb0c0217c41a0833f0712259c4c88277068a157c2b1834311da06541428f710b6e16e434382a5122e05840b5850f1b2e2cb411e8d9d1b362cbc2238f5307590a16476820d043224ec0228177183506e602e8341067e0e240ab896713560b0c2b1829120b219344ff862d0c5e272c4ee89cf05e6129430088ed050a1d24109820d043206f448b893b008a05ac0d681b91ae2064c601474980ba055c4b3860111da09fc31789cf0c5a277428d85f10c2a0a447b88b4d0b7209a448b8f3721f205ac40380a90e910a161a0833f071223b44ee86b10ac6219405782851056086485d8f71169a07b434385d907fe05823cac0eb11f623a442688e5015e03543ca4605867e0d0454687890c0a2132441c33f068224842f788f68c03085c300486190b2238401a8977067e0d04075895f01aa1ffc5fd485d808e0cfc1a08a5310d2226c302885d043a2182434c345067e272c2d788ec8c0b0cfc1a0889b006a23a410e88e487e717a4063438d8d623e0202ec05d02af0b8c302405d80ba018c01681570c9627fc0b080c90d520e342978a7b0c710e36031864b005a05844ff80cb0d520ba406483f3005a05848e185610aca0d641ab85b7207e0e347ff866d064a03e4126826b1e750fce016816100c6192c35482e90c9a21a4295852507e6220c4bcc5b707b1220e31c888322b63dc2441c0630bd2156c08c4869954e3fb42f48197169a18e418187cd8a4604623a9c7cd02d622c4497891d05f62aaa0abc05d02ae018c016864b0d5205822f7c16b1519055e02e8157168217bc31c80ef00c600b42b2864d02c21d4c1068b4721e51d4e01681610c7215945a6830906021c0e18585d90d07149408c45ef80c600b432681610a5614bc2918aa70bd22d343418fec815b02ac056897087f703bc1fd870282af01745a0802d0bde43ec87c8161092e055a2f7c05d10ae018c0ce884b04fe2d0430a87c3005a17bc3a9863910b60584295852f110621a23a9c87d0c2a18bc5a1851b10dd17be02e85ef005a1f4c0b045ef9682018c31781570c99067610b81a282af2d0431c86150f86018c016860302c2143c5a180cd04d22d3410c820d02ae208c4ba89711312215c49984a515520bf445c909315561c4c4b6879b0a4a120c218897882af2d341068217043207c4066802d02c2143c3e18157125e241c4ac884110fa0b2c0b5827f02be2aa403f88d905f6424c033870f15d61d520abc6b1169a085c10c81f1019a00b40b0850f0f86055c3e6890b128e23744a1881f10a60b2c252827f02be2aa408388b500520bfc18f8fc30ea617bc24285790339055e3588b4d04320cb40f880cd005a058428787c305fa2d2455481070052055c5a5827f159a3d7c458909310392b3613f86b102d21c3c38b8199101a2c5434d8acd12212d2e10b821903e22d2c40d88af0e2a019c36a808a969b3dc434480c69697086410b881b212622ba5a4c02d02c215945a3cb8501d12d0e03190f904d643cc42b887d109e0bac184830b03461ac41658853108e) (ReplayFast.packedGroup 6 0x205c0548807101e08140af8f3120160494140887f017a211a27bc16d02b618cc03186390c2a193c29c830904d603342a3853d09ee1b6450f4547861209ac066802d0aca193c20181610a4a19c416e8771032e1b645228417108114f631c863300c614e4184826b019a05640ad86150aca193c29e867105ba065c36c8a2f147a291425284e50d6e271229ec6330c72018c29c830904d6033436d815902da056c30a802d0c9e198c2928b0f02c2107436c8917145e270452284ed094a0bc435b85468a7305b40ad8633158e107402e451d8ac20d544f989db143e101e1a488e082db18cc0ad80630c7215940b6867105ba17640cb8f3882db18e42b2816d0612176218bc93311ba14e410181fb129e1f0c485416d82b6198c319815700c618e430a81690c9e09ac066816d062e1b6c20389310a3914e649b819911b9147630a8169138228244c488ad120e0ba479c87c3032e24bc4ac80870ea601c40d68c68880f0c5c0ad86330c72193c28e88ad05d2101a28ec63900c609ac06686150db10c5e319815b02ae018c31c86150c9e212446688d910fe22e4179851b05d21a6c0638803062e22bc203cacb1e710c5e0f886b105e606640af8aa1062e205c10c88d282db18e4319806304d603a4066815b0cc6055c30a864f023605b420380cb09ef018c4ff440782d2297401d890882db05b451788d9138228244ed851d05e20d74253813f054b12143cd871282db101c152816d0db2230a152c6d9119905b625386d910922324179835d054a1a6a0adc63300c618e430a802d0aca193c3358669060209ac066816d161e1d6c086891b080e13dc0ad89d71456235c50284a706ba0a9459f44f790fe227c203875d11222cfc25382a4880f14e4203415b8eb600b42b2866902da2c3c30a864f09ee246c0ad84078a7a146c28f85571399056e31985650cd619a431c830100c609ac0b6802d161e246c27b815b0eb61ac4066861502d2193c203893185fe2cfc4068717028601845904407919a232420388c292371364193475b8aca19a4319863900c619ac180826b02da033430a8a2f11b2293428e81591235101e253835d080e1d6a48dc6b3005a2c3c50484d9021a0c9c0b088ad13b6100c27b84a706ba1d6e902875a922f231c4f986d98db60bfc36c45a78b4a169c521423587be32ec11a8dc88bdf24044e989290bde25f2489c41f0089155e4fd88c91412129c2ab490981022c8247dc3ed02c11c167b1854c82db18cc31c80630aca19ac180816d018e156c38248f183f629920b6c5650cd61584334802d09b204340b085eb0b822b1c0b6820b00b523b6019881c91cb1adc35a8a3e91c32a34470819b031e37f2470c78918891ffe18883030cd51e263ff87888bcb080c2f2486582b2057c52b479f860209b233fc23b09e5111e3cf84470cfd213609c84730f22036442d45678a4247c434c43f38c72448a137c5690d021834599829704de0b7c2c683f30b82159c2ac83070626015408845678b1a1a0433582bb0ab10fce2c6868104262192137c5690d0216342aa85c3084609bc2b3853507e643040b043f384de159c189858d0ad21a042e1860d16660a5c1f945678b1a1a04335810f166109be2b486810c1a15542c685c30846159c1a0834511c22ccc14b88e5109a23a4335830d0c5a09ba474c30104d523962c6868101da239433585e90c392396316905891c3220c598862b2009220e27d88698a460582426c5690d0218342b3884d068a0d042508b5f0c562cc2426c84d0bf61552432c0c70d4e2186197866a90bb2a343ff8c24909b15a4340860d16660a5c352882f8c72192a415c47d04c226621f9c2d707e5206629381608fcf0b5c12345678aaa16342b486810b86108c3f38b310d4a058401685668fcf15542c685690d02170c21187d789f613640b0445189de11423b6c0350e932a2c622819118391aee87284b70fce03ca1b4c6cd0eda1df41b48360886708bc7aa8f06878315ac1e08a8108661aea3a1c62d202915f63eb92310af91aee1ac835508361aea2bec57d1dd907a614a81e88e071d0c69b4697857a2902344cd3b068215c469b4647a3322d946ba46458b0e468a300c12700ad16e602491da8b6b1a047e845af868a41da281c3451f65111e0c7819b199d10566df82311b3910462088ca71ab2112c6b34411850a328c2278d56875b066c395437d9a5a34941188c9a854b20243cd8484850b11342248ca084c70d740348c9083730d041a180790801017602e8343067e1a1c2dc805b04c615240dc82dd050a19b4300805d06820cfc1c48219054a448c32590bb064646ac15f42a58432098c2a481b905ba0a14314866d0c8a1aa45a68301060618e42958fec850b098c287805d067e0d14281860106820e240dc83430d0e055c2dc85630c9e1a9433182850d023fbc7b88fff170a07c419982190a56192c022861506fa0a9444189ca854b01142af85630a160eb448b82a511da24ec41589dd139e0b2c13f815f082212942da43ad895a111c1d6840d082a20ba285c4ed09ca27aa223c33f068224242f78930875b1ac434b8557101a20641c6c15f0f650df64b3897312d6262c45d84ad081a13b42ab42858372198c13186a50a1e017419f83450a0618041a0838906861a1c0ab85b90c8e43ec326861515fa0324148837d12ce25cc4b5898b12be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132c07680e9128e0a3c3cf866b0ce226cc2618e33035a0e3449141b3805a09c44cc815b06de0dc41fc86fa82b735241308de6824302a42f886030c0e02f45158975113e09dc167874b2149035e2ba80b5824a02d46f984f10e1902d607a8125024202d406b82f3054210fc36d81690c9e09c40ad89a7132e266459f880d0e2e429c0d9847b086226742618e53050238420d9c1691cc20a0471040d781ea1b6c3278125024202d4150824f01da115c06c8a2f167e203438b825b1b0605a407880d705ee05642b090a70366004c0078e0304ae18f41ac891b06ad06ce02486c720e23c140ec81b30441070e01b8d64816b049409080f5016a093c0768111038626cc06c84568387087422b80cf01b221bc4ba80bb21f2071205ac2af024a02d470d85650ce2130c2bc8eba816b049409085650ce2070c17e80f5005a0c5c05a80370222089c2bc8db706de1bec1b842278db6159433884b9009a0a943a2822305e2087c16187bf0e6e19ac3398159044e08b41178327024e34741378d1a864f01340e3857323b616b42d481d7075e3cba152cf111e3e10e421b8023003e009c25282a5027902d609280f502421594338831705fa12e46c181110236049c66a822d043e1d143788f11016a10e407780d101d234f218bc4d902220c9c7b5856100220c5c6d743278ac2004c00781271a060c5e1ac832706ad0bf621f8edb1c410abe2b284df0ce1070e09285aa824303d436d81250aca193c09081c30cd60abc07689a713322cfc406880f10061c5c2d5898d02d20bf442681e912ba0b0c17f86b102b2429c030843304ea0a64774900b03b20c5a219c103017a044217ec71f1a890abe2b281c30ce212e43358121088a03d4092864f04e2033426580e9051e09b44ef82eb0db6056436c813f145e25644e08a4b0e221c4c38786b509521d44369879b090610dc3c98747043e0b0c1418755055e18fc0eb822f1b05070e09281c305e70bcc07641c38542048407a86db02b204943278271134e266435882ff167e2034407871702b621340f4895d214e070c2d582818092492a0e1c06102d203c46c1822704520aec80581f103b207bc49a41b3844e08a4532415b84e21b644d3412181ea049412782f701da048451780d91a7a09440d982a1145e111436d813f20921c443898d690fee1b4c0e185f10502180c0ad8a4a850315943278669149a043485288ac838734bc2b28d6d01663c4c21984b922d906ce2b2866b1382087417e898882db030412541218db6193c59f88071e62048436c415b895218fa090c445019e036412d886f1b0607a44ba822d045e08a412b8e2d08be119c05e91f71c06227c5ac84f5024103d6092864f119a23640b68271117a0be4312888710121bf424a84f702b6211c3c884ab04f62c4c07a8d3d1a5e02a40c7822d115e22e414987e682b7049446c815b119605b424a84f7119a193c13888bd05f2221c40786250d6215940b481e9117209dc28d825b036603c46c18b6b1c2208bc11484c30502402c3348b3103e2070c16e8f6c8a3709c445e827702d22c8c69e8d2f0452402c6a281d70386062c45a88b1115e0a6458841b3919a09c445e862504b611ec6c181b3045a08bc12b845f050113de4668271117a18946a984f11d0611ec82481b289e337cc016906306e2058401b83ef1d151256466864f11b204940b68271117a0be4443880f0c4a056c46586b10aca05a43358849092a1e4442381e911720b0c13b821d171a37cc71f8da5201607c40e1818b116222bc3e18a9b0072234c1028816898700b45384495909209c445e8d53043a22e417ec60b04960304088416d82b6232c46c86b1119a146c092856502d2193c06684cb01da03a445a824f051e0bf43cf866b0ce221244ef84b911aa186425489f71012203c369879b090605b471f81ad11620e363e185d282db05a421b87930e8e087c14182c30c7e2cec117900b1b06075c6ca415b91b223340928565088a10fc0b6815b0ce2234421881b304e20bce7f0879e8367233407688bd0c4a3a4c710825b1ad105b646c88cd024a1594327866b11ae05b4031879f01da22f417c8625110e201c40487f70dfa06cc2f885f9229e22e20d9c79f117a235c25284450ac20a0430982d7214a091c43f80a901762c4c423416d91ae111446685610c1a23542f9861902da0a040d980ec85033a8471682711ada096c45e416d81d2211c13887911ad9056e222843f119a129446c81250c9e198c42482f302b6235430c89f7100e202479886d30dfa125445c816d01d2211c1388791211e0a246b4844d01e505b622281c5015202ec43f82c709e204820adc8d9119a04940ad8625117a09c489180e882b7055c45c8663109204940ad80ed117a08746a987912246211a0adc64f11b2233428d866310920bcc34d880d094a1ac40928271071a15fa092c64f0c2a18e4319806302b605b427b88cd11b2146c358812511961294140866310920bcc34d880d071b14940168b0f02c2231c201841f09da0e3440b4281894a236428d85650c9e19c4468830109ca10c413584c3019a430c3d2412589ee2364466851b02da056c31980630c72185401685650c0604943388443060211b41358113017a03a2092c6030d62055c45c802d0ac2193c3318525161e212437d8161118e0d5417982c3083a107c53b869b11a6) (ReplayFast.packedGroup 6 0x175420d804485f707d417d82870d6a056420186c120161b543f489d1153e209421589a0886b05640b4833306560a54774895d086a24d2219c27107f205a4082833306560a54774843302b2036449a89a312ba10d617d8435121e05ac6c18c7103ba365221ac4030ac215940b481d30b3e0f3c2f385c1134219843ea82c3131910ce45e88b5047e05dc6c1819b1c4d105616383ed013202021fcc8e301b222ba1f7c6a101690f2e03f841f010d0efe16380b5024a0e3483186a1098d049609280b4871b02d430a838d01da1434074438da0920e321d7c5610aca106420e85c0871b18541639063071a035a1c7c20b03dd0e362bb81f886cf0ddc47541f983f20d9c708847b1c410d9e23e84811c110ce612e82610d450b1e16380b4864f00dc64a42fd83f21bfc22b42c7805a0b1a178cd6904ba3532163c6a502c1094627982c704a10b364268791108d0b1e0c7838e855f22d4068885284a313cc69081931a55050e2b0861106ae050c0c68a8d1391050e22385610c220d5c0a18965075a294a0a1c5610c220b34470822d12e22604227844b0b123b6206bc0b501ae0496076830d01d20a3c350826c82432bdc60181931b1d03d607a81930336319a07acc6d031e31e206bc0b50d42049406b89b304e2266407a821d12ea04441708127048d03d632780d701ea28a405a81190cbe04846a985771a6504864d98a2b059209c44cc88cd0ac2033c437888f21f217c405481430242282c30984ef10a219ec1df889e828723341388999019e21bc4d9821d12ea214408840f5824a035c05a814301ea066632f811881eb18ec138899913661584515819912ea183c10e85f501e9066631d8198828718ec09280d7016a046432f8251033228ac31d8561028625d2128c271133226cc10e89750333044409fc56105c2091c7d68248824b233406b89b305e202d40318a29027e21bc092897505160a4c4cc87910c6e23e40ec8199058e0b1444f8923009e010429f41d983ea080c4a385cb1449066635a83671f89049605a8125044a04fc43780631452035c4d980b50ac226643c8821d0232197c51581438c1e41fa09fc0631452035c4d980b50ac20a3c14a89990c6e25d410e81190cbe28ac30785f51aa203d66f882611d41035e05a86611456035c0a1813f0f2221bc0cc8063052a03d20ccc0d7016a19845158143027e1e4443785f1229e25d42fa90fb1451050e0a180d7119a02d418386651442145c3308a2b09d2193c0ec8a2900c609ac4cc879105ee21bc1288975059e09dc0cc425185ae054c08941d98286035c46680b5060e199451085170cc228ac274864f024a26643c882f704fa21bc128819905820b3c16a897502a6227a0ccc6b302b205a433d87f510021c3c805814103e201840ec819884a31acc0ac8169052a0a644ba88f9059e19ec3fa88010e1e402c0a081f503f601844a390ef1245050e06b80b5060e19945108661145613a42b081690c9e03c40a1825114520abc4cc90f304d60a3430e8275051e23e44ba860f10de0b3c6c984b7159d0abe0b480f1049e096c13086371c7d09460b480f10ac2018c13589990f22096c4378e3d21f2044c113c851017a184a0a1c16901e2035c05a8661145617c409f89990f22096c130886f15e638fa09fc27121e618b430e80f5945217d44ba40d7816a19943308a2b08860a840b4864f01ae350469f8d23022604fc2f880f4827f15840b48d43027e2664138862d1f5504fe0b48d3f01e2093c12e8d4681af02d446681251332035c699802d15c215e46a441258d4209c206bc2f7049e19945108661060e193c06b812504a204fc0a189750d4202ca0a1d14f0496018c14a8293015218dc514886f11f234bc0c886ba827f145c51584e9054217c40a1813f04421c443a087f70f461ccc33d84c505a6075e02681b0828717c451586b302b215840b48225059e183c33d80630fea2004387900b028607c40eb80610333031c5858946824b00b4570870281af097406b40f5845e3c1c4ba8745229e3c4403184350be628a206bc02d15c2488205ac125016a035c07a8a2f04e2188c4cc40f581ea035c51782ff0db6193c066870481af02d40b480d70aee03c206bc0b5024a035c13882a51682095a06bc0f50db604942b281690c9e033426580ed01d20a3c3cf826d0cd60bac190832501ae1a040e98705138225640d6892e81af049407680e9051e09b419282eb0f3e132c06680b501ea1b6c0ac888f160a0abc06b81a1044e1ac430c89bd12a60664481422782b227044ac8a4b120e1ad40ccc1f515a2066206bc0b5024a03a444780ed160a0abc147826d064200b42b2879f0cd61a3c33884c301ae295411382fd08f20c5e18b822d045e342218bcdb51969089e52a822706710bf62a18415045a150a157c9890c322602113c561225e01941c3815b87960d5206bc0b50aea035c05a80f5024a00b42b28169044e09c40ad836f06e20a9412b80630986192437d91230cd21a041f7884d1a9e352c0b78d3e854b186430f89a684af292c31289a282b709c46a4815b109a269c30c91231345089e06b80b5024a15940b484cb01da03a4147879f04da19ac3388321064a130c7198d99044e256430c8953111e1a0473f81d3038e242a113cde702d238cc016856503ba320c2ec81b387fe23ea06bc0b5024a15940b480d70366)) (q (ReplayFast.packedGroup 6 0x15120b6c5a305a62a643e387f70cf21edc2fa85f3102a208c0b68832847b10ac21941a981620cac0d482038846179c22c805a835317c4058806304ea0cac1999063080605a4130865f0d02110c0e981a9106a20ec41e881d095207fc101858510360a3414c882501d6204406a82fc84070ca432141a984c21a0432f80b5108a17c4058832b066605a40e9844300c602d418990630c9e0aac0d4828b052a0a4c07587fd211a018415341a98c9e0cac199816903a60aac0af806311ca09d483182c7077e12a40d48203134226ec494897d0c3e0b0c17681fd23f5080e155827500c60efc254815f11ca100c10282030c3e18fc3f287e90ede178c86e8583047a243420a8960847b08140af823d12220b0c176900a847b08f42d289ad084226a2101c06311ca26744718299034a010c20d842104061d9c4c943bf91ca268c51f89bd125608f44c041a9835226844dd892912fa087430f816b1b490b1e195833302d2074c2b28bab051a0a3c3fe82c7120224a44be887702d600bc1df42c784e20334147828d06560ccc0b481d300c609d4102840903522604495816b058d06a625485850352190a204c0630666100c2b28169120623f442584a90a22102402d8fbd083201848da440982be018c47284030aca1022163c28d051e1ff40af85651756018c4728403058e240c47e884b095214441df8409881200c42ea88f311d63ba42108061071a23ba1dfc169182a302c601816f18210b1e1638879005e247c60042c78952161450781a98352426a155c15f00c6239413a8403145228944d98923040a0b141638975047a2664146828f11f21ff4437858502d600bc607423d858a08140af82ed043a43b4558876f1eba1d4486e823d038e0aaa163c063145209d41458293133223e417685851e5d09860588063016a418c2b0860f05160a5414980eb0ffa4234824806108720a9c4cc826111f221bc017823e854f03ac153890311c6212c30f80d508ad0a9e0fc8251058e0a9c4d183bf134110e60758835104a206c40880d504a110d610485d48867159420f828300ee1752101c995140226bc4b686b703170bb458c40b1816a0c4c136818b211a03ac05884230856109c2f5819d008a031c083812900b102c605a831304da062c84680eb2092192c831840302d2193c4728203050602c44d08a3f107609f430f84a902be10cc2e781ef21de280410489290a32240421a89d3084227b43b38ba91466042c453443589520d7401985890e5910ce3258a3f0aca17544a7841b13a608d4480817706a7162471342358a960f4a058c2830c9609b42b28235134620f405885d512a6106420d805b13aa0d4c481820f03450d4e102817704f210ca058c83d02d2173c0f790ef0412240c02d842113aa02c4022858700663122141c56502d2107c1c785d4846b192c2b08565050616142c18435026a06940d1820f01f2082448a8ac30baa259420c8353138617148f585a5046910d62b28169083610842ea82ada1de016a141c64b11ca09b420185610aca0ab4412815f21361f243b786d3086a175420c841b06aa264c4c7843905060a1c4ae88e3034a068c07c8ac2887312a401686430c8217c4234899709da0d243d5847f1d5510d6254816903de2c2c8778209121e238c1438a9f0c8617c4124895d02d636f423c8db2855b12a40b4827d0c3e32647138e650c8207743f2876f2136178c40f81f103dd080e47280b5211a03ac4cc8a29144a09f410188f9034a068c10780f9007e00e40f8820912462b0c4e68835128e25d42c1815f21360bd41658f2c840709f451284030aca161410185e3055a17544a3841b083e05dc4e68835086700cc32242ad8f8e1fdc3e880b5062605a40f790ef0416248c41a82ad1366105617690e2855b02d43278661021228ac44f85a30f6d062e0c580b5062609b404e81a3018e07642e5807705590fbe14388251076187c2c28203177e389c7d28e9a877f16147138dc5031e28e21c6c17309ce3fea156c0610c96418c05a9049028a098415682fd11c50ab6128804508422312130ca2911f2289441a82510b0a00a451c41d987da1594041842b0ba902761f6809c831702d41899063019a42341f6864b0316031c04ec1e5013a020a0c5c0b520920c4c136864f065a0b0415a81a3031626644d98a2911f209f417686b503b20e34130825f055a2d147fc438d854e38442b88e26854f096c6d281911d35062e06681f9058e16ac6e082fb04b6268c4c688e30d6a12a414382a70322062c3208a691f050bee741847b1d250b1e066882b09020ce46d88ebd0322238a05ac0b500c60fbc32541a182d208240d08ae303dd098e13188b500d6205a131c07100d2207a0cfc0630339049603180d9833a035e2158427008902d605a86a1082a0efc092838d058e418c06b80b504e20b340cf8299020a00fc01c82fb01b2263c4128433083a098c4ca4433931e268c0b489a10346160c1048e27193239940ee893485f722f446a88c3033a234c2c184351c4d067e13883f9086600a417d88bd11aa09f42548439116a05dc0fa819f1c4e234c2c48427118510e613e8169062207bc2e581f111a616140cf843584b63a6a17dc02902d203644d184a9086a0bec49a831103de173c2e5820b132a2684412858500d228e217dc02903aa0bec16080a58aca1a9c06385eb014a) (ReplayFast.packedGroup 6 0x16fc0918ee7082a2b0a1e7c453016214bc016856502d20dac1898161083211640b483cf083212a48aa4479898e11e2267c1a5053d131e031864c88f3010c0d2844708f10a2612d825d051112c64d18589131d00c602181a511c623ac425881b026a240401886c5184a30f43e7825b0e022a5a041c0b1005a14bc0b0842100b20edc058852f005a0584210805b084e020c12683130aca05a40a28459a1de175220ac60b0189020e058852f005a09340418325016a0552056c415015a222a041c0b10a5e00b40b08421049a1164251849f070a1184041830f096213160848058896302c4297849f16d213740d283eb0aca19bc08b87bb0962031c261829f0182182c12544c3817a0402230c0b10a5e1594846898520891166058852f005a11621f5c0b10a5e00b4072827107d61166440816087d702c407282710c620edc185826b051e0a2c061852f005a0dac195862f21e62e6c0b48161075a12745b4815b08b2074c89d415b805a158453b815b0d1d0eb61f5836c831b050c0c688de862f0c5c7408ceb1b310d5e2308734831b0694125856106ae294c24a8317031a27241d688f4831b063458b872b06f223aa0afc15f02ba2042258c2e903f912a610882070105129603b80568867096c17d40b58aca07947f440b1816200b405a8160815b10540568856880f184411940b5880e02d42b285330a5214d42198669060a0b740848f730aca174410c87c300ad090611d881b0482212a1d6c035151a0eb442b449591360654475448383ba237223fc14902c111e6023884b11be23ac09a881b0062294222cc561087b1a04307423381d618dc119843d10f2215c435885b0bee105455f443d887a268c4ae89970bee02bc68e443d81aa34f440280b3015a222a119c0eb1452266450589750bee08cc55f44398a660582219c5650a5214d4338441584661d5c435440786660c8c05a856502d2101c0588409805a0582203c14d03de2e12194c33903f102c619480b10f86108c1f7c42b00b502c61f783290bd602c42b2886087df0fbc194842b084605a4199832b15910fbe2f38328877f05a419091c687730f741b443b78aca042c0848670868f107c1e34329816202d4152c56502d2174c2e883ed061e106420f82ac84af0a9412b8a28854b0a94517861b13310c7618e8a3f0b0e275218ec5850b12274a058c6a101610a2614486ba848b312c1228c2085fb240447188e711be1adc87642618ac20d644168829080e20ca101cc250af231220fec56505f906a62b28561075617041aa80450352274c4c789d7127216840bb8e23184e066c6bf41a98aca15841d585c111c206a40fe883b129e2684019817710b907f62c385a11d860ddc62941a9948620fc4d289550b0e00cc0bb8c2482db085456940b1816a0c4c058832b047a080c05a8313047a06a405880630666418c01685610aca05a4130816d00c242340f790490baa106420d8355058611a402289030652092c0a1416d8162018c1308a3f02da0cac199816903fa24ac0e982c78b3e43620fec0b100c6098451f816d016a0c4c11e82a713de07f4210909b13aa0b0c3488134854f169486c4261816205b413087cf0dd20b1c18e8061068e02d41f683ab02be018c4728313047a100c1db805b0d92070450082a70a320e321dbc4a9068f1b24512431d858e0eac13087c90da602d4189823d035202c4031833320c600b42b0856502d242340f790490baa106c1aa82c308d20114194824b063a050c25488f8865303ec075828b01910c76125814311be04d455688f4858f09843e7816d02be02c403188e5016a0c4c11e81a906560ccc201802d0ac215940b481fd058e24644f281d309521704422865f088627a428887b30c4e139423689e0858f1f3c37487c50f06100c2b28419084217547748061058e0b0c18d88f8858f080404741fd8f8e1fdc3e786e902da02d4189823d035202c419584030aca193c0fe82c7083217547748061011d0c6e479854511d50bf608581090cdd0b1e0e0802d0ac215944f685c50d1e27c42d182d30f6e19f444a84e9021627a2130c16d016a0c4c11e81a901620cac199802d02d20984512909b21ba160c2cf89cd03a61a3c21089230b4e2792130c16d016a0c4c2a5823d035202c4195833302d212a413082c705fa074c2cf85fb21ba27b217ec9291232426c210858312290b1e1958403005a07f4163909b21ba2a642c1859f0d1e27c421089d6858f100c2b289ed083210842ea8a0113a63ba41ae80610dd62404161c2990557010c0d2426182da02c403188e5016a0c4c11e81a906560ccc13084b107560cac199802d02d20a9c86e85a10b3e074c347892c854f0cac19985610aca05a44948a33099e074a130c3ab02be100c25c851109ce110c3d58781087a00b40b482610b3e074c34789290b4224b2130c4e7080600b486e83b9076e0d1c1c984691402284c20d834913a505b6058806311ca02d4189854b047a06a41958333080615842b281690c9e20d441d883d095205b440e81d30b3e17ec2e0882d0cbe20e428884e704c21f3c20787c10bba0c7440f85831dd2173c33b806107190986031883d0952239420187b3110a0c6c408828f05320fbc40d416d80c620f441d832b080600b42b08565038207fc0b6883f0d1e167c2e285e1083210843e285d5106220a43c18ee900c2))) (q (q (ReplayFast.packedGroup 6 0x1dc01880b10ac2100c2a5823b0bd6027413184cd0c9a029414180e7224a041c24d8a7d0286095412c895d12ca208c0198ab684b30b2c52888ed1229095646f82cb11b5050e2f7814311c6237c47588af1206206c432827705ee280a0a1c0a504a9047612c811d028602c413084cd015e43ec892849b0062137408c425982860cac197425584aa09e414389a284ab17bc43382cf1e5e07f41718ab7092a095412c8e2685c7243c0b5895c859f2b5459b423b808a035c04dc09b0505050e058802d0aca050c06386a7059e0584295823a859f1a9c2b28289060609ee2e9841d0bb1050e057811d04f602c42668031005a1584327832300c603f407d91250286058424d8b6908e20f341aa428980ee00b42b085650cd61a3c2f385d1083217120a1c0cd099a00b42b281690a5614b424585d908da050c0f788e3115e240c483806105f2186c2b3427b816213342b0827b00c6449425184a10502121c05e8a9d112e0402140c0310df202c213dc0b10aca098c063852b0a5a08ee04183030bb10476057803101621594073823b04c614ac296808304c204742ec4263816213347a184a284c303d416e80828477018c14f40af805a159405786a706120c042e985d90106086e20e8160815f02bc10d80471fee3f1a10dc0b1015e1d340bc420181320a0a0fecdb30af235f2057c0b1005a1584057847108da0d5421d83a1091209c424583cd02c102be05880e3008e133455c81fd11be240c42588f5015e17dc66985791a1107f62668b69028506ce058856515ea0a2c582861d049218c4171866a8353039c45c895d12e2215c0678410831b10a40b0408381621594291926480f7096c140407780ee01ec0508095016200b42b281610a5603d404187c30ba9057e0b0812b8a5604aa03dc15f00ee01ec0418099005a06343e1819981ea05820c6c077013202c40168565157614b40b0415f80ee057c01880b1005a0f2c043852b02c1057e108856508ee029c20f85d4826b30d40ee8bda814b0c7409a40838aca05a487787ff0d4e1f0c2e8407781061f0c01880b1005a15940b48077041e068c19182c3049a0292047c4b306fd01de04187c3006200b42b28169011e04fc87780770ba504fe0d98080811f023c04187c3006202c401685650c9e0bac19186a7077e174c2e8859f0d0216fc1818309049a14ac32686710c6a0114266831d02c2126c201843b04c21474100813f10161b543b780930bca00cc4e9413f8a9a1a6446a861b1179023e04182e70f8600c40b4886510362404102808f040e074c2cf86810b7e23bc20790d90ede01848778ee921d20c0c7a882fc811f240420b8205006222bc32788dd00ce023c37088030e1e04fc32f88fd0a2e1c7209fc54d120d020e016816901ea0584041842322b6016417285e703a5020e01680f502c200c42b2816911520efc0418419014b020422c4083806203d4454816900b20b940e9820700fe083c19981f1077e00b40b080b10aca193c2ea85d3158e09341f480a504da192c251813f01ce041c05e815f04c2020c0d488c700ce24f20afc8af1036237448288ef1202237c03382cf0b421152041c31d010503d605885650a461c62051c263119220c40338940810703d45ed4077806219840cc403180ee00c4058852f005a058421280830216017a041c031009e0634058852f005a0584214836d014601dc1f584dd093a126c0a380830cbe0b9c31a8063018d020e058852f031a00c4016816108520db403b84dd093a0384050842b084a15842b2836b0b82057c3b18082831b00b4058852f031a00c203bc031016214bc0168077031b107c0b04077806202c4297802d00ee10ac0b04077831a01dc018831303161a4a0c6c03100ee159433883050cb2062e0b4838e80ef00c403b80b10a5e00b40adc1d902c1020e0d2856106aa00b406191eb0f7a0632018c3eb016214bc0168083006203840b0815b03160eb489284a28317056c058803101c20fac2978461211a18d424f415b816200c4070808302b60dac0ab90f900c60edc4ff80ca82b714bc26680ad8c56128a018c0ad0062056c060824b0c1607f20adc0ad076e2da404180b10a5e13340c541238ae2307a018c0ad0106010c1f580b1005a158409182e9076e0c4c0ad80c916d2057c308868f0b3e069414f80c70ab217a410d80310b9e0db40a1415f8c56133439f415b815a0edc189812305d2020c1f580b10a5e00b435c815f0d1e056c054823b00c649a211dc59f00860a24018823b063a294413d8980851317b426780c684f7010c018823b0e6a15ec5288c25051225720afc0b1015a14bc09186b9076e0c4c084808307d61a04301815e83171a8424d415f85d2010c0af864f024e09ec02d842311ca069414f80c703e2062c11d84470e6a0c7435083571146309213dc04302be05a43e181d3040e23940f8820f031608ec223831d06ae3094439895c8317238c46f818b11cd048e0fe80ad810602c4297856100b2015c09180c304f6105430980ad042616ec81f40ad815a030c23c4415816200b42b0856502c20f3453b846b0c1e10ec03190cb0cd109ee091805700b2020c1f580b10a5e15940b487c305ce16fc0e981f1041e081c13d86b9079f10642ea427b8186010c05684471096238c48088eb103622cc13d841316cd048e02b8059010600b41e7867302ae) (ReplayFast.packedGroup 6 0x37f21a3c34718390dfe34681ef0bb10dae1e283bb02c101ee154807a86c3063c5454353985e2f440ee8c1a868f15cc622431f876616b218cc6cd06c10bf63db8fd71f910bbe0f182be83cf38142608dfa83c307840f380dd046e06f2176c0f901890bae2f485d285a3112416842d38bbe0ecc3fc42d1886e1e2c83a8f48800708bc001427d8bfa0bb413e874e859f3c2478d42cb8896441a162c30315250a262128882850f0a6401c81048507072c5e14281852a037213dc4b509562a1a13cc04923c109de02b8059038229d2131cb7b0222046427f8a6684ab2eac1d383c502c100761fa8160802b00540118254802b005463080191791005600f801d002909867d18f2b2025096624c91e321f603aa00ac01517e1095600e8017179908fe1748a7e8007071c00190b28437130439c4215845a3c248c941ff854212e452041f5860a01fa0f9c5731c8906e6018834121b506ce21d87bc8363109c02e419992960d440cc41af864a1f8a0ccc54b0715063617f856682e700342c0415f83121cba047c413011d02be22280ae82bb01348ed41538686489a0a1c533037105062118686825701340d740f789f62c3a07ac5972201034e00080d281e7083c23a403d885200f490f40c180260ecc0e3804d207240b425d87650ed61ccc3d78723036206bc2d68eff02ea0bbc0fa82c90cf609fc82840b18c7245a459e80838a5e058203bc30f0612039a019c5790aee394a018c077006200cc1f7803101e60184058802d0aca0584041873b006b05a407a4033806203dc01980b1005a108c44181610a5a2cc45534031816200b42b2815f01ee03cc03080770aca17443538283023a03dc2a58f3901e6018401880c11dd215942e886a704da0a0c0b48b0b006601dc01a80b10ac20db411d842d09462d040739139020e054c05e861081ef01dc058802d01ed03ce03b80b1005a03cc07bc52b068e0582079c031016200b42b2816901e603dc211816101060a0439d830300a2083409f81ee81ef03cc01a8031016200b42b2812b1e720584210842506da04fc5a080a5191e15d464c40f3806202c4016856501e604fc07b812b0132058207bc03101e6021c0f6802d027e02d4058864f0856172c0b0850f0a4609840638063028503ce058802d0aca05a40798161010604ac39d80f58606442a079c0770aca0fbc2e885d50d4e062c02d40c18aca175421580a2806b00c4058802d0aca00d4060852b02c2050420e85d304123ba40d140c1806a00cc01880b1005a159406081610a462cc47ff40c18aca17442ec802d0282030201ac031016200b40b4852d0d4e1a842828161006a08242e781ef03422cac1d6829901ce128a01ac02d016214b40b08565006a1754213842b0586067201ac02d016214b40b0841f083201dc02d403380ee02c401980f30a5a00d4199818c81e703d401980310162159407985d90a56057207ac0330062082407a803501e60a040ae4035806600c4058852d0d4e1a8401a40f58066082401880b1036603d429686a7006903d60588033041200b40cc81b302e600c42b2864f01e60574086832f01ee143c29580f50256018434785b7028506ce01986a101e60cbc031828d224906660198077065609840c640af815e076c2f98980831b00b42b28161034617ac1048215078e17520b9c0630c910576016856502c2050413d80f782d203da0a0c3ed0f3204fa07bc30309c503ce0418033005a058456e828881833ba40ce4035a42e00b42b2816903460a6407380f7099a128a019c031006600d4124914f05c2044201ac03302e6092c05481b315ea00c4058802d0aca05a4191827500c60a5489280e707fa030407b803501e6238c258885b0fe230942bb8c5681e7056403b82f7028223ac46d8903109612cc35a80cf01e61c040ae831f05a60b14482866111cd05760ff81f31202172c46e414184a208fc067819510f2218c12f825b06a500d614a80e7115e00d445e40f7849a06340b08081084e46d201ac295108e230c1288035047d03060198173005a02c414a83fd006206cc0738063224a09d412580a90c9e030429d8141115e235446c88bd108e186c28f82f90d322324404824d0dfa03dc4614141852a148448389a710fa033c29f40c1806605cc016832315ea15940b480c100c207bc2e9821b0bb1030632780330366092c054827500c60a540a0803302e602c414a80310366039c031912504ea092c03b864f116222bc46c88bd108e07ec17c815d14ca0b4c16282d111ae22fc43f86630182110424f41418332050485382f7134d066638987170dfa20342a68a4b134e21f406784b701e505ce57a8031016200b42b281690c9e143c29585230a5a03d4041812b0bb2403c0ab8237060607bc2db8061028705cc46389f30fde1532019c077006202c4016856502d2193c019824d0286152c28785230a5a03d40418261025617643478303041a16dc06381ef00ba09d40308173033225a20b9c25904aa050438a87170f0e203434e8a0902e628f212cc8c911a2139c0b983930e0e1e1212ac15906320bfc17b8a09149628f44d38405071a0a3c25b887c8333231c48c89f311de056416582ff11e1050e019802d00ee05840c6811d8842016a057c5f903b500ce016811d065a00cc05785e90d1e0662057c033016200b42b2815e806704741998325015e)) (q (ReplayFast.packedGroup 6 0x8242e941b3814a01146e28e271d663b1c62b818f06cd01d6018816900860f140d280a50482309462c8c3517b604d4154801f00e904ee0ad8015006200b42b0816903b60ccc19584170692044408c81610c2e107420f813b05860a3c07d829501da06cc308805b0c520ebc0e941db82b6005401681db0692044408c81610c2e107420f822b055e0b0e02280a50ac20d5408c84b9006205a407480e7078a0904239824f18b230d46228f93055231444d489ad08760ff2157c15b005a076c1a48161083e08ac0229251020d08ae0ad81a507a648520edc02d03b614ac0b0841d0832107c115427b864a0cb415f422b806215940b4805905b6043415f8675060e174a0edc015006200b40b480ed06021e7c15f863305b605940bbc4190455056e00a802d049a106c0b281610c6605241798348824300c40b4811b85ae0afa068c0af03b617d450b403f806205a47508ee3055239a200ac02d002a106c157803e80cf05a409080f0807f00b400a824d007e0eb431c403f807e005420d802d049a0594068403f807e05dc00a841b005a09340b0853300ce0b340be8d3c80cf00b400a841b065100fe01f8015083600c4016827b02c214942998f4106920b0c4ce81130cea22f420b803b023624d403f882502b6019c2188c9684f7005420d802d04f60b0c0b040c580621584087810915ce031420342c3805a00541268533059a115a13dc015083600b40828161082e0d220bbc015083600b421c817684a710cc0fc4177807e00b400a824d006205a40bb85250a620d2408982db057e0c9412980d108ad094e166825307f105de00a841b081100fe00a841b005a093401f8165145d00fe0168015049a1a5431c803f01a32d0412b403f805a0054126803f11f2034434a86391332106c018827b058605841a48533082e19d44668ab5128e20d403f817700ce31f213dca210062045c57387b112ea0b6416e8923145605ac3288dce807f03440168015049a1a5431c827b1682095c161803f24110b0e51086950c72266401882c31366195c7528e2f04b635ba161ca210a2a266417c8109059a3eec466427b8062045c3d88417065a068a068c02d002a106c536401581a2005414c802d04f61064081816101ee14cc31e427b81a2005414c827b15ad056e4cb888d017a040a00ac0d1005a005417b828f06920b0a00ac34702b6005431c912301a10d1e0ad80150c7203441b7802d04ae0d1c08284170692058420e80a51d8e15e4713434781a200b4022841f0653058429285330692044c20b827b824e040a0adc01501a214c40ad827b064600b4161c1611226041213dc03104f63f1c42a427b805a26dc11d816082b700b40b2846101a303440ad921104f50aae0e18d3c84f70aac068415b805a105c1a480d102c204ee20f82c281a304ec17b83490826034209dc0d100c2011c00a802d02b6107c03c82cd04a2212c47188af04f604ec19481650c710ca600a88f911d60dbc1a9834706510d4e6b583791abd0d1e0168f4102c1056e12080d1005a0d1c03f814d02b50d1e0688047002a173c03e85cd0c720b34224845517f5034602380150776090406885cf07d2173431c844908aa09e2068c34701a2107402383bb002a00b41a9843905990d4e120804702d219fc5f98bf109062f221a3c0d1083a00b4157c2f706ad034602383bb048200541b780310ac205a41a3827900c60f8c20484190c960d5420a844705ee09ac18582af01a20d4c2b98924888f18e484682cc882b0904023867f17f22ce45fb43e380c614c41a4864b07930bdc31c43bb806200b40b4841f014e0c9419682bf06af05841a4c5250a66046200ac02d0a5600540b04279806205a45ed8c2504f230f21a3c241008e00c40b483c5014a2f6c612827998b230d403d8bfa802b106420f80590792107c29585610d7a105420e841907c611641208045080600c40168169024e44d402d81c1068e00541d783bf03a6055487782bf06662b0c08c81b30c260eec3268a53074202944b480938766314a00ac031005a18a41208045002a024c12882790e69024e2f88241006223ac425890111de206c25a82050692024c47a86e50eee180c36988df014a283c4814279a04e111c13c857302d203c45e68c010092463213cc16917b6309461a835704f11166022810502020c8c20b815524a10f26295802d08b20a640b683c888c30a64081812708c10f8e016852b02c215941f1862109b61272230c41915ad1166295802d02c2107c1554455931e238c2c389a08893176c2248c1a88a704b406344498bb615045f842f7882e23a209dc2f7019e04ec25741e783ce37e220bc03102d20c8c19582be882b14ac209c02d11f5094e14c8252882315945c2440f8a320d742a2879d090910167f3827087fb0d244d840d181a2217a166c791059a21ba1fac0a5040503464d980d110910fbe29385d880ef15940b480770b8d0fae54280e6832f17642b2816916163ba40cb85d087d305a41f442af855e251a1f4d0f321d10f9e87485d887972df436343c580860694052824118790eee49e8943069224e21dbcc2318a2064460643ad8836059200ec3e70039059e24781670bb10e9e85c816721f90e865eb8c2103ba30ca1ccc42518bd0e3e2108388871b093492b435f8efa1dac1cc835f06950e2e84680b086c31d2454583610336) (q (ReplayFast.packedGroup 6 0x3140a58086818b059c18483110189059e0418075027a031414787ad0809031612b80c4827b00c45bd868b0d19031602e87f3027a020c03a856102ce26cc51480c503d2183450585f3007d031651485610c1e03120b3c7f3010600541b88075005a05840d687e1029a05dc155804f10a2046414384d507f2094c1718dc0827b00541b88a051456275c4d28a4906ba187c152408381060054018856502d204f417b863702ce176418182bf05b60b642528015027a105c03a808102da1d840824167802a00c45bd90430cea021a09ec083002a00c4016814514e6132c33a88190c65020e090841700c2017400a8031005a05a40b0850f02ce05340cf80870606172c11b82bf05820b6404182f70f3e033430a81b30d66070c0e280a312ca230c4ed88eb027a24520e2c015141223244b688f3027a24720e1c8cd145e25d449188f9027b056409e82ff04fe07ec7fe41b3802a28144eb8a2b0147129c207408387e601d6041806300ea028c0d18121806205a413d40a3805a058404180630c9601d40418063002a00c401680b30146021c0b386750b9621a407483c88147020c03180b30efe06b4090804700ea0a8400a803102d206cc01a84770482028c5eb8bdf179e2f2c5e68bd909822f6c0c882a304ed059e00a80310aca053404080870cea149c55d4121805a020c0b0807500c6017400a864b0c9a124c1c48121060e0c0c32c4121806215840b482bf02420b6c16c861306a2017a03ac0750232020c031802d02c202cc3254075805a01d40418063002a159408881670812149c2ec85d1041a114a0b3c02d103200b4434814f0612020c031882e829f005432c40b38efe00542498149029e0534135838a810700b4059808302ce070c0a68160838709c40d4cb9b211a18ca0b3c2e90165020e059802d08fe02cc0168075010503164ba85f5007d020e059802d010605840a7853516c6048407240838166020c02e802d0ac2183c20485350a5e2d8c221825701ca11b406240d1805a10440b040b3802a00c42b281690166044c08c867501870b6c06182be816700b443480b2817f08b48a140b380ba020c059848f005a09340b040b381d20054018802d0ac2183421f824b017e0b3431b816701a2093412b84e11ad202cc6b6855d050a25c2068c10d0496005401885650a4e098c54a83a50aba021c02881a9014631741be40bf8ac21834125843f002a00c4016856505ee09c487981110c6604b4293830d09c2031c1d2855d00aa01440408ee9014602fc0688c5d18dd059e31b824b022208cc82182568107049c04140e584e204642b28015075214bc12b82c50555030e18385d8810700c401680c302c21f840908ae7060e053c291824c80bb00b40e2805d02c214d4293823480bb00b40b3808305860174072863502ce071404b843f04ae0bcc0788409035a0b140e142f382ce0ba6016847e8587059c016847f01ca01740b382c304ae18d422b80e500ba059c16182570c6a071404b802d02c20b160188169035a14a40a6844301e20c9c01b8e8b1cb201ec76a40f1802a0dc4018816901e207e46f98e2f055226ca152cd5f1c22096c74140e582ce071402e802d01ca0a94161863308fe09c2161c52f0d710396136826b01ca18ca152c031005a1584195828b0c2218a20b3c02d02c200b401881c5012e044417486290ebe08d402e85610aca148c26a8633049a101407688510c22130c05e810308d641e401d81771dd2059a04bc03102d2025a11ac03102d2044c08c82e9057d071602e8015006200b41908323064a19b40e2823502c20abc152824d81d218cc138824c855f149c1838118854b148c08c82c51fd909365b187d3035a0b3412b82aa846b00b401883210cda0054189830f1fd9071601681c5029e05820e2c02d00620c84336832300ba00540b081c5020608d408c85230a4e03b41848fec846b0c8c0168031064219b41928015046907160e2802d00620c8433683250646005405e8111046b0b1411a41c5805a00c419086290cda0c8c00a85610c22071405d81af022208d61838fec83b702ec08881130c3a076a115c149006205a415f826d0232076e29180ec8367005443d41ad802a1594926405d96820054016816100ba21ea0bbc01502af053404040758a52058200ac01503b600b40b08177002b04b409381ad02ae00b40d9852b00ea058420f84190ac21af403180150062091c02d864b0c9a18bc24880e708d6051c30985590cd906ce0d68157002a00b42b280e90292042c0d98bab02c106ce03a8063035a055c00a80e901d61eb4316814914d60dbc200841d054906b6016824d035a1bea0abc02d036614ac0ab8160836700b40ab8161035b0d240d682db03b503ce079805a82af055c20f82350089055e03a802d14ba08ac0d981570176076c0b08419075e1d8a0edc1db002908ae03a8a5d002a00b405e817702c2076e0a48525022506ce03a83b514b906b600a803102d205241a480ed06020afa057c0af01a225c205fc16912e22584499890d035a02fa0adc3170ae21caa09dca5f023101d60ad801507b600c40168561027604e40a381450292058420e8419083e0d5403a80e101be0dbc42a863704ae06cc14c80150ac2056c016813b0292058420e83db0272051420f807508320d54070836f01be18dc0a3803110aa095c0d981a30aca) (ReplayFast.packedGroup 6 0x1d201cc0150aca17442ea831102d200bc8778037023a01aa017c037002a15940178039074a1084120806a807300bc00a8081006e00e41208421002a15942e8803500ce09440ca807704b6020c15484c50ff5020e018808280ef065401a8037002a00c40af8a8505ee0dc403b87fb0552020e714819b1b0901de0c7819303f900e60178031006e152c00a85650baa174454a8695006a091403382510e6a01340418371091a11cc1db803904b601dc7d78c588073013401c8031124a086c61640838e6a00d412880670406020c12d8122810700e40188077124a3d2a03bc039006206444218f4a80d700542b285d1006a0db41288203002a0db401a80370a9600c418e806b015a1d0c43b89a101aa2892035c01506da00d401b854b00620c742c380ad0e86218c4c780d5139900be01b809d00c200542b285d1006a152c2018901103608140178a3901221b8437487830f9e17842cf805d08420db4052831b015a23e202ec03f00b500be40d8901006e090421088ef054e00bc163803f82d211d201cc03703aa07640ea80150aca00e42ea803b806e109c21580d700860a640ce403983aa00e40d28035006e00542b285d50bb2109c215908d018a090201cc1d5006e00542b285d5084e00541b6803504f215cc0914035806e00542b080350072109c215842306da0d540219009034a090401f803b00ba01dc475881b11e601ac5ea837517a501de02e8037007210ac01a842700860054804856508460e940d2824102d200fc01d83a10bce15841aa836d06c21e244e38829138601ac8af405d807e00ec01b8039085600d42138043034a090400a900902d204d4612403f802a00dc01c842b201200d42e58076807700dc01c842b006a109c02181a50482179c00a856508460e942b0835506da214c46e893d12721db41228789012500e601b80150aca05a42e885d5062200e401d8145047a0ab2017c84f103a00bc46d403b802a00c401b854b0aca17442ea8a95149e00d40b48421084a40240218b09048200ec075874307e900ee01b8425006a10840b48015201215942ea8043161209042e880310a962a54527862b07e900e601a803107d603a201ac037002a159401f803501fa00e42108423084a01142e885d50622068201cc03f006a03f402e803700722cac01d8075802a01962b281690ba2175418882ac807300542b28037085a00e42e885d5062208ea02ec0d9006d00d601f80370a960054018802d0aca05a402e80650856108c04083a500ea12442708119022600d40614075802a159401b8423085602042a5803102d2179c2f5837f077e016a032c05d007e00dc2a58015006200b42b285d10baa0c44346849100ca402421283a509c21a12032c0150aca17442ea831102d2062c77490ef0c02041a02ec03f01da01741478015006e17ac215808102d243a401b8423085600542b285d9061a44d4063405d807e03b403280150aca05a40b685d504d20174877818b0c01017600a80370132402201fc037028a051c01f805d066617ac0838037002a15940b4823d0baa43bc300405d802a03840a38145006e15940b481ef00ba2c04063823d0baa108c89a405d828a05da01fc0e1028e037c0a2803f0c7205dc01b80150aca17ac2e8403f802a00dc2a580310aca05a442a8125047a17540f790ef0412047411d4037805a059c090803708fe03b201bc08300ea00b401b803f211a05848ea813c807f053c03a803701063ba40814037807e020c03a8015005a15940b480ff02c202cc58580370a6a0c3c2e8820d018d00de041816901662c2c016807502c206b4090816700ba00542b08565027a18e429b85d109aa00d43f080bb017a184c4478257015e03c401b8ed2816700b40b080150aca02cc06883ef0225039612e825b1ac902ce016803f00ea058407f805d0ac202ec09480bd0c2606340848535016614a444780e4831b00542b285d9027b00c40b482af0a4e3e42090c083002a15940cb8075051e00b4186826b01be05842938119022604842ad403f82ce01d401f813d136e18cc31b830d1f8d04f601f801502ce020c0168565160204f40b080b301da04642938196827b00b40b08121027a059c01f8b0100ea02cc08380ed03b6156c065413d82ce00fc5808015010601d4016856502d2041c0b080bd01661f8408980ed0242149c1f3403f82ce01d4016803f02c204f40a480ed00ca0a3c3cf80bd0fc104f62618105082e1f8201fc075031a04142b0805d00ea06344db860d04e2059c1918417052a0a6409e80af04ae316c6e5803f15b638b20c6c02d031a0c941968333045605820c6c167010600542b2854f02ef0054018856502d205240a3837e82db005401885650baa17445bd84ca82cf0054018802d0aca058429785230a5a046433a85d881070054018802d0106058429785230d0a021a041c075002a00b41b8808302c205340bb80870076082c06287f309962c04032877103b6494409380cb05b23de402f40c5820a040420b9250810701d402e8015005a158404180c500c6058428787e1029a05dc08c808702da149c0b3888f0996089c87c4167802a021c02780610c2a18e4184877104d60b0417080cd03661acc0e181c50146230c4ed89a90ca60632062c08300ea005406286370c660a3c186826b028a29cc8048111025a1dc2062c01502ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc48188d74833f0ecc5dd834a83370e9c1aa419586060bba0bbc239223d050e19181ae824b00041b140d58b1e0952064c579024902962c685b48137107c0a1406b889a15f201cc54b227d00662bc8573003202d40cf401f868a019a00cc0ad003215e401c4019803e2c1c2b981770af206540c380d50032008c01f806b0136341a00cc187032a007c06a803f014a0894035804d1aba341c06480191891032607c8aff1dd603240c48373071e11148f341958076066a0c8c22d08960cc20c3c573007e02ea074c60122e1035601f8e4e8033006406a80e8814b0134052409b809a026c06acf1f0d9a089406a417f824e46da0b4c4d9029a044a035c22d013a01aa094c22f0251053e2bc91b8827b15e4911401f815a15e400f8039802600e200fc0ad003d03563c9876b0e421d140d040d1830a05fc56f401f803e00fc8814091857a04f45e2406b889608b40b483950e421d1488a401f812200ec035801f030e15e401cc573007e3aaa00fc1dd0092007c3928f1f0e6e15dc2b985b90af23adc7678d611da20d0401c80d080d700ec048806b01aa053c15e833b0a0607040c8804b003e06548c68cfa832b012c00f8627097200fc5728f0283230cec5e282bd0b36012c00f80650d9a1e4c0d281230af206520a7c06b03e5035601f814e80d700ec048864f033601ac06a859b06762a3c2b9850303823b5c1d9804b003e019409a8eef20360dec3df822d045212b4228831e81ab012c00f816900ca1c84035804b003e0354112822f034e049c1da844506f60eac02f81c11dfe064472d8ae91cc501ae025801f00ca1b3439087450f261dac04d8225045a06840d38a8f0ae63454035803f1a0d069e2b98ce0833715cc01f819a8343049c0d083b5054211141118f2502fa0eac8828efe834b189c92881a109720c3c21b8281088a45820d0c3b5206a189a0c3c09103ba012400f80651fa641c4393809b02d608740c3419f807e3af20cdc5791d6d053e2bc8ea681230244056814e827b189c09e9250829f004c0a74177807e181209ec4d9226502460488c84815f164c35084bf148102462b9809100763a140bb8e8f068a13745b4813d1c72166c15e90c9022e02bc11f413d888a3a5c0ee813d02ba1da42ef8e7308b61174395417781223a5c01d8e85003e066c71c859b057a0cec0e081770d42063403b866b1ce619cc17387eb05a62c0c678844504860ed20cdc065027902460488c84818b0ed41ea8468812302442b980c483172e9437b8554818b3a3c0bb8335017715e473e40918ae6062c0cd8091151e38e2048c04b03ba1a840488e73033e3a642bc8e7d0682031405d419f8b1a06e43408b311cfa19ac25c83dd1639066e01d91ba831b164c35087b9031901ae025806a82bb05740e38f16832f1064200408399fa341c0418be8832b00fc67c419383c60ae4063418d8d42164c520866b09fa1a3a0c5c57302ef15dc74d416d881a16c209ec1dd0e6e04f20b4c22d0135059e65a80111b4d057e2bc91cc80ab46fc5788055067505462de815082a7112c1168f9e829f15cc739413d8ae616e474b41359e3e1d1411790d31e0d04a688b8174824b15dc91f41238e421d1459a412183d63e2a08ec021022b1304781410781ea031a080d19f01e31c8c3a38b3481d300642b740e19e1e406206cc22d043d0356025801f0135034624c8259157a099c32640c585a212e42d94015802a16ba061c01502a502f600a90868177005483b40b5802a411a059c0150fd902be00a8608815b00543c740a5813602760bf81852255026e00980979de205f47e7409396523ec2035c3b300d5024600a833f0ad641da041c27307061af41b64077802a405a03ac015022901ae84f835e80cf005486d4065803e4862031c015067e436a02ec32b2211001e00a8006807f00547a6403b802a48da01cc015152100de87b8042805f0b6c33081a6805b10645934015805a00dc0178421084a011421180150aca10d401b802f005a1084212803580861ed402240318412068a017c015006200bc2cf8035016a017201ac031002a00e40324031802a00e42b285d50ba20c44016809b006d00be00a80390aca17542e88311074a00b401a80370a9600c40b4842d06e60e1c1c2805b0382081c877803f00c202042ac802f00b2018c085803b00ce215459e806b0882111403a821d00ee20c441d883d10720e4c7378e85245a16144fa4077802a00e42b285d50ba20c440b4805b21de020402c810b00c200bc0168029006e100c04690d90dc2280451987830e7901d601885610aca00e402d80150baa081c01f85c10ba20c440b490ef010201640858037005a10b41c280350a961564031806710aa2cf4220877700c225f486c882280d7005401c85650baa05a402d8207007e1744188855900ce43bc03089a121b22092033c02d006a00dc14787a70ff900ee00a80390aca17542e883110ac2016c103803f0b82025c0b490ef00c226ec86c8826807300ec016c037005a10ac21185e70bd60172016c1a5005900be4f690d9105900b600a85650ba217541888037040200c401b854b002a15942ea85d1152a00d40178105020226dc20b8295051e18dc01b854b006200b488c83b5154a189a017c0150aca17442ea8311006a00dc2a58169005e44cc1f490ef00ce00e4425811d07f5019e01b82410842) (ReplayFast.packedGroup 6 0xf601e80c704e607ba12ec33f0682027c103822b808a023e1c7805a80f70ccc1a2833f0abe0a4c269817923c900f6011820104ce0c5431a85cf0b9603f40738b6304ea18541a0855f005201ec1ac822b021613f427c803c80f70d1419981ef004603f418a827f067e0d0403d804300820a4c84b8389071e05e4201805b00b211ac0e681b509a61d7c1aa857914de142c18b898312de21644bd8963130e12dc289865505922864142407b804603f413a83410abe00a40508161025e045c0da805f0a02141c01ec2ed16de092c14f803d0af20c5c4b38983011e25fa011c02300f606cc147828d04b7010411bc0a1008e0cfc1a08388836706cc100c33f06820a6c14e8afc83670d141a081b283730d141a080db046e06ce31b80e596c6127206dc29b053a461203dc577068215e491f4023868a0d041008271062a008c2bb81b30dc60d141a083430af23a0c7668ebb04b61304168899e80470d14100831504e20d04250827f01ca266c01182fb00f6120423e8e7a80f70d0418040238aee0d04011834503661b8c19f83410ac60d0c23d8ecd1d5e324475d807b0026012c90d8e530d861d140918d0b0dea036a0d9c341099103961a28341068606e4184825d01ca096c0d98d5f18ca23046b74309868204f2180c5751a9106e61a2833f06820d0c19c82fb01ca096c0d98d5f18ca35bc0dc811c85f70d141a082fb1aa50806100827e840b02c4350826b012a08ac102420186120d141a0801904020254779807f029609ac11580b1040b0d5c1f6809504d608ac06380f5057e045c09781648403006418483450ac60d0c100826b163e0c34180830b025e046445584e08403006418483450682158c1c5820506ba031c04f822b040204ea115c359025e08aa1acc34506860d621aec345068604b4088811305b2017c27d835989c229e42918638840b0d141a0838b00320c2419f834306420c9410282b7060e18d431c8b5f0d9643e40d18afc86ab25cc4f18a1d142a16841ef41e5867e0d041c48036832b07941aa819486130c241aac27303c50c261aa8315032b2c2c0ca80e9861207bc877809f041203a2184c34506820c24355830f0c722d7c08c435586aa07961a2834303ca07b416880c706af04b432d918286ab0d141a086a103ca07b4063832f04d604b4058811086a725ec47f816b124d08de147828d230907d604a82d706a208dc0fa80c686a30a541499184869f0d3c52d8dd31f3a35c21a7cd791f3a37e21a5ce151c0d0d26199833f0686045c8db901d09f610642ac83d8844743fc01f8c7681b7096c10f8223044a0a8406d41818302061a1a3d1ad02410cd6222826f07010cc617b8dd4865308447db4327809247d46eb42658516099218fc22d15f60c7a101c12701f20bb42818179088a089419382a1022e1f84101432784420b3c3a281c10ed2443c835431f801e02fa129c011235d08be1178252863b11bc0d7431b933621c406788ce835f12841c081f9141902ae125804104fe013c00c838112e621b444e81af015633120abc095028a40240ab813f827e0fb40ec86be83fb00640fe4315803209fa12ac12104aa42c20c1c59703d604848588fb71dea0adc10880c704ce060a129d0b104a6048217fcdb300323b2217bcd8b00323952179c2a924550bc670482ef8ae23872174ce29199e07760ee80f10fb10b8e116844b1e260a845d342e19c1e09bc709406b999201ac70742db8b2a1f6a169c04d0092322a120cef302fe0ed41f6824085a307640ab84e0859b162c2ea85d30d523edc20042c7861244f20abc09507fe055a019c57700650b16118844f069e416c3b584b90de62ed2161c5790ae60ae47558ec900220602160c5770af23aba15cc57923bd0abe26091b281b749440bc813901b500ce01981811d99081618a811902221ab410240278b2e078c3558027209a174a131c6ab04c5060e07d870883030134154818305520134815818120e10ab62b9860485570f345774147828e4942013c1e30bb1008e013802318c50a9e2bc922e854b15dc8a442a38af2476205dc573017504c61958130850f00ec27042858d663e82140c147018d00e62a4803884ff45d413f803f1aed09e62b5827884ff45d42b9803f1b6509e61e8846306b107f62b981fc812745148a3809284e70ac4141426989721a5a0c9c59b0325069600981a484b3071c81b42578a52055208ec3dd009604720b9c01b06ee0da40b98365155d067e1ee8377033d09560e082a1059d094e0e082a115d9094624e8636826b012c09a424d89b60f945b89023071a0e8a02ec1d322aa0172122c33315ea4422120c50107b108fe009800f19f108f626f9195022614cc57c423b828a0442098c4d1065e04c211cc243087908d606584f9150508ce0a684e0845713ec02c4229857e0b5c02e42278232156c089421b889a45da102c4ff09c1080e27c84e0840307240dd41fb80221e820f9c42501ee4022070c0e1210507a61e086ae83bb11347d4401d8b1e00741b583a48057112c01541db89c213fc0884185845a33320c1c18503063d2a0ecc4fb09fe46da0d9d1f705e234e2098c131022d06be0d7822d0365071626d8ad8838708b466541b99ab6004c69741b3846236020d7ccad045e334a0d6c1ad0026004465f41ad9b5e003c68141a7a04e30740048cc6834b30c40058d888343)) (q (ReplayFast.packedGroup 6 0xce019811281270d042b1834301362e14182810f0212208402b8059129a222416c841909d60afc200806100fa174c4a88661066e0b544ab407d867e158c1a185c9028219a203dc031004e0d042b18343005202a4093888900a2026c5c2810f1042180402c894d05b210642758401023e018438586d51026022c4a881f10b76074a028c12706820d0c31e85250066028437340338682016403f87788063009c019803100a205fc07b863c80a3009c019803100a20c0c9284051804e07bc01ec20904b900ce1a08343061e026c03e853321de0f1c2004031804e0d041a180310142027c04a81ef08020c0c3414031804e008c1a2833f068600c42a4854b07fe1494235827f1616046418182bf03de43bc199820900b6091c1ec8335012500c609f9091008a010c14c8030805f226436b8a06804f00f401183450682009c017803301fa0a3c14e80ff01762d7c31b4033805e12e40118027044609fc01e8033067e0d042b1834301ce01ec0238373019e191c02880e51bf1033e1a2833f02f2458412184f908d1014600980511c0e37a40808cca80f7038c013803d00460d141a08293051a01ec0bc895f10b21a2405d80cf071622ea073c023068a0d0417840e384fe008c1a2822502f2038c0c28dea81c70d0c011802704fe08940bc8065067e191c11180330682038c072cdf7023a3812071c3430046009c13f822502f2019419f8647005e12e4111803d068201441b98047051a01ec0d980ba80cb070c6f4405180962a8c0288de719920b8c7064051809600841dc402f80460d14013822304fe00f4019833f0682158c1a18065005e03f40f3807b008e0dcc17880e3044a05e402840e38026038c1a683f70ed607043a381bd054208846fa8de881c71114218844b22c2332466b88c1199501ee01e80fd04fe0c8c011804185360a4c0bc807b0081014601e8201005e03f4011827f0646010403d825a80830d1419f83410702092c237815b12e500be013803d00460d141a080e70176080401780e5007a0a34071825a805f00f4011802701ce02ec100827f068a0cfc2af85630c6e18cc14681a905160a3c0208119022604bc027805108d606ec30885cb070200bc2e0835481770d141a08271094207e405d899a81cf0d1419f80ff02f24584093824315f2152423440bb86820d140fc84a10d120c8c10080bb05260a544388047019e233c1d8815481bf0d1419f8341063902ee1a2833f0abe02ac8f2846e81570d1419f83410abe18440d74027807a0ccc0198023068a0cfc1a0855f0686009c09090b103d607d406d81b9039a090487a831c80cb00f413a8033004600a413f80ab10ea0194054817922c2049c14b8777114a28dc51d84b705aa1b42032c023006600f413f80ab00ca096c191829b00f501961a2833f00c902ae1a2833f0abe0a7414a829901fe0d4c0e690f500cb0e042378a10807b158c13980f503c606fc063403380660acc58140338066019401980fd04fe023c1468291051600f41a2833f0abe02ac8f5846e8157008c1a2833f0abe18441c080ab012725cc47b816b1241023e07e8345068203ac39f80e680cb099c100912480670acc011806501ea064c147829d052a44940194065856601940c9809f073e0102032cb07064601941998023068a0cfc1a08bc506760af40488111009e0464097804109b211ac3d3829b093a134c79d81ae80cb158c8468155057a1e52019c345067e0d042af80ff23d60c72013c1eb012a3eda011c02702ae008a013c027068204f4013834306820a9c13f808f0026009c032831500460d041a18579040600ca047c027067e0d041604065811e0d0409e857704fe0cfc0d68065067e06b418a83410af200ca032c3410ac60a9468580650245023e1a08343054d014e07e828d01d500f61a2834101f200f402990950e620ec4146921280a73ec43ee8a54807b0cfc1a08afe804f00f419183250346008c19f8341004e2bfc0294027811e00f419183210ac6009c523408f807a0c8c19281a300460cfc1a0856315fe014c0e68a4680a70c54047403d80460c540298093007a158c0dd808f811e0cfc1a08343029e0b0c1514093867e0d042af8563068603e40bc91610c0241ac3bb80a10a020f6404985c304ce067479a8046811f0d0405d405380a6023c011833f0682062406381a305ca0b64088864d15fa037c3bd863683130cfc1a2827f00460d0413380fd040218dc2398afd03120a4c0bc85790ae6057c15c82611d89014e0478023067e0d0402980c701fa080403d8afc80a7008c047821700a6028401e8345067e0d042af856306860cac16f82e703a2068c3098f7107122bfc3de854914c1085e19f8341042e031c0d19135071e011210bc0fd040201ec020408f862a008c1a2833f0abe0cb4199809f011e085c2ac820f0082011407c9097048e11ac83e4217813e016c02b803d011e0ccc196831500460d1419f83410abe0d0c1c791b1008603e412391ff0c261d7c8a382cc811f027c196803d062a0cfc2af85630686023c107821700b6015c2848ac10b860f3c1ec408f813e00f42b18045011e084c115841b0ba908ae1968315013e011404781c9057e0cfc199855904260d0c11580590f2e0f62115c03d004604bc18a856302c2052409d8a790ba5023e19f8341011d00f619f8341007a027c10382090455) (q (ReplayFast.packedGroup 6 0x1be28087a880d301bc0348031016a049c8b0817900e207240e580c70516090c384807ba2ba11a2038c17922c200c401d860120d6019428083d920da16441cc81e105161c22037c06901f601bc158810680df03ec0348283018e298c7d94069856e051a02ec24500b90196300842520d5017e2bc83f11ca1015e23483b480a700c43d44051824e0164108906a808f088413e821e8007074470681cb1baa04cc0658445169e2d4c6f38003006a119c22f8df71c1200ec01982f30181000e6f381cb1baa0744706813301960cb42f880031c2602d40988045815a11a2015c13305da45440654017809a08b400b82210e8a00c40568c1f005637da00bc04d002e34dc116800f006a0a841548e1305c22e9422284b91f1a10dc3c6878b0f261ccc78e86ed0e8e062c90180b701b20704077824f02561c240378222802f08b40078035002e0a841548e1305c22e9422284b91f1a10dc3c587930dda1d1c0694017801e02fc00b8031183d010e0938b1f04d60a3c1458178808301347068d7702de003c1168fdd1c2209640ae87210542075477d80ae807b001c09382350c7900d601f8034806f16740e240359c4a383a019c03f069500c601180068053045c12b8110804f18e439d849c80470cfc2b18343004e00c4014803300c2008c2ec85d1041a07bc874830f058e0c0c31c8035092e00f433887ff09fa05040d881610142179c01b403d868a0d0c02240358062008c0148027006601842b185d90ba208340f78303064603a2011c03300c200a435586a10d5200d404f803d008e031c011826b00a1008e01486ab006a027c354803d008e031c05080330062008c07c8161026e010408b813704fe0d1419f83410abe0d0c16c82d705ba017c2808042808309fc1a2833f0682157c1a184fb091e13f4020804280a342341ae4047868a0d0407e8201051e0942022c1db023100f601a803d046d010e309838112e627e418b83dd00c901065e08f44807b158c018803d0baa00a4355827f004601040ce40358ac600c401e85d5067e0d0479a8563006200f42ea91b1006900f601486a90d5600cc030802703de0824103809f008a015c02d8421164900ce01880230446025480480311de607b404a808100520d141a081b904d602c43508194805300c40118345068200a40198061012a3bcc01e8689094209c40fc89fd133620dc205808d0dc2200c3c180431462172c5138a390ae2379c12f8e108087147c17c869f0aea0f8201ec031006602548044033868a0d040198043007a0c4c186900501d900f6028803d0062009c2b181ef0baa035c0234051808600f40d1828d011d011e0138033008600f40f78345067e0d0480280510712014c07e8046807b00c419f85630686027c01e85d50bd2456c10985eb201901461a28341200a158c13680c701da2e145bd813102c1010e0198023068a088c0188027068212840fc908d13fa233c0388069129220dc188809f03dd00ce0118031004e158c2ec85d11616083487481ef06060c3c928830306460d14111827f06820d0c1238033094207e44fe899b136a25dc10e806507ba379a019c30f06060d141a080ed0f9a126a018c031004e008c1a08563068600cc050809f012a026c20080510e76149429885d300860c8c09d807d00f603f451a407d840218ca03dc0df16623dc2021c3450682089c07686390d12040c0fc831a806700cc0188023068a0d04014804300c201fc7db814b00f601f41358205068a0d0425081f9106e266c0fb808b05ea077c370407d868a0cfc2af835101b606e405591e501bd01ee018804300fe052c300807b0ab203fc1a8817880f7010c0bf83ab0c020704093803100fe052c1ed802700460cfc1a18241044a058c8aa876106920dcc150834e808700c41a085630686010c093805100b22e140cb404380620d141a1804306460c9403d83070d4e098a03dc3410686158c2e9841d08022e1439d8525044e03b40f24043868200c40138345067e01ec199832b00fa074c049805923fe010c20d87288087011414c80428127158c20c83d70b7605942e9407d86820d0c2b1805700b604bc20c877902ca10042e98b8500fa04ea03dc0310ac601ec2ac805b00ae17ec096853105d6031a03dc031004e0cfc1a08563068601ec2008549170a149429883d9027604642e9915b065d01ee0138419083600de0798044806700c41a08563068600cc03d80930232189c08b8b85025a02ec200909108320114021803700b60a641078280817700cc0498117025e158c0188119170a23ea055c35101b606e40554093806601ec0188345067e0d0c04983ed00fe0764168810b0c9e222402b805907b2167c2df82fd12ad024e292803300f600c40138023068a0cfc1a083430ef2100484880590aa2011409391ff09c203cc19a894480f70d041a180a1012a026c3418400806700c40138023068a0cfc1a0856306860a8403d86470066028404a84010446152439d8525064e11ac4a4894d128a10c47048dd9004241c2019c031004e024c45b815900f6008c1a2833f0ac601fc019812d025e47fc0868945129a145c05d805b019e174c18383ad008a010c14c833c819f24fc1a08343083a456c2e4840103a6256c2cf83b10d6205b449d40bb86820d0c03f8345067e158c20c83d90802059419a85d302760ec42f483231f69) (ReplayFast.packedGroup 6 0x3812011c2230aea380c63a83dd003e012c08a8f0304d2381200fc0030c8d00768c583f11bed005e0018cc6802b00546fb8003199200ac1d5801d002e383a00ec0151bee000c664844b003a384c7c4878b1aee05dc70540179aee15a42f8858b0186019c0118017039a46ac07a8b1b00b5005e0198de7002e375200ac56b07aa35dc2c580151c1207a400f8032802b15ac00a401f80c6000c00e806b0982384a002c03f000a07f400ec02d1bcd00160fe918103fa00148df84df003a054405e4005806600e4018802f008609bc2228005024a2a3c0018075034e010418c4005807a010c5d282a1003e2a3c001802f1bb201446668011009a413c00281c11dee15541d590691c39010e547802f008200bc0018a8f007a010c01a80b500063334022805180624642022c2530aea0a845208e20808701040fd919a8083013492c403d951e000c01780750972137419a82ef086e1e2c0928ef70c8e3e341a6804d06ee00c460c4039805e01d48c5402f807e00b66bb802d016a382200bc01700063322016c0751bee000c6648031183e0644705402b805a00d40158de6805b379c2f880111aee054c0bd81c11c260cec6ea8017008100ae00882c4805348a4709401d8ae215d47134007830e379a001c127005a000c300906b00ca007401580290062494408980f704f6029c0038303010d001e01583b5000641ac0188601024e00a4089828900ca00b400e925104f6029c0cc80610a02058426b80b501ee02a415f822906560b7406680ad0fe6001c1ec846904da167c2f88615005e00e405188a10dae28b201cc8930dae2762015c01d000601948358601005a049c01584fb01ee0584294925102360c940a18031010e029a015c01d005a189c16b86ca803b000c032906b0fae049c0898029015a0072014c00300ca41ac30083b502f214040188161029a052405383330209007609381130006180400e80290dbe082c10c80070ac6026c2ea40298c4e0aec15a81270226000c032906b0c02140401480c704920864052816107b214cc8ca402980060ccc0188fa6803b049c089800300ca41ac0188169028a01bc0b04003805a000c190801d0c4e0aec365401d805a000c190832503a6007429485250a4e494418180290b76175a014c003003a14a492883030a4a152c09380870085007625c8003024e00742a884f909f60ed40a180290062049c3d48a730f9500a61da8225005a000c190832503a6007413c803b03820f6c014803f0062052c92882a10056053c01c839d0efa1b3c0eb82a280730134151402b8066068401592031ae237441678dd280571dcc3be871b0d9e05d40eb8d708053154401f8400803b00ec016800306420c940e9803d057616349288313015a42241918321016a092402b4003805a049c00e800300520b6415f823d015a000c093801d016a00b40e0802905420b6415f8315008a0eac0198223064e00ac25c8af90a92044c29a803907b2073c59884690dbd011601c801d024e010e01887ca8073007405a8127000600a416c802d057e0c5411182a1038215442a58af90972199c33184df00660c9c01583ab00b2014421584290142074c2e087590f5215a4234402b87363bf478e8dd117123762001c01d04fe070405a802d024e00c401f80390272052402182d922a200ac313844522ba12e4056803b09c20c5401982231fe2000c8fa908b07ba0e743ba87730dba1c6c0398171011201641d5903906c1010e018801d016a049c021804501f6090c8b080ad00f5011601c802d003a43bc0638051042605241de803f005a0114200816109f6017436540458aa2106402e803d805a02d401e404380720524018802d003a43bc09383b502f2457407d8161018e001c02882130ac60f3a01ec4e10d9500e6016801d21de049c928811305b20afc26884d9007205e407d8161018e0144109841900b900e6093811324a20b6401682bf09a202d401c80fb048601148b04039803a494416c802d057e0c5411181270226137c01984d909a2193c25c82a1007e00c413f8559018e0144108816104ee0f346ee81a5066230640cf8dd2803b007416f8039028a099406380dd065100e605681270072044c016803124a208a42688169016a00740b0803101321ea402c84690832090c06e8084807302d40218031003a0b7c01f802d024e053401e806f22d2014c02c805109f201e40e980c701aa001c14b8038807b053405a801d024e00f402981610556026423480590486106421180dd00bb164c2ea403d829a02d400e82df005a0a1c365401d806200b409383b502f200f4232805d221226dc199832b03a615a411c82bf24a201f40a6801c80bb0ed401e846502f200b4093823b028a03ec16c82bf02260cbc0b4805103e6058201ec05d028a00f202ec031005a02d4093805d00d201bc0624069815a049c02c8179006226dc1da80b5008600fc234854909f245a408980d500f2001c01cc637019200cc0fc8a2313ce0e4c4fe402d815a00c4034803b016a049c03881cd005a024401c8af909c245743d4402d960e01a4038803b016a049c3d4807d036e06d4016811309f2138429283ee805b00ec03481270f5201f40da81cd0392053403f90bd005a01e402c407fa34a40fc577407d816a189c92884f9046501c6034803b024e1804835806500de0f6483681210731)))) (q (q (ReplayFast.packedGroup 5 0xbc008857305460ae475580d1045a0f2c12a804b22050056002803f0022002c009c56d067e3cfc151400b8ae600240018181047e004c005800f0ada020a008c009007e4724002400d82fa0362002c03f016a02b40068009000633247048dd51bee00442258015000a383401580330b32441c3918fdd1aed005600480291aee02d4004800d1baa0aa40018cc91c1202b46fb844b045a0b3c0e38f1314b2383425c90cd006500262bc835b002a007c2b885790006333c00b918b067e37b4004803500ee019c0148e23231235f2004c5790ae2007400d801f0042000c6678ded00121b1c3778f1f0e8a1b343ec857501c21134118821b008e12dc2fe40218af20d6c00a801f0ae215e4001804d0092333c00b803304462c348c5401f816a007a00ec5790ae200c461240178af207ec026804900660b6c1114015a4b600360188021006e008c00a801d00660094111827f00960f74013923d00160454014800d000a01dc00b4027806e00542cb801d0066009411183dd0096008401180b30342045478182690051009601b8023002a0d6c05a801d006600946b98597160e42c40f58029007a0a842608d2108f601b432e8f0d1b061a541278026804b00dc00a801d0066010458390b1024200a415081c123020094010831f0071009623d90670f261d1c85780248083008c05a801d160e00f60a28597216207ac0908397056e41b47db8a7301ea013c1ff80c70226400c84084e109f22dba010c031002a0084111801b1802010460d8553045a095460e4037802a02d41774023816a008c1778014804709fc00a8023001e0092011c03700462c1c1114023806e0af419d80050b3600d400a801d006615d40c680231be500e60018c9c806f00740198029002a047411180350ae208bc6f64015807e0052015c3b30055005605a8e09003a00cc2a98df70006332401583b3002a3832012c5710071007600e803707e20bc200ec01d07e2379c8c0801d84fe0094001801d0b3a00f2020c00317c90096020859d004a0f0c0cd856d006a15c4711805500060ba2020c3f10b3a01540018025078600a46648e0d033607742b68034807b004c1f88041007a3322020c5710202333a01ec44b220e0fc40788de68073000c6674029807e00a2017c23f02cd00b69008186804b09340f4400d801a05ca000c0010139008e0108134803f15e41774017805a10bc1c88d751bca00bc0f3801f004642c409082a10382009457d822d002d00960f585751c06165c0128d35030629cc66383db01e22e2a017cb07004600b601f8df68047007c6ba8dff0446012c1ee8c750aea380c0118dd3038e0454781904f03fe) (ReplayFast.packedGroup 3 0x3cc48c34013802208b400b859702461bc407887d90ed61e4c007800b007e00142b985770026113410d80b90bfa3e5c2ff40138ae6002475b857300123c2c15680131d89005e05a8005007e057a005c0b5000a004400c8009000600fc0058d051d82003c11680010302012c72683471919002e0018009007e002c8ef800480170044002800b0f161e4c38d80158e8e003600691928017002401f800b002a130456282af015a3ab200ac009007e000c0028317002200646868ecb001e0004026804b05ee08bc64940018022003c0028001012d002e0028009007e15cc17f8011007e0014260800b002a000c002803f0012)) (q (ReplayFast.packedGroup 2 0x600686f11e2200543ec8019002e00441168001001e002c004803f000a004c00d82d31c95006e2ca82cb055a006c016910280371654059805e802706ac0094015802200143918014801b004400287210e8a003200cc017002208b400780050ae615dc22691b3043602e42fe85ff097a439432a87df0252) (q (ReplayFast.packedGroup 1 0x1f640068f110de20044116800b001200fc00280190002003c1518f290b2e095475c80b31d4d003e008800b001200fc00282a9042a063c01d8031188d) (ReplayFast.packedGroup 0 0x1f8009000e002400180050ae600fc6838005001200fc2b982ff002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33853 : (runProg 6 (evenMask 217) (s33853,get4 s33853 0) p33853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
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
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h70 h73 h77 h82 h83 h89 h108 h116 h119 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u6 := (R u70 Z247 70)
  have u13 := (R u77 Z618 77)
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s33853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1218 32),Z4634,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,(R (R Z6793 u82 82) u83 83),Z2025,Z2025⟩,⟨Z2983,(R Z7594 u83 83),Z2983,Z2983⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4124,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1425 32),Z5368,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,(R Z7118 u89 89),Z2209,Z2209⟩,⟨Z3189,(R Z7702 u89 89),Z3189,Z3189⟩⟩,⟨⟨(R Z613 u108 108),Z4298,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 Z1599 96),Z6193,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z7254,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3437⟩,⟨⟨(R u51 Z954 51),Z4458,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1845,(R Z6470 u116 116),Z1845,Z1845⟩,⟨(R u51 Z2638 51),(R (R Z7498 u82 82) u83 83),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3996,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4674,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R Z6810 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z3016 51),(R Z7616 u83 83),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u70 Z392 70),Z4168,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1466,Z5666,Z1466,Z1466⟩,⟨(R Z2239 u108 108),Z7178,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u119 Z3248 119),(R Z7730 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z694 u13 13),Z4344,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1643 96),Z6282,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),(R (R Z7307 u82 82) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3495⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4498,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1905,Z6574,Z1905,Z1905⟩,⟨Z2748,(R (R Z7517 u82 82) u89 89),Z2748,Z2748⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4046,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1333,Z4712,Z1333,Z1333⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6837 u89 89),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3077,(R Z7642 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z504,Z4212,Z504,Z504⟩,⟨Z1519,Z5863,Z1519,Z1519⟩,⟨Z2312,(R Z7214 u82 82),Z2312,Z2312⟩,⟨Z3317,Z7781,Z3317,Z3317⟩⟩,⟨⟨(R Z748 u13 13),Z4390,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6403 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2460 48),Z7336,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3557⟩,⟨⟨Z1095,Z4550,Z1095,Z1095⟩,⟨Z1956,(R Z6666 u116 116),Z1956,Z1956⟩,⟨Z2781,(R Z7550 u82 82),Z2781,Z2781⟩,Z3817⟩⟩,⟨⟨⟨Z300,Z4080,Z300,Z300⟩,⟨Z1380,Z4878,Z1380,Z1380⟩,⟨Z2179,(R Z7055 u83 83),Z2179,Z2179⟩,⟨Z3135,Z7671,Z3135,Z3135⟩⟩,⟨⟨Z545,Z4264,Z545,Z545⟩,⟨(R u96 Z1557 96),Z6002,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,(R Z7232 u116 116),Z2342,Z2342⟩,⟨Z3392,Z7847,Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4426,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1773 51),(R (R Z6426 u83 83) u116 116),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2510 113),(R Z7371 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨Z1177,Z4594,Z1177,Z1177⟩,⟨(R Z2002 u55 55),Z6748,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2864 u55 55),(R Z7576 u83 83),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1232 96),Z4646,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),(R Z6797 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2989,(R Z7598 u83 83),Z2989,Z2989⟩⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,⟨(R u32 Z1432 32),Z5383,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,Z7130,Z2227,Z2227⟩,⟨Z3202,(R Z7709 u89 89),Z3202,Z3202⟩⟩,⟨⟨(R u77 Z647 77),Z4312,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1603 96),(R Z6212 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z7262,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454⟩,⟨⟨Z989,Z4466,Z989,Z989⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6506 u89 89),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2648,(R Z7502 u82 82),Z2648,Z2648⟩,Z3688⟩⟩,⟨⟨⟨Z141,Z4010,Z141,Z141⟩,⟨Z1312,Z4682,Z1312,Z1312⟩,⟨(R u112 Z2074 112),(R Z6815 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3022 u57 57),(R (R Z7622 u83 83) u116 116),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z459,Z4178,Z459,Z459⟩,⟨Z1484,Z5748,Z1484,Z1484⟩,⟨(R u48 Z2248 48),Z7186,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u119 Z3254 119),Z7734,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u77 Z703 77),Z4354,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1647 96),(R (R Z6351 u82 82) u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R Z7312 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3510⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4514,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1923 u69 69),Z6584,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7524 u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4056,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4722,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2144,(R Z6850 u116 116),Z2144,Z2144⟩,⟨(R Z3101 u108 108),Z7649,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4222,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1523 32),Z5869,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,(R Z7218 u83 83),Z2327,Z2327⟩,⟨Z3325,(R Z7786 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u77 Z763 77),Z4400,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1723,(R Z6409 u83 83),Z1723,Z1723⟩,⟨(R u112 Z2472 112),(R Z7344 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3564⟩,⟨⟨(R u70 Z1124 70),Z4562,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1960 70),Z6732,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u119 Z2821 119),(R Z7558 u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3828⟩⟩,⟨⟨⟨Z309,Z4090,Z309,Z309⟩,⟨Z1405,Z4979,Z1405,Z1405⟩,⟨(R Z2183 u108 108),(R Z7083 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3152 u121 121),Z7685,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4272,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1561 96),(R Z6114 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R Z7238 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4434,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u33 33),(R Z6437 u83 83),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2553 113),Z7381,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩,⟨⟨(R u119 Z1189 119),Z4602,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2009 119),(R Z6758 u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2870 119),(R (R Z7580 u83 83) u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1241 96),Z4656,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),(R Z6801 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2996 u121 121),(R Z7603 u83 83),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z378,Z4150,Z378,Z378⟩,⟨(R u96 Z1446 96),Z5411,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2231,Z7143,Z2231,Z2231⟩,⟨Z3208,(R Z7715 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4326,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1607 96),(R Z6242 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z7273,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3462⟩,⟨⟨Z993,Z4476,Z993,Z993⟩,⟨Z1871,Z6534,Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z7507 u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3704⟩⟩,⟨⟨⟨Z159,Z4018,Z159,Z159⟩,⟨Z1317,Z4692,Z1317,Z1317⟩,⟨Z2084,Z6819,Z2084,Z2084⟩,⟨Z3044,(R Z7633 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z476,Z4194,Z476,Z476⟩,⟨(R u77 Z1500 77),Z5780,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2255 48),(R (R Z7204 u82 82) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7742 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z707 77),Z4368,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1651 96),(R Z6362 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R Z7320 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3519⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z4526,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1929,(R Z6629 u116 116),Z1929,Z1929⟩,⟨Z2768,(R Z7532 u82 82),Z2768,Z2768⟩,Z3761⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4064,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1362,Z4736,Z1362,Z1362⟩,⟨Z2159,(R Z6863 u116 116),Z2159,Z2159⟩,⟨Z3108,Z7657,Z3108,Z3108⟩⟩,⟨⟨Z519,Z4234,Z519,Z519⟩,⟨(R u32 Z1533 32),(R Z5973 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2331 77),(R Z7222 u83 83),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3331,(R Z7806 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z768,Z4408,Z768,Z768⟩,⟨Z1749,(R Z6414 u83 83),Z1749,Z1749⟩,⟨(R u112 Z2478 112),(R Z7350 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3591⟩,⟨⟨(R u70 Z1141 70),Z4570,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1967,(R Z6737 u89 89),Z1967,Z1967⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7567 u83 83) u89 89),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3832⟩⟩,⟨⟨⟨Z320,Z4100,Z320,Z320⟩,⟨(R (R Z1410 u83 83) u89 89),Z5158,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z2188 u108 108),(R Z7093 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3157 u121 121),(R Z7690 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z567,Z4280,Z567,Z567⟩,⟨(R u32 Z1575 32),Z6130,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R (R Z7242 u89 89) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3418⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4442,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6448 u83 83),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z7489 u82 82) u83 83),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3660⟩,⟨⟨Z1201,Z4614,Z1201,Z1201⟩,⟨(R u119 Z2015 119),(R Z6766 u83 83),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2946,(R (R Z7585 u83 83) u89 89),Z2946,Z2946⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1247 96),Z4664,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6806 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R Z7609 u83 83),Z3005,Z3005⟩⟩,⟨⟨(R u70 Z383 70),Z4160,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u96 Z1456 96),Z5503,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2235,(R Z7161 u116 116),Z2235,Z2235⟩,⟨(R Z3233 u55 55),(R (R Z7720 u89 89) u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4334,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u32 Z1631 32),(R Z6269 u116 116),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2406 48),Z7284,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3467⟩,⟨⟨Z1004,Z4490,Z1004,Z1004⟩,⟨(R (R Z1894 u33 33) u53 53),Z6542,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2724 113),(R (R Z7513 u82 82) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3716⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,⟨Z1327,Z4702,Z1327,Z1327⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6829 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7637 u89 89) u116 116),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z484 u9 9),Z4202,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1507,Z5811,Z1507,Z1507⟩,⟨Z2295,(R (R Z7209 u82 82) u116 116),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7773,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z724,Z4382,Z724,Z724⟩,⟨(R u96 Z1655 96),(R (R Z6380 u82 82) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),(R Z7325 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3525⟩,⟨⟨Z1090,Z4536,Z1090,Z1090⟩,⟨(R Z1950 u6 6),Z6646,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2775,(R (R Z7540 u82 82) u116 116),Z2775,Z2775⟩,Z3810⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z4072,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨Z1373,Z4772,Z1373,Z1373⟩,⟨Z2169,(R Z6873 u116 116),Z2169,Z2169⟩,⟨(R (R Z3126 u53 53) u57 57),Z7665,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z531,Z4250,Z531,Z531⟩,⟨(R u96 Z1547 96),(R Z5979 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2337 77),(R Z7227 u89 89),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3339,(R Z7820 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4418,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1763 u66 66),(R Z6420 u83 83),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2485 112),Z7359,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3616⟩,⟨⟨Z1151,Z4584,Z1151,Z1151⟩,⟨Z1971,Z6741,Z1971,Z1971⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7571 u83 83),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3849⟩⟩,⟨⟨⟨Z335,Z4110,Z335,Z335⟩,⟨(R u32 Z1418 32),Z5248,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,(R (R Z7101 u83 83) u116 116),Z2203,Z2203⟩,⟨Z3180,(R Z7696 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z593,Z4290,Z593,Z593⟩,⟨(R u32 Z1579 32),(R Z6178 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z7248,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3432⟩,⟨⟨Z942,Z4450,Z942,Z942⟩,⟨Z1828,Z6458,Z1828,Z1828⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7493 u82 82) u83 83),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3666⟩,⟨⟨(R u32 Z1210 32),Z4624,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2020 119),Z6770,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2965,(R Z7589 u83 83),Z2965,Z2965⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1219 32),Z4638,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2030,(R Z6794 u82 82),Z2030,Z2030⟩,⟨Z2984,(R Z7595 u83 83),Z2984,Z2984⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4126,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),Z5371,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2212,(R Z7119 u89 89),Z2212,Z2212⟩,⟨Z3190,(R Z7703 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R Z614 u108 108),Z4302,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u96 Z1600 96),Z6202,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),Z7255,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3439⟩,⟨⟨(R u51 Z955 51),Z4460,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1848,(R Z6472 u116 116),Z1848,Z1848⟩,⟨Z2645,(R (R Z7499 u82 82) u83 83),Z2645,Z2645⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4676,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z6811 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z3017 51),(R (R Z7618 u83 83) u116 116),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u70 Z395 70),Z4170,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1471,Z5743,Z1471,Z1471⟩,⟨(R Z2240 u108 108),Z7181,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3249,(R Z7731 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z4346,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u96 Z1644 96),Z6285,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R Z7308 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3496⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4502,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R Z1919 u69 69),(R Z6577 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2749,(R (R Z7519 u82 82) u89 89),Z2749,Z2749⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4050,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1349,Z4714,Z1349,Z1349⟩,⟨(R (R Z2135 u73 73) u121 121),Z6839,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3078,Z7645,Z3078,Z3078⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4214,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1520 32),Z5864,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2318 u13 13),(R Z7215 u83 83),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3319,(R Z7782 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z749,Z4394,Z749,Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6404 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2465 48),Z7340,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3559⟩,⟨⟨Z1096,Z4554,Z1096,Z1096⟩,⟨(R u70 Z1957 70),(R Z6668 u116 116),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2782,(R Z7551 u82 82),Z2782,Z2782⟩,Z3823⟩⟩,⟨⟨⟨Z302,Z4082,Z302,Z302⟩,⟨Z1383,Z4924,Z1383,Z1383⟩,⟨Z2180,Z7059,Z2180,Z2180⟩,⟨Z3141,(R Z7675 u116 116),Z3141,Z3141⟩⟩,⟨⟨Z548,Z4266,Z548,Z548⟩,⟨(R u96 Z1558 96),(R Z6005 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,Z7233,Z2348,Z2348⟩,⟨Z3393,Z7852,Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4428,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1775 51),(R (R Z6427 u83 83) u116 116),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2516 113),Z7374,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3632⟩,⟨⟨(R u119 Z1178 119),Z4596,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2004,(R Z6750 u82 82),Z2004,Z2004⟩,⟨(R Z2865 u55 55),(R Z7577 u83 83),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1235 96),Z4650,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),(R Z6798 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,(R (R Z7599 u83 83) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R Z374 u6 6),Z4138,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u96 Z1440 96),Z5385,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,Z7137,Z2228,Z2228⟩,⟨Z3203,(R Z7710 u89 89),Z3203,Z3203⟩⟩,⟨⟨(R u77 Z648 77),Z4314,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1604 96),Z6221,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z7263,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3455⟩,⟨⟨Z990,Z4468,Z990,Z990⟩,⟨(R Z1866 u108 108),(R (R Z6510 u89 89) u116 116),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7503 u82 82),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3697⟩⟩,⟨⟨⟨Z150,Z4012,Z150,Z150⟩,⟨Z1313,Z4686,Z1313,Z1313⟩,⟨(R u112 Z2076 112),(R Z6816 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3031,(R Z7624 u83 83),Z3031,Z3031⟩⟩,⟨⟨Z471,Z4182,Z471,Z471⟩,⟨Z1488,Z5750,Z1488,Z1488⟩,⟨(R u48 Z2249 48),Z7187,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u119 Z3255 119),(R Z7735 u116 116),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u77 Z704 77),Z4358,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1648 96),(R Z6354 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R (R Z7314 u82 82) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3512⟩,⟨⟨Z1042,Z4516,Z1042,Z1042⟩,⟨Z1924,Z6602,Z1924,Z1924⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7525 u82 82) u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1357 u82 82) u89 89),Z4726,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2145,(R Z6857 u116 116),Z2145,Z2145⟩,⟨(R (R Z3103 u108 108) u116 116),Z7652,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4226,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1530 32),(R Z5902 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u77 Z2328 77),(R Z7219 u83 83),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3326,Z7795,Z3326,Z3326⟩⟩,⟨⟨(R u77 Z764 77),Z4402,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6410 u83 83),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7345 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3566⟩,⟨⟨(R u70 Z1129 70),Z4564,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1962,(R Z6734 u82 82),Z1962,Z1962⟩,⟨(R u119 Z2822 119),(R Z7564 u82 82),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3829⟩⟩,⟨⟨⟨Z310,Z4094,Z310,Z310⟩,⟨(R (R Z1407 u83 83) u89 89),Z4985,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R Z2184 u108 108),(R (R Z7084 u82 82) u89 89),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3153 u121 121),Z7686,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4274,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1572,(R Z6115 u82 82),Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R Z7239 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3399⟩,⟨⟨Z894,Z4436,Z894,Z894⟩,⟨Z1796,(R Z6441 u83 83),Z1796,Z1796⟩,⟨(R u113 Z2554 113),(R Z7386 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩,⟨⟨(R u119 Z1190 119),Z4604,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2010,Z6761,Z2010,Z2010⟩,⟨(R u119 Z2876 119),(R (R Z7581 u83 83) u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1242 96),Z4658,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R Z6803 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2997 u121 121),(R Z7604 u83 83),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z379 u6 6),Z4152,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1450 96),Z5432,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2232,Z7144,Z2232,Z2232⟩,⟨Z3210,(R Z7716 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4328,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1608 96),Z6254,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),Z7275,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3463⟩,⟨⟨Z999,Z4478,Z999,Z999⟩,⟨Z1873,Z6535,Z1873,Z1873⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7509 u82 82),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3706⟩⟩,⟨⟨⟨Z160,Z4022,Z160,Z160⟩,⟨Z1322,Z4694,Z1322,Z1322⟩,⟨(R (R Z2105 u9 9) u33 33),Z6821,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7634 u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z478,Z4196,Z478,Z478⟩,⟨Z1501,Z5786,Z1501,Z1501⟩,⟨(R u48 Z2259 48),(R Z7205 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7757 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u70 Z714 70),Z4370,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u96 Z1652 96),(R Z6370 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R (R Z7321 u83 83) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3521⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z4530,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1930,(R Z6630 u116 116),Z1930,Z1930⟩,⟨Z2770,(R (R Z7533 u82 82) u116 116),Z2770,Z2770⟩,Z3762⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4066,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1364,Z4737,Z1364,Z1364⟩,⟨Z2162,(R Z6869 u116 116),Z2162,Z2162⟩,⟨Z3109,Z7658,Z3109,Z3109⟩⟩,⟨⟨Z520,Z4238,Z520,Z520⟩,⟨(R u32 Z1534 32),(R Z5974 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,(R Z7224 u83 83),Z2333,Z2333⟩,⟨Z3333,Z7815,Z3333,Z3333⟩⟩,⟨⟨Z769,Z4410,Z769,Z769⟩,⟨(R Z1760 u66 66),(R Z6415 u83 83),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2479 112),(R Z7351 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3613⟩,⟨⟨(R Z1143 u82 82),Z4574,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u70 Z1968 70),Z6738,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7568 u83 83),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3842⟩⟩,⟨⟨⟨Z322,Z4102,Z322,Z322⟩,⟨(R (R Z1412 u83 83) u89 89),Z5230,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2189,(R Z7095 u83 83),Z2189,Z2189⟩,⟨Z3158,(R (R Z7691 u89 89) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z588,Z4282,Z588,Z588⟩,⟨(R u32 Z1576 32),Z6138,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R Z7243 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3420⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4444,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1818,(R Z6450 u89 89),Z1818,Z1818⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3661⟩,⟨⟨(R u32 Z1203 32),Z4618,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2017 119),Z6767,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2958,(R (R Z7586 u83 83) u89 89),Z2958,Z2958⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3986,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1250,Z4666,Z1250,Z1250⟩,⟨(R u112 Z2061 112),(R (R Z6807 u83 83) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,(R Z7610 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z386,Z4162,Z386,Z386⟩,⟨(R u96 Z1457 96),Z5561,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2236 u108 108),(R Z7174 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3234,(R (R Z7721 u89 89) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨(R u32 Z1634 32),(R Z6270 u116 116),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2407 48),Z7285,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3488⟩,⟨⟨Z1005,Z4492,Z1005,Z1005⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6548 u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2725 113),(R (R Z7514 u82 82) u89 89),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3719⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,⟨Z1328,Z4704,Z1328,Z1328⟩,⟨Z2110,(R Z6830 u89 89),Z2110,Z2110⟩,⟨Z3052,(R Z7638 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z497,Z4204,Z497,Z497⟩,⟨(R u77 Z1508 77),Z5814,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2300,(R Z7210 u82 82),Z2300,Z2300⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7774,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z745 u13 13),Z4384,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1656 96),(R Z6393 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),(R (R Z7326 u83 83) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3536⟩,⟨⟨(R Z1091 u69 69),Z4538,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z1953,(R Z6656 u116 116),Z1953,Z1953⟩,⟨Z2776,(R Z7543 u82 82),Z2776,Z2776⟩,Z3813⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z4074,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1374,Z4779,Z1374,Z1374⟩,⟨Z2170,Z6881,Z2170,Z2170⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7667 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z533 u9 9),Z4254,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1548 96),Z5982,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u77 Z2339 77),Z7228,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3352,(R Z7821 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4420,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,(R Z6421 u83 83),Z1765,Z1765⟩,⟨(R u112 (R Z2487 u108 108) 112),Z7360,(R u112 (R Z2487 u108 108) 112),(R u112 (R Z2487 u108 108) 112)⟩,Z3617⟩,⟨⟨Z1159,Z4586,Z1159,Z1159⟩,⟨Z1977,(R Z6742 u116 116),Z1977,Z1977⟩,⟨Z2840,(R (R Z7572 u83 83) u116 116),Z2840,Z2840⟩,Z3852⟩⟩,⟨⟨⟨Z336,Z4114,Z336,Z336⟩,⟨(R u32 Z1419 32),Z5250,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,(R Z7102 u83 83),Z2204,Z2204⟩,⟨Z3181,(R Z7698 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z594,Z4292,Z594,Z594⟩,⟨(R u32 Z1580 32),(R Z6180 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z7250,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433⟩,⟨⟨(R u51 Z943 51),Z4452,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1831,Z6462,Z1831,Z1831⟩,⟨(R u51 Z2633 51),(R (R Z7494 u82 82) u83 83),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3668⟩,⟨⟨(R u32 Z1212 32),Z4626,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,(R Z6773 u116 116),Z2021,Z2021⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7590 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3881,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1221 32),Z4642,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2985,(R Z7596 u83 83),Z2985,Z2985⟩⟩,⟨⟨(R Z351 u67 67),Z4130,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1430 32),Z5372,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2214,(R (R Z7122 u89 89) u116 116),Z2214,Z2214⟩,⟨Z3192,(R (R Z7706 u89 89) u116 116),Z3192,Z3192⟩⟩,⟨⟨(R Z616 u108 108),Z4306,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u96 Z1601 96),Z6205,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z7258,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3451⟩,⟨⟨(R u51 Z956 51),Z4462,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1851,(R Z6498 u89 89),Z1851,Z1851⟩,⟨Z2646,(R (R Z7500 u82 82) u83 83),Z2646,Z2646⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,Z4678,Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R (R Z6812 u83 83) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,(R (R Z7620 u83 83) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z398,Z4172,Z398,Z398⟩,⟨Z1473,Z5744,Z1473,Z1473⟩,⟨(R u48 Z2243 48),(R Z7182 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u119 Z3251 119),(R Z7732 u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z697 u6 6),Z4350,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1645 96),(R (R Z6349 u82 82) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R (R Z7309 u82 82) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3500⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4506,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R Z1920 u69 69),(R Z6578 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2750,(R (R Z7520 u82 82) u89 89),Z2750,Z2750⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4052,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1352,Z4718,Z1352,Z1352⟩,⟨Z2136,(R Z6842 u116 116),Z2136,Z2136⟩,⟨Z3082,(R Z7646 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4216,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1521 32),Z5866,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2319 u13 13),(R (R Z7216 u83 83) u89 89),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3321,(R Z7784 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u77 Z761 77),Z4396,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6405 u83 83) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2469 48),Z7341,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3560⟩,⟨⟨Z1099,Z4556,Z1099,Z1099⟩,⟨Z1958,(R Z6672 u116 116),Z1958,Z1958⟩,⟨Z2783,(R (R Z7555 u82 82) u116 116),Z2783,Z2783⟩,Z3826⟩⟩,⟨⟨⟨Z304,Z4084,Z304,Z304⟩,⟨Z1385,Z4945,Z1385,Z1385⟩,⟨Z2181,Z7066,Z2181,Z2181⟩,⟨Z3147,(R Z7676 u116 116),Z3147,Z3147⟩⟩,⟨⟨Z557,Z4268,Z557,Z557⟩,⟨(R u96 Z1559 96),(R Z6008 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z7235,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4430,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1782 51),(R (R Z6428 u83 83) u116 116),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2517 113),Z7375,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3635⟩,⟨⟨(R u119 Z1184 119),Z4598,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2006 119),(R Z6751 u83 83),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2866,(R (R Z7578 u83 83) u89 89),Z2866,Z2866⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1236 96),Z4652,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),(R Z6799 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2993 u121 121),(R Z7600 u83 83),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z375 u6 6),Z4142,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u96 Z1444 96),Z5398,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,Z7138,Z2229,Z2229⟩,⟨Z3206,(R Z7711 u89 89),Z3206,Z3206⟩⟩,⟨⟨(R u77 Z654 77),Z4318,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1605 96),Z6227,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2399,Z7264,Z2399,Z2399⟩,Z3456⟩,⟨⟨Z991,Z4470,Z991,Z991⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6525 u89 89),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u113 Z2712 113),(R Z7504 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3701⟩⟩,⟨⟨⟨Z151,Z4014,Z151,Z151⟩,⟨Z1315,Z4688,Z1315,Z1315⟩,⟨Z2079,(R Z6817 u83 83),Z2079,Z2079⟩,⟨Z3032,(R Z7630 u83 83),Z3032,Z3032⟩⟩,⟨⟨Z472,Z4186,Z472,Z472⟩,⟨(R Z1489 u13 13),Z5751,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2253 48),(R (R Z7202 u82 82) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3256,Z7738,Z3256,Z3256⟩⟩,⟨⟨(R u77 (R u70 Z705 70) 77),Z4362,(R u77 (R u70 Z705 70) 77),(R u77 (R u70 Z705 70) 77)⟩,⟨(R u96 Z1649 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R Z7317 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3515⟩,⟨⟨Z1044,Z4518,Z1044,Z1044⟩,⟨Z1925,(R Z6606 u116 116),Z1925,Z1925⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7528 u82 82),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1358 u82 82) u89 89),Z4730,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2146,Z6858,Z2146,Z2146⟩,⟨(R (R Z3104 u108 108) u116 116),Z7653,(R (R Z3104 u108 108) u116 116),(R (R Z3104 u108 108) u116 116)⟩⟩,⟨⟨Z512,Z4230,Z512,Z512⟩,⟨(R u32 Z1531 32),Z5962,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,(R Z7220 u83 83),Z2329,Z2329⟩,⟨Z3327,Z7796,Z3327,Z3327⟩⟩,⟨⟨(R u77 Z765 77),Z4404,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6412 u83 83),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z7346 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3572⟩,⟨⟨(R u70 Z1131 70),Z4566,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1963 70),(R Z6735 u83 83),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u119 Z2823 119),(R Z7565 u82 82),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3830⟩⟩,⟨⟨⟨Z315,Z4096,Z315,Z315⟩,⟨(R (R Z1408 u83 83) u89 89),Z5022,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R Z2185 u108 108),(R (R Z7089 u82 82) u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3155,(R Z7688 u89 89),Z3155,Z3155⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4276,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),(R Z6118 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R Z7240 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3412⟩,⟨⟨Z895,Z4438,Z895,Z895⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6444 u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2556 113),Z7395,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3651⟩,⟨⟨(R u119 Z1194 119),Z4606,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2013 119),Z6762,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2882,(R (R (R Z7582 u83 83) u89 89) u116 116),Z2882,Z2882⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3978,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1244 96),Z4660,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R Z6804 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2999,(R (R Z7606 u83 83) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u70 Z380 70),Z4154,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u96 Z1451 96),Z5450,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2233,Z7150,Z2233,Z2233⟩,⟨Z3211,(R Z7717 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4330,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1624,Z6258,Z1624,Z1624⟩,⟨(R u48 Z2404 48),(R Z7278 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3464⟩,⟨⟨Z1001,Z4482,Z1001,Z1001⟩,⟨Z1880,Z6538,Z1880,Z1880⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7510 u82 82),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3708⟩⟩,⟨⟨⟨Z161,Z4026,Z161,Z161⟩,⟨Z1324,Z4698,Z1324,Z1324⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6823 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7635 u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z480 u9 9),Z4198,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u77 Z1502 77),Z5807,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2260 48),(R Z7206 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7758 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u70 Z715 70),Z4374,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u96 Z1653 96),(R Z6374 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R Z7322 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3522⟩,⟨⟨Z1070,Z4532,Z1070,Z1070⟩,⟨Z1932,(R Z6632 u116 116),Z1932,Z1932⟩,⟨Z2771,(R Z7536 u82 82),Z2771,Z2771⟩,Z3763⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4068,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1371,Z4740,Z1371,Z1371⟩,⟨Z2167,(R Z6871 u116 116),Z2167,Z2167⟩,⟨Z3115,Z7659,Z3115,Z3115⟩⟩,⟨⟨Z522,Z4242,Z522,Z522⟩,⟨(R u32 Z1535 32),(R Z5977 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2334 77),(R Z7225 u83 83),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3335,Z7817,Z3335,Z3335⟩⟩,⟨⟨Z775,Z4414,Z775,Z775⟩,⟨(R Z1761 u66 66),(R Z6416 u83 83),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2480 112),Z7353,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3614⟩,⟨⟨Z1148,Z4578,Z1148,Z1148⟩,⟨(R u70 Z1969 70),Z6739,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7569 u83 83),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3847⟩⟩,⟨⟨⟨Z326,Z4104,Z326,Z326⟩,⟨Z1413,Z5235,Z1413,Z1413⟩,⟨Z2192,(R Z7097 u83 83),Z2192,Z2192⟩,⟨Z3163,(R Z7694 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z590,Z4286,Z590,Z590⟩,⟨(R u32 Z1577 32),(R Z6146 u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z7245 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3424⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4446,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1821,(R Z6452 u89 89),Z1821,Z1821⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7491 u82 82) u83 83),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3663⟩,⟨⟨(R u32 Z1206 32),Z4620,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2018,(R Z6768 u89 89),Z2018,Z2018⟩,⟨Z2959,(R (R Z7587 u83 83) u89 89),Z2959,Z2959⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3990,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1255,Z4668,Z1255,Z1255⟩,⟨(R u112 Z2064 112),(R Z6808 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u51 Z3007 51),(R (R Z7612 u83 83) u116 116),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z389,Z4164,Z389,Z389⟩,⟨(R u96 Z1458 96),Z5592,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2237 u108 108),(R Z7175 u83 83),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3235 u55 55),(R Z7724 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z4338,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨(R u32 Z1639 32),(R Z6272 u116 116),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2408 48),Z7290,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3491⟩,⟨⟨Z1010,Z4494,Z1010,Z1010⟩,⟨(R (R Z1897 u33 33) u53 53),Z6557,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2726 113),(R (R Z7515 u82 82) u89 89),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3721⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,⟨Z1329,Z4706,Z1329,Z1329⟩,⟨(R Z2130 u121 121),(R (R Z6833 u89 89) u116 116),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3054,(R Z7640 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z498,Z4206,Z498,Z498⟩,⟨(R u77 Z1512 77),Z5835,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2301,(R Z7212 u82 82),Z2301,Z2301⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7776 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z746 u13 13),Z4386,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1658 96),(R Z6401 u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R Z7330 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3553⟩,⟨⟨(R Z1093 u69 69),Z4542,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u70 Z1954 70),(R Z6664 u116 116),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2777,(R (R Z7546 u82 82) u116 116),Z2777,Z2777⟩,Z3814⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z4076,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨Z1375,Z4821,Z1375,Z1375⟩,⟨Z2171,(R Z7042 u89 89),Z2171,Z2171⟩,⟨(R (R Z3131 u53 53) u57 57),Z7668,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),Z4258,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1549 96),Z5990,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2340 77),Z7230,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3384,Z7825,Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4422,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,(R Z6422 u83 83),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R Z7364 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3618⟩,⟨⟨Z1160,Z4588,Z1160,Z1160⟩,⟨Z1990,Z6743,Z1990,Z1990⟩,⟨(R Z2861 u55 55),(R Z7573 u83 83),(R Z2861 u55 55),(R Z2861 u55 55)⟩,Z3854⟩⟩,⟨⟨⟨Z346,Z4118,Z346,Z346⟩,⟨(R u32 Z1420 32),Z5271,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,(R Z7105 u83 83),Z2205,Z2205⟩,⟨Z3182,(R (R Z7699 u89 89) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z599,Z4294,Z599,Z599⟩,⟨(R u32 Z1581 32),(R Z6181 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R Z7251 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434⟩,⟨⟨(R u51 Z945 51),Z4454,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1834,Z6466,Z1834,Z1834⟩,⟨(R u51 Z2634 51),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3670⟩,⟨⟨(R u32 Z1215 32),Z4628,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2022 119),Z6776,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7591 u83 83) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z3882,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u96 Z1229 96),Z4644,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),(R Z6796 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2988,(R Z7597 u83 83),Z2988,Z2988⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4134,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z5376,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R Z7125 u89 89),Z2226,Z2226⟩,⟨Z3201,(R Z7707 u89 89),Z3201,Z3201⟩⟩,⟨⟨(R Z617 u108 108),Z4310,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u96 Z1602 96),Z6206,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R Z7259 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3452⟩,⟨⟨(R Z957 u17 17),Z4464,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1857,(R Z6502 u89 89),Z1857,Z1857⟩,⟨Z2647,(R (R Z7501 u82 82) u89 89),Z2647,Z2647⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1309,Z4680,Z1309,Z1309⟩,⟨(R u112 Z2073 112),(R Z6813 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u51 Z3019 51),(R (R Z7621 u83 83) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z404,Z4174,Z404,Z404⟩,⟨Z1477,Z5747,Z1477,Z1477⟩,⟨(R u48 Z2247 48),Z7185,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3252 119),Z7733,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u77 (R u70 Z702 70) 77),Z4352,(R u77 (R u70 Z702 70) 77),(R u77 (R u70 Z702 70) 77)⟩,⟨(R u96 Z1646 96),(R (R Z6350 u82 82) u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),(R Z7311 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3505⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4510,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R Z1922 u69 69),(R Z6580 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2754,(R Z7522 u82 82),Z2754,Z2754⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4054,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1354 u82 82) u89 89),Z4720,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2138,Z6848,Z2138,Z2138⟩,⟨(R (R Z3099 u108 108) u116 116),Z7647,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z508 u73 73),Z4218,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1522 32),Z5867,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z7217 u83 83),Z2326,Z2326⟩,⟨Z3323,(R Z7785 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u77 Z762 77),Z4398,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1712,(R (R Z6406 u83 83) u89 89),Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z7342,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3561⟩,⟨⟨Z1102,Z4558,Z1102,Z1102⟩,⟨(R u70 Z1959 70),Z6684,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2785,(R (R Z7556 u82 82) u116 116),Z2785,Z2785⟩,Z3827⟩⟩,⟨⟨⟨Z308,Z4086,Z308,Z308⟩,⟨Z1396,Z4962,Z1396,Z1396⟩,⟨Z2182,(R (R Z7082 u82 82) u83 83),Z2182,Z2182⟩,⟨Z3151,Z7679,Z3151,Z3151⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4270,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1560 96),Z6106,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z7237,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4432,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1785 51),(R Z6432 u83 83),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z7380,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,Z3637⟩,⟨⟨Z1188,Z4600,Z1188,Z1188⟩,⟨Z2007,(R Z6753 u89 89),Z2007,Z2007⟩,⟨(R u119 Z2869 119),(R (R Z7579 u83 83) u89 89),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1238 96),Z4654,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),(R (R Z6800 u82 82) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2994 u121 121),(R Z7602 u83 83),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z377 u6 6),Z4146,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1445 96),Z5410,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2230,(R Z7139 u116 116),Z2230,Z2230⟩,⟨Z3207,(R (R Z7712 u89 89) u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u77 Z660 77),Z4322,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1606 96),(R Z6238 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,Z7269,Z2401,Z2401⟩,Z3460⟩,⟨⟨Z992,Z4474,Z992,Z992⟩,⟨(R (R Z1870 u108 108) u116 116),Z6533,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2713 113),(R (R Z7506 u82 82) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3703⟩⟩,⟨⟨⟨Z158,Z4016,Z158,Z158⟩,⟨Z1316,Z4690,Z1316,Z1316⟩,⟨Z2083,(R Z6818 u89 89),Z2083,Z2083⟩,⟨Z3035,(R Z7632 u83 83),Z3035,Z3035⟩⟩,⟨⟨Z475,Z4190,Z475,Z475⟩,⟨(R Z1490 u13 13),Z5779,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2254 48),(R Z7203 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3260,Z7739,Z3260,Z3260⟩⟩,⟨⟨(R u77 (R u70 Z706 70) 77),Z4366,(R u77 (R u70 Z706 70) 77),(R u77 (R u70 Z706 70) 77)⟩,⟨(R u96 Z1650 96),(R (R Z6359 u82 82) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R Z7318 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3517⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4522,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1927,(R Z6608 u116 116),Z1927,Z1927⟩,⟨Z2762,(R Z7529 u82 82),Z2762,Z2762⟩,Z3760⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4062,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1360,Z4732,Z1360,Z1360⟩,⟨Z2156,Z6860,Z2156,Z2156⟩,⟨Z3105,(R Z7654 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z518,Z4232,Z518,Z518⟩,⟨(R u32 Z1532 32),Z5966,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2330 77),(R (R Z7221 u83 83) u116 116),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3328,(R Z7803 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u77 Z766 77),Z4406,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6413 u83 83),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z7348 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3579⟩,⟨⟨(R u70 Z1137 70),Z4568,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1966 70),Z6736,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u119 Z2833 119),(R Z7566 u82 82),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3831⟩⟩,⟨⟨⟨Z319,Z4098,Z319,Z319⟩,⟨(R Z1409 u89 89),Z5048,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2186 u108 108),(R Z7092 u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3156 u121 121),(R Z7689 u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z565,Z4278,Z565,Z565⟩,⟨(R u32 Z1574 32),Z6122,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R Z7241 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3417⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4440,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6446 u83 83),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7397,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3656⟩,⟨⟨(R Z1195 u83 83),Z4610,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2014,(R Z6765 u82 82),Z2014,Z2014⟩,⟨(R Z2892 u116 116),(R (R Z7583 u83 83) u89 89),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3982,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1245 96),Z4662,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z6805 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z3004 51),(R Z7607 u83 83),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u70 Z382 70),Z4158,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u96 Z1452 96),Z5495,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2234,Z7156,Z2234,Z2234⟩,⟨(R Z3232 u55 55),(R (R Z7718 u89 89) u116 116),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4332,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u32 Z1630 32),Z6262,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2405 48),(R Z7280 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3465⟩,⟨⟨Z1002,Z4486,Z1002,Z1002⟩,⟨(R (R Z1892 u33 33) u53 53),Z6541,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z7512 u82 82) u89 89),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3710⟩⟩,⟨⟨⟨Z162,Z4028,Z162,Z162⟩,⟨Z1325,Z4700,Z1325,Z1325⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6826,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7636 u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z483 u9 9),Z4200,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u77 Z1506 77),Z5808,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u48 Z2261 48),(R Z7208 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7770 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u70 Z717 70),Z4378,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u96 Z1654 96),(R (R Z6377 u82 82) u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2453,(R Z7323 u83 83),Z2453,Z2453⟩,Z3524⟩,⟨⟨Z1077,Z4534,Z1077,Z1077⟩,⟨(R Z1948 u6 6),Z6641,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2774,(R Z7537 u82 82),Z2774,Z2774⟩,Z3764⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z4070,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨Z1372,Z4768,Z1372,Z1372⟩,⟨Z2168,(R Z6872 u116 116),Z2168,Z2168⟩,⟨Z3121,Z7664,Z3121,Z3121⟩⟩,⟨⟨Z529,Z4246,Z529,Z529⟩,⟨(R u96 Z1546 96),(R Z5978 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2336 77),(R Z7226 u83 83),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3337,(R Z7818 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z777,Z4416,Z777,Z777⟩,⟨(R Z1762 u66 66),(R Z6418 u83 83),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2484 112),Z7355,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3615⟩,⟨⟨Z1149,Z4582,Z1149,Z1149⟩,⟨(R u70 Z1970 70),Z6740,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7570 u83 83),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3848⟩⟩,⟨⟨⟨Z334,Z4106,Z334,Z334⟩,⟨(R u32 Z1414 32),Z5241,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2201,(R Z7098 u83 83),Z2201,Z2201⟩,⟨Z3179,(R Z7695 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z591,Z4288,Z591,Z591⟩,⟨(R u32 Z1578 32),Z6170,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z7247 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3427⟩,⟨⟨Z941,Z4448,Z941,Z941⟩,⟨Z1822,Z6454,Z1822,Z1822⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7492 u82 82) u83 83),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3665⟩,⟨⟨(R u32 Z1209 32),Z4622,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2019 119),Z6769,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2962,(R Z7588 u83 83),Z2962,Z2962⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3994,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4670,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),(R Z6809 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,(R Z7615 u83 83),Z3009,Z3009⟩⟩,⟨⟨(R u70 Z391 70),Z4166,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1463,Z5618,Z1463,Z1463⟩,⟨(R Z2238 u108 108),(R Z7177 u89 89),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3236 u55 55),(R Z7726 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z4342,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,⟨(R u32 Z1642 32),Z6274,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),Z7291,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3493⟩,⟨⟨Z1014,Z4496,Z1014,Z1014⟩,⟨Z1899,Z6570,Z1899,Z1899⟩,⟨Z2734,(R (R (R Z7516 u82 82) u89 89) u116 116),Z2734,Z2734⟩,Z3722⟩⟩,⟨⟨⟨Z187,Z4042,Z187,Z187⟩,⟨Z1330,Z4710,Z1330,Z1330⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6836 u89 89),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3075,(R Z7641 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z501,Z4210,Z501,Z501⟩,⟨(R Z1514 u89 89),Z5860,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2306,(R Z7213 u82 82),Z2306,Z2306⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7780,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z747 u13 13),Z4388,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6402 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2459 48),(R Z7332 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3555⟩,⟨⟨(R Z1094 u69 69),Z4546,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1955,(R Z6665 u116 116),Z1955,Z1955⟩,⟨Z2780,(R Z7549 u82 82),Z2780,Z2780⟩,Z3816⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z4078,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z1376,Z4841,Z1376,Z1376⟩,⟨Z2172,Z7050,Z2172,Z2172⟩,⟨Z3134,Z7670,Z3134,Z3134⟩⟩,⟨⟨Z544,Z4262,Z544,Z544⟩,⟨(R u96 Z1556 96),Z5998,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2341 77),Z7231,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3388,(R Z7835 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4424,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1771 51),(R (R Z6425 u83 83) u116 116),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2509 113),Z7368,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩,⟨⟨(R Z1173 u55 55),Z4590,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2001 u55 55),Z6747,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2862 u55 55),(R Z7575 u83 83),(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4122,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1424 32),Z5287,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2206,(R Z7106 u83 83),Z2206,Z2206⟩,⟨Z3184,(R Z7700 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z605,Z4296,Z605,Z605⟩,⟨(R u32 Z1582 32),(R Z6183 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z7252,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3436⟩,⟨⟨(R u51 Z946 51),Z4456,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1843,(R Z6469 u116 116),Z1843,Z1843⟩,⟨(R u51 Z2636 51),(R (R Z7496 u82 82) u83 83),(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3674⟩,⟨⟨(R u32 Z1216 32),Z4630,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2023 119),Z6777,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7592 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33853 ok33853)
