import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35896 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3342661) (lf 108856349179924) (lf 2113540)) (node (lf 1433647) (lf 9150422815860589019164) (lf 134148203774002) (lf 1433647)) (node (lf 61028197556239) (lf 1157507577135939598) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722466349) (lf 693629113969360904) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1216014782356914191) (lf 3449251) (lf 1071939182068645910) (lf 1216014782356914191)) (node (lf 65424633258007) (lf 9371765736944066543656) (lf 1098987168515063878) (lf 65424633258007)) (node (lf 48933972254741) (lf 909815645750247450) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827109511223) (lf 7748272099076415275020) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419859607) (lf 954876383787122766) (lf 945840589646626842) (lf 963870386419859607)) (node (lf 12685107357) (lf 8855274924974350483510) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 134151224066098) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609204125884) (lf 1125976880844406796) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 105014032031895) (lf 7527109335172172431384) (lf 1107996566926999590) (lf 105014032031895)) (node (lf 11953868503918762827780) (lf 9298140914424935563348) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376054863) (lf 141303753916524) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 1071934784022282254) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271621) (lf 3227987) (lf 909835981346619412) (lf 13745036271621)) (node (lf 130854635831471) (lf 9298140883638609985564) (lf 1108000964973576242) (lf 130854635831471)) (node (lf 122609439662223) (lf 10804838420) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735759) (lf 74771354435592) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82209907429036952849072140) (lf 3539325) (lf 9076689879462610255894) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 7896125292435443646508) (lf 1071972167417954386) (lf 8120639543)) (node (lf 65426915254355) (lf 141301337702438) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050661371592886) (lf 1071933684510261260) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1269787) (lf 7379400270195359711248) (lf 1071941381092376602) (lf 1269787)) (node (lf 4228243487) (lf 9371909859828724056118) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 8657928260) (lf 67626072694811) (lf 67626072694811)) (node (lf 140203773386943) (lf 1125976880844734476) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 270353) (lf 9372080980121890029592) (lf 1126035154961088550) (lf 270353)) (node (lf 12101460473106039078920) (lf 141303753916449) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 778333) (lf 630578717172793352) (lf 778333) (lf 778333)) (node (lf 3326235) (lf 1107963581578444814) (lf 3326235) (lf 3326235)))) (node (node (node (lf 756688309946753156) (lf 3318163) (lf 1108019656671526932) (lf 756688309946753156)) (node (lf 16174686383) (lf 6863008537417445982238) (lf 1107994367903711300) (lf 16174686383)) (node (lf 7583965201) (lf 134151224066068) (lf 7583965201) (lf 7583965201)) (node (lf 16175194321) (lf 909801896486141960) (lf 16175194321) (lf 16175194321))) (node (node (lf 115459056910483) (lf 878288799225069596) (lf 9224443976037650251798) (lf 115459056910483)) (node (lf 1531963) (lf 9150404811357684154414) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 108862456250410) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827377979483) (lf 7305604284502109274124) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 837756402579759250) (lf 7822257235954015617040) (lf 130849266024486) (lf 837756402579759250)) (node (lf 499761) (lf 9298086856935755857978) (lf 499761) (lf 499761)) (node (lf 120410684874907) (lf 945864784204152902) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 693632412504244238) (lf 3219847) (lf 3219847))) (node (node (lf 1324087980348211239) (lf 9371657643955939688476) (lf 137447141310506) (lf 1324087980348211239)) (node (lf 129207314800843) (lf 1157562552315494408) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777873) (lf 7453124191697502322696) (lf 1777873) (lf 1777873)) (node (lf 3457321) (lf 1125982378402168852) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112711552868493) (lf 3309935) (lf 945838390623125526) (lf 112711552868493)) (node (lf 64324987412501) (lf 7600977379558972555294) (lf 137447141638212) (lf 64324987412501)) (node (lf 185823505596499) (lf 88520753250326) (lf 185823505596499) (lf 185823505596499)) (node (lf 8389566517) (lf 8781596009781667708936) (lf 8389566517) (lf 8389566517))) (node (node (lf 47830836387863) (lf 981891932828155950) (lf 891797393312661530) (lf 47830836387863)) (node (lf 137451705696443) (lf 9372080992216517935150) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 4563812385) (lf 5973401685) (lf 5973401685)) (node (lf 9298289549712696230074) (lf 1125976880844193804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990895282853224602) (lf 9297861658262689251352) (lf 7248314406) (lf 990895282853224602)) (node (lf 2105521) (lf 7896161338824648720460) (lf 2105521) (lf 2105521)) (node (lf 6241755165) (lf 115459526328402) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 78072573673486) (lf 3211529) (lf 3211529))) (node (node (lf 11879653513) (lf 7822230220953321111580) (lf 1126015363751493674) (lf 11879653513)) (node (lf 59928551661581) (lf 909815644810723340) (lf 59928551661581) (lf 59928551661581)) (node (lf 16174882985) (lf 1098953083653881864) (lf 16174882985) (lf 16174882985)) (node (lf 3277107) (lf 7248068628) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 13020315780) (lf 3293511) (lf 130849266090004) (lf 13020315780)) (node (lf 34637770743847) (lf 8043681221830785957916) (lf 945864778902454322) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 88520215904270) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 9224065665972369047560) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198828687) (lf 3187075) (lf 891795194289618966) (lf 113811198828687)) (node (lf 93696104730989123407757334) (lf 9372080988917983051816) (lf 9076897071433748742214) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 88521021685786) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684415537923153974) (lf 9076437672385918910476) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 31337759301653) (lf 1144027568137027662) (lf 1107970178647883802) (lf 31337759301653)) (node (lf 16980091061) (lf 7896125297933001785398) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 137449758998578) (lf 1794139) (lf 1794139)) (node (lf 69826975227999) (lf 9224263826554996965388) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 105014031999119) (lf 9150422813661565763608) (lf 1098993765584617510) (lf 105014031999119)) (node (lf 179226167279687) (lf 9150666042126304673878) (lf 179226167279687) (lf 179226167279687)) (node (lf 6375989279) (lf 1157560360137310318) (lf 6375989279) (lf 6375989279)) (node (lf 3277079) (lf 7453376396575170412558) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 111057922768916) (lf 40133852274697)) (node (lf 3288719405) (lf 6862945487022662680606) (lf 135247849947186) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 3355713556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773255855) (lf 1071931485487185928) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 97316511015053) (lf 3441023) (lf 9002920917566147346454) (lf 97316511015053)) (node (lf 3825541145) (lf 9371864818334892130348) (lf 9076870056433054236754) (lf 3825541145)) (node (lf 65426781003847) (lf 17247862822) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393785) (lf 675616912738271244) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50031738740763) (lf 6346391609265000529936) (lf 9003083049351756234778) (lf 50031738740763)) (node (lf 12819325103) (lf 9298276005921082507318) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 130850541649988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881518900173848766) (lf 9224470992137856385036) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1319057) (lf 6641539521041959993372) (lf 115454224252970) (lf 1319057)) (node (lf 119310502125705) (lf 141296371138568) (lf 119310502125705) (lf 119310502125705)) (node (lf 1056857) (lf 7453115184498247565320) (lf 1056857) (lf 1056857)) (node (lf 3490077) (lf 9224443971639603740686) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900812294652559497) (lf 3473761) (lf 693636808805924886) (lf 900812294652559497)) (node (lf 11879653521) (lf 9371765731446508404766) (lf 1071967769371164740) (lf 11879653521)) (node (lf 14027448465) (lf 137449758998548) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 1098953083654275080) (lf 16846332147) (lf 16846332147))) (node (node (lf 29138736029701) (lf 878297595452440606) (lf 84665751093274) (lf 29138736029701)) (node (lf 34638576115755) (lf 8043618181331607306286) (lf 34638576115755) (lf 34638576115755)) (node (lf 118211661586583) (lf 115457378631722) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936701104218) (lf 9224065668171392303116) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 981886983952621714) (lf 7600977371862391160848) (lf 4563812390) (lf 981886983952621714)) (node (lf 1564857) (lf 9371909862027747311674) (lf 1564857) (lf 1564857)) (node (lf 8191345281055680184474) (lf 1098987171535028294) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3285391) (lf 78068681326606) (lf 3285391) (lf 3285391))) (node (node (lf 1384489) (lf 6862963500321660567580) (lf 1098987168514752554) (lf 1384489)) (node (lf 1053962173263995074) (lf 141296639574028) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1712289) (lf 9002650693891923230728) (lf 1712289) (lf 1712289)) (node (lf 3244331) (lf 84666958954516) (lf 3244331) (lf 3244331)))) (node (node (node (lf 774704907479523460) (lf 3457393) (lf 1107967979624382486) (lf 774704907479523460)) (node (lf 16443220149) (lf 8043708244528061857822) (lf 1108019656671526980) (lf 16443220149)) (node (lf 120410953375891) (lf 1157559254720086038) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576181) (lf 1107960283043561480) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1252047977422454807) (lf 1144021519950659638) (lf 1098962979258712090) (lf 1252047977422454807)) (node (lf 137451705688218) (lf 9297978767246163886132) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973385289) (lf 108862456250418) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019293) (lf 76973062111244) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 17044242358287) (lf 8043492068447412797464) (lf 137447141310502) (lf 17044242358287)) (node (lf 1663171) (lf 8855419052257054507084) (lf 1663171) (lf 1663171)) (node (lf 16980353243) (lf 1098993768604794962) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 78069889384462) (lf 3293453) (lf 3293453))) (node (node (lf 163831125213227) (lf 7379517370382741323804) (lf 137447141638186) (lf 163831125213227)) (node (lf 120960239378634) (lf 1157540562351046668) (lf 120960239378634) (lf 120960239378634)) (node (lf 16107765928) (lf 675614713715015688) (lf 16107765928) (lf 16107765928)) (node (lf 3424565) (lf 137447141064724) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 4630585349) (lf 3244363) (lf 108856349327380) (lf 4630585349)) (node (lf 61026049810447) (lf 9298077833243826683932) (lf 111057922768946) (lf 61026049810447)) (node (lf 114912858267791) (lf 909815644944941070) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574767) (lf 891787497707978760) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927837191354318991) (lf 3309947) (lf 1071939182068793366) (lf 927837191354318991)) (node (lf 1107989974287310998) (lf 9371729710346070769708) (lf 1098989367538319434) (lf 1107989974287310998)) (node (lf 1098999269854716114) (lf 1125988427864424474) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672215) (lf 76968364245004) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210760) (lf 981902379597906006) (lf 8781541976481743814682) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 9371864823832450269238) (lf 1564735) (lf 1564735)) (node (lf 67626206978075) (lf 108860308766788) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186097745982) (lf 945832894810177548) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8191075032088930599054) (lf 7822338305145354944536) (lf 134148204101670) (lf 8191075032088930599054)) (node (lf 113263121064130) (lf 9372026973210245202010) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587355) (lf 1157560360539963508) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 9224263827654508593166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205152083120300036) (lf 3359063) (lf 115455969345556) (lf 9740205152083120300036)) (node (lf 3288702993) (lf 8043555122140730982430) (lf 1126030756914511922) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 17247535124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788145326) (lf 74771354501128) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 97316510998665) (lf 927848735286345744) (lf 8781596017478249103382) (lf 97316510998665)) (node (lf 12416639145) (lf 8855419034664868462636) (lf 1108016358136594540) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 141303753916454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710125068344) (lf 675616917167456268) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1270064576834289691) (lf 6420241635954756255760) (lf 9224470999834437779482) (lf 1270064576834289691)) (node (lf 12819292319) (lf 8043681238323460374586) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139083) (lf 134149076582468) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056889) (lf 78069889138702) (lf 1056889) (lf 1056889))) (node (node (lf 12148121733) (lf 7526983236581629083676) (lf 137447141163050) (lf 12148121733)) (node (lf 972891882211819656) (lf 88519813398536) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1827033) (lf 9076428662987640897544) (lf 1827033) (lf 1827033)) (node (lf 3162407) (lf 82465922400276) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42334217707533) (lf 3391845) (lf 8781343815899115896854) (lf 42334217707533)) (node (lf 32439284441139) (lf 7822257243650597011486) (lf 115455969345604) (lf 32439284441139)) (node (lf 16174948553) (lf 141297310810134) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 891787500258377736) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801187861) (lf 981891931754414110) (lf 945840589646381082) (lf 46732801187861)) (node (lf 32439015923739) (lf 8855364992568851546158) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116066455) (lf 8657928234) (lf 135804116066455) (lf 135804116066455)) (node (lf 1702429936633724986) (lf 1071933684510408716) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 51129237069845) (lf 5829873772398985314328) (lf 7248166950) (lf 51129237069845)) (node (lf 1548473) (lf 9371927876426256826426) (lf 1548473) (lf 1548473)) (node (lf 9224371956382669815962) (lf 945866983227408458) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 78072573640718) (lf 3350935) (lf 3350935))) (node (node (lf 1333096279248805926) (lf 6715398554930970476572) (lf 111057922768938) (lf 1333096279248805926)) (node (lf 44535388921869) (lf 88520081588236) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990851) (lf 74769340989448) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 1107970178647539732) (lf 3375405) (lf 3375405)))) (node (node (node (lf 918828892453707908) (lf 3211639) (lf 945838390623158294) (lf 918828892453707908)) (node (lf 31339772796951) (lf 9298122870339612098590) (lf 909835983628353606) (lf 31339772796951)) (node (lf 8929206032956583854226) (lf 88521021112346) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664330421) (lf 9224443968341068857352) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615582834835) (lf 927851487487967304) (lf 891797393312727066) (lf 100615582834835)) (node (lf 8389107771) (lf 9150422829054728552500) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 115459526115378) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419804) (lf 1125976880844259340) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882915343) (lf 6862972505321892069400) (lf 1071965570347876390) (lf 52228882915343)) (node (lf 42336097181701) (lf 9372026965513663807564) (lf 42336097181701) (lf 42336097181701)) (node (lf 14832803997) (lf 1157562557281550418) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 1071934784022134798) (lf 3326223) (lf 3326223))) (node (node (lf 59926672416811) (lf 9371765730346996776988) (lf 1108019656671526954) (lf 59926672416811)) (node (lf 120960038027404) (lf 1157555955514064908) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943819) (lf 7748308125674411048968) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 111055640805396) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9463472261) (lf 3490125) (lf 130849266237460) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 9371900838335818137628) (lf 1126010965704917042) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 1098966829294845966) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648379043718479918) (lf 1098953083654029320) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 26939175837705) (lf 3416479) (lf 7453376400973216923670) (lf 26939175837705)) (node (lf 1515577) (lf 8043618180232095678508) (lf 9224444004624952574026) (lf 1515577)) (node (lf 134155184283858) (lf 10805084198) (lf 134155184283858) (lf 134155184283858)) (node (lf 140204310192311) (lf 891789696731086860) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972865490711134344) (lf 7526956208386795044880) (lf 909811794372542490) (lf 972865490711134344)) (node (lf 8523341883) (lf 9150539923744552026166) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 115459526115396) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578824415) (lf 9224317869750525509644) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1318945) (lf 9298122867041077215256) (lf 1108016358136594470) (lf 1318945)) (node (lf 40136939708425) (lf 9372081032898448162936) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038111) (lf 5239505895649074839560) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 9002956941965119864846) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001391241) (lf 3359067) (lf 135247849947156) (lf 92919001391241)) (node (lf 7583703057) (lf 8043564129339985739806) (lf 945864778902454340) (lf 7583703057)) (node (lf 5436465169) (lf 115457378631700) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946225) (lf 1071931485487251464) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7674638256168252833928) (lf 927848735823216664) (lf 1107967979624955926) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 9372080991117006307372) (lf 1126035154961088620) (lf 16711622837)) (node (lf 135804250415315) (lf 4563746849) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130745) (lf 693631310979350540) (lf 16712130745) (lf 16712130745))) (node (node (lf 102814874558611) (lf 9371720687753653223440) (lf 108856349114406) (lf 102814874558611)) (node (lf 17114325151) (lf 9298077849736501100602) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066907) (lf 135248588226628) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105593) (lf 675618013994729486) (lf 2105593) (lf 2105593))) (node (node (lf 12080971908) (lf 8043492070646436053020) (lf 7248314410) (lf 12080971908)) (node (lf 181425459003467) (lf 1157540562082611208) (lf 181425459003467) (lf 181425459003467)) (node (lf 1810649) (lf 639585916427550728) (lf 1810649) (lf 1810649)) (node (lf 3309863) (lf 945838390622994452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9887797121270329483268) (lf 3342701) (lf 82466727837718) (lf 9887797121270329483268)) (node (lf 168229171806259) (lf 9150422816960100646942) (lf 1126015363751493700) (lf 168229171806259)) (node (lf 50033618231379) (lf 88520752922646) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 9002920909869565952008) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645284720644) (lf 878301994572759086) (lf 1107970178647638042) (lf 10182981059645284720644)) (node (lf 94905178124558541550600218) (lf 9298140893534214635566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 141303619682346) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372081034555501134042) (lf 76973062045708) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 85837127663781805736280076) (lf 7526974227183351070744) (lf 137447141163046) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 9372080998813587701818) (lf 1515697) (lf 1515697)) (node (lf 6241869853) (lf 1157560357721391178) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 78068681359374) (lf 3514795) (lf 3514795))) (node (node (lf 1450153) (lf 7600842270470639566876) (lf 1126010965704917034) (lf 1450153)) (node (lf 51132458688525) (lf 76970377617420) (lf 51132458688525) (lf 51132458688525)) (node (lf 958533) (lf 909801896485748744) (lf 958533) (lf 958533)) (node (lf 3359023) (lf 4563714068) (lf 3359023) (lf 3359023)))) (node (node (node (lf 43432789811215) (lf 3342711) (lf 1125982378402332694) (lf 43432789811215)) (node (lf 34638307680279) (lf 9371927861033094037534) (lf 8781596043866528170054) (lf 34638307680279)) (node (lf 51132995624981) (lf 141297579343898) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513849524) (lf 639588114242846732) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532435) (lf 954875284275494988) (lf 1107970178647736346) (lf 118208171532435)) (node (lf 8389107757) (lf 9371864822732938641460) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 10805411890) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245789) (lf 76973062258700) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614550798358) (lf 7379517368183718068248) (lf 945866977925742630) (lf 86441664369572614550798358)) (node (lf 5704884293) (lf 9150548944137946316878) (lf 5704884293) (lf 5704884293)) (node (lf 6376087639) (lf 141303619682412) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 891790796243107854) (lf 3457297) (lf 3457297))) (node (node (lf 11068532865974057410572) (lf 7822257242551085383708) (lf 111055641018418) (lf 11068532865974057410572)) (node (lf 61028331806735) (lf 1125976881314611212) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194637) (lf 9224047651573859532808) (lf 7584194637) (lf 7584194637)) (node (lf 3473729) (lf 134148203560980) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 1204357) (lf 3211591) (lf 111055640870932) (lf 1204357)) (node (lf 26941189349415) (lf 9297996768450533867548) (lf 135247849619506) (lf 26941189349415)) (node (lf 61028197523471) (lf 725164211931660302) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389501005) (lf 693629116653715464) (lf 8389501005) (lf 8389501005))) (node (node (lf 1216014783430656015) (lf 3473785) (lf 1098960780235522070) (lf 1216014783430656015)) (node (lf 65425170161703) (lf 8043618178033072422952) (lf 1107994367904022598) (lf 65425170161703)) (node (lf 51132995510293) (lf 1157536165243994138) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440148023) (lf 639588120148426764) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419851410) (lf 963883583041880142) (lf 84669643653146) (lf 963870386419851410)) (node (lf 16980091067) (lf 9297996782744185028662) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 134149076582450) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 7453376395475658784780) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 7822257240352062128152) (lf 1126010965704917030) (lf 105014032031887)) (node (lf 1630279) (lf 9371927890719907987540) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 137449758998636) (lf 8523604055) (lf 8523604055)) (node (lf 3293461) (lf 1098956382189158414) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133852209157) (lf 3277139) (lf 108858899480596) (lf 40133852209157)) (node (lf 130853696299150) (lf 9371927859933582409756) (lf 1126015363751493682) (lf 130853696299150)) (node (lf 131405532684431) (lf 17247289364) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735727) (lf 909801896485928968) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 9224263832052555104278) (lf 82209907429036952849072136)) (node (lf 3825639465) (lf 8043699245025388494892) (lf 1098993765584830546) (lf 3825639465)) (node (lf 48934106587159) (lf 7248068641) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050111280234678) (lf 1098955282677137420) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 32437673631771) (lf 7600761199080276983824) (lf 1098962979259252762) (lf 32437673631771)) (node (lf 8523341871) (lf 9150566945342316298294) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 17247862852) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099734106334) (lf 9003083041655174840332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319071) (lf 6198817663272125448220) (lf 4563812394) (lf 1319071)) (node (lf 14027399367) (lf 137449759055994) (lf 14027399367) (lf 14027399367)) (node (lf 778329) (lf 630578717441228808) (lf 778329) (lf 778329)) (node (lf 3375389) (lf 1125977980356362254) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900803498022609028) (lf 3375457) (lf 1126034055449444372) (lf 900803498022609028)) (node (lf 11879686313) (lf 8043600158137004769310) (lf 1126008766681628740) (lf 11879686313)) (node (lf 14027448525) (lf 141303619682324) (lf 14027448525) (lf 14027448525)) (node (lf 16175194289) (lf 945830694041976840) (lf 16175194289) (lf 16175194289))) (node (node (lf 15944596496389) (lf 878304192388087836) (lf 9224470997635414523926) (lf 15944596496389)) (node (lf 33539064487979) (lf 9371765740242601426990) (lf 33539064487979) (lf 33539064487979)) (node (lf 122609976631495) (lf 141300532297770) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 7748326142271943819276) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981871590655615122) (lf 8043618164838932889616) (lf 134148203560998) (lf 981871590655615122)) (node (lf 466993) (lf 9371873833230728282170) (lf 466993) (lf 466993)) (node (lf 138003407855771) (lf 1157540566243360838) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227907) (lf 7305604285601620901902) (lf 3227907) (lf 3227907))) (node (node (lf 161631296618535) (lf 6862945485923151052828) (lf 909835981346619434) (lf 161631296618535)) (node (lf 8634058124478226456770) (lf 725157614727577612) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105561) (lf 7748272096877392019464) (lf 2105561) (lf 2105561)) (node (lf 3506473) (lf 84664945688596) (lf 3506473) (lf 3506473)))) (node (node (node (lf 95118293049477) (lf 3342703) (lf 82470620151830) (lf 95118293049477)) (node (lf 11363716799950966136882) (lf 7822338308443889827870) (lf 1099009158747635780) (lf 11363716799950966136882)) (node (lf 120410953392339) (lf 141297311383574) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 9224317867551502254088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447000599) (lf 927848737836482614) (lf 945840589646413850) (lf 47832447000599)) (node (lf 1126004373065261210) (lf 7527091336166825705524) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401673) (lf 10805084210) (lf 5973401673) (lf 5973401673)) (node (lf 9372076526007534436538) (lf 76970377756684) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8117414157133615939724) (lf 6862900447727854010392) (lf 130849266237478) (lf 8117414157133615939724)) (node (lf 2105505) (lf 8043735291414593568844) (lf 2105505) (lf 2105505)) (node (lf 8389369885) (lf 115457378844754) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 1098956382188945422) (lf 3326217) (lf 3326217))) (node (node (lf 32438747504683) (lf 8043591149838238384156) (lf 130849266565162) (lf 32438747504683)) (node (lf 100344827939109294114897932) (lf 945832893064945676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16711753897) (lf 1107960283042840584) (lf 16711753897) (lf 16711753897)) (node (lf 3309875) (lf 130849265991700) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 134148203626516) (lf 1089541)) (node (lf 25841409253391) (lf 7822338307344378200092) (lf 108858899480626) (lf 25841409253391)) (node (lf 114912858300615) (lf 78069889245198) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314162220) (lf 74769609572360) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 95668115996815) (lf 3219847) (lf 909809593067536406) (lf 95668115996815)) (node (lf 135802505322647) (lf 7527055302971760164908) (lf 945866979670638666) (lf 135802505322647)) (node (lf 102762974726248130400518164) (lf 141297579819034) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684412239320891446) (lf 9224011624975863758860) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 48929945346057) (lf 963886881576763476) (lf 1125984577425801242) (lf 48929945346057)) (node (lf 12684992669) (lf 8855355989767643299894) (lf 12684992669) (lf 12684992669)) (node (lf 51133398278219) (lf 141304022384690) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138711704186634747998) (lf 909804097791148044) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 122606218043535) (lf 9371783742546483036184) (lf 1108000964973576230) (lf 122606218043535)) (node (lf 179226167328839) (lf 9372026971011221946454) (lf 179226167328839) (lf 179226167328839)) (node (lf 8523603999) (lf 1126030759531855982) (lf 8523603999) (lf 8523603999)) (node (lf 3293463) (lf 891790798793261070) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 1071967769371164692) (lf 40134926082057)) (node (lf 3288719401) (lf 8043537107742221467678) (lf 137447141638194) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 10804936724) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144046262788374734) (lf 1098953083654062088) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114908697059469) (lf 3473791) (lf 9076707893861119770646) (lf 114908697059469)) (node (lf 8120639529) (lf 8855364991469339918380) (lf 9224444009022999085138) (lf 8120639529)) (node (lf 47834326425623) (lf 141303216980006) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515448) (lf 675616914483101708) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1270046982769180699) (lf 6862900443329807499280) (lf 9076870025646728658970) (lf 1270046982769180699)) (node (lf 12819325087) (lf 9372062982216054931510) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 141303216980036) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 9224479999337111142412) (lf 2105473) (lf 2105473))) (node (node (lf 12148121769) (lf 6715326497336932417564) (lf 7248166954) (lf 12148121769)) (node (lf 13490512009) (lf 88519813185544) (lf 13490512009) (lf 13490512009)) (node (lf 729121) (lf 7748263089678137262088) (lf 729121) (lf 729121)) (node (lf 3359007) (lf 9076897040647423164430) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155085) (lf 3490145) (lf 693636809342795798) (lf 1155085)) (node (lf 16174686377) (lf 7379535385880762466334) (lf 1098989367538040900) (lf 16174686377)) (node (lf 14027432137) (lf 137447611514900) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 1107960283043233800) (lf 16443662547) (lf 16443662547))) (node (node (lf 46730922074117) (lf 878304192522305566) (lf 84666959052826) (lf 46730922074117)) (node (lf 67624193450035) (lf 8855274920576303972398) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804116164759) (lf 141301337702442) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702429936701104186) (lf 76969169698828) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1286173) (lf 7896125277042280857616) (lf 108856349179942) (lf 1286173)) (node (lf 1564849) (lf 8855419042361449857082) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675162) (lf 1107994368642302022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 78069889286158) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663433) (lf 7527046286976412385308) (lf 1107994367903711274) (lf 26940786663433)) (node (lf 1053962173398212802) (lf 725162012774154252) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9445732885817342951584) (lf 9224011622776840503304) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260715) (lf 945840589646282772) (lf 3260715) (lf 3260715)))) (node (node (node (lf 918820095555379332) (lf 3482023) (lf 82466727870486) (lf 918820095555379332)) (node (lf 134153036562613) (lf 8043735266125826129950) (lf 1126034055449444420) (lf 134153036562613)) (node (lf 8929206034056162730178) (lf 1157560354231730198) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 1125974681821478920) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252047979033067543) (lf 927848738104918074) (lf 1107970178647670810) (lf 1252047979033067543)) (node (lf 4094124085) (lf 7822257255745224917044) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 141300532297778) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 1071933684510507020) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 34636696870935) (lf 9297870665461944008728) (lf 909835981346619430) (lf 34636696870935)) (node (lf 1728707) (lf 9298140910026889052236) (lf 1728707) (lf 1728707)) (node (lf 14832853149) (lf 1157559258746617938) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 891790796242960398) (lf 3211535) (lf 3211535))) (node (node (lf 163831125229611) (lf 7527091322972686172188) (lf 1099009158747635754) (lf 163831125229611)) (node (lf 990906280989769868) (lf 88520082161676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16644636840) (lf 675614714251886600) (lf 16644636840) (lf 16644636840)) (node (lf 3359031) (lf 3355787284) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1409392645) (lf 3260747) (lf 111055641018388) (lf 1409392645)) (node (lf 34637770711055) (lf 9371864809538799108124) (lf 1071967769371164722) (lf 34637770711055)) (node (lf 131405666967695) (lf 945844441963970574) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 909801896485896200) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113261375897743) (lf 3342715) (lf 1098960780235669526) (lf 113261375897743)) (node (lf 135252279746710) (lf 7527091331768779194412) (lf 1107996566927278154) (lf 135252279746710)) (node (lf 120960776315090) (lf 1157562553523453978) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204444672183) (lf 76968632680460) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107194376) (lf 1144046259834699888) (lf 9002902905366661087258) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 7896134305132256542774) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905995) (lf 141300532297796) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457138711701987074490430) (lf 8781596011980690964492) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191210140627843104918) (lf 8855355973274968883224) (lf 135247849947174) (lf 8191210140627843104918)) (node (lf 117661167575234) (lf 9372081016405773746266) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070879) (lf 1157562559563251828) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 909805197302775822) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205152083657170948) (lf 3424599) (lf 1126015363751493652) (lf 9740205152083657170948)) (node (lf 7583703085) (lf 9371720695450234617886) (lf 1108019656671526962) (lf 7583703085)) (node (lf 5436465229) (lf 111061479538708) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696787118) (lf 909801896485994504) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 114908697043081) (lf 963877532305375248) (lf 9224317875248083648534) (lf 114908697043081)) (node (lf 12416639129) (lf 9298140892434703007788) (lf 1126030756914511980) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 137449758998566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130805) (lf 8781325796003048243212) (lf 16712130805) (lf 16712130805))) (node (node (lf 87421711769747) (lf 6862963493724590800912) (lf 9224480007033692536858) (lf 87421711769747)) (node (lf 17114325175) (lf 7822338323837052616762) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139035) (lf 141303619682372) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056881) (lf 78072573493262) (lf 1056881) (lf 1056881))) (node (node (lf 98967590600836) (lf 7600770212876601507868) (lf 108856349327402) (lf 98967590600836)) (node (lf 1663051) (lf 74775448289288) (lf 1663051) (lf 1663051)) (node (lf 1827025) (lf 9224002615577585745928) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 82466190835732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217805837) (lf 3424613) (lf 9076491721079005593622) (lf 42334217805837)) (node (lf 1378133375436881971) (lf 7896044219945569435678) (lf 1071972167417741380) (lf 1378133375436881971)) (node (lf 14027399313) (lf 88520752709654) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 9076689871766028861448) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122309) (lf 927848736896958504) (lf 84669643407386) (lf 46732801122309)) (node (lf 67623924949035) (lf 9298086850338686091310) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076798002144061571270) (lf 17247862826) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140459) (lf 1107962482066243596) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 33537051025421) (lf 6715317487938654404632) (lf 130849266090022) (lf 33537051025421)) (node (lf 1548465) (lf 9298239979323086733370) (lf 1548465) (lf 1548465)) (node (lf 6241869909) (lf 111061479817290) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 1098956382188912654) (lf 3416479) (lf 3416479))) (node (node (lf 1333091880732508168) (lf 6862972507520915324956) (lf 1071967769371164714) (lf 1333091880732508168)) (node (lf 59928551710789) (lf 88520081621004) (lf 59928551710789) (lf 59928551710789)) (node (lf 16242262210) (lf 74769609424904) (lf 16242262210) (lf 16242262210)) (node (lf 3391789) (lf 1125984577425457172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7527046286980976582788) (lf 3252619) (lf 82470620184598) (lf 7527046286980976582788)) (node (lf 65424767508531) (lf 8855419026968287068190) (lf 8781560015069509140550) (lf 65424767508531)) (node (lf 8929206034056095482002) (lf 88521021145114) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 9076897037348888281096) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118207768879251) (lf 963880284506996808) (lf 945840589646479386) (lf 118207768879251)) (node (lf 4094074909) (lf 7822320306140008218676) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 115457378631730) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 891789696731480076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52231030431771) (lf 6862999526919656341528) (lf 1098987168514752550) (lf 52231030431771)) (node (lf 5704851525) (lf 9298276018015710412876) (lf 5704851525) (lf 5704851525)) (node (lf 16980353229) (lf 130849266565153) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 1098956382189010958) (lf 3375377) (lf 3375377))) (node (node (lf 33538124898317) (lf 7379535384781250838556) (lf 1126034055449444394) (lf 33538124898317)) (node (lf 120960239378572) (lf 1098966829160628236) (lf 120960239378572) (lf 120960239378572)) (node (lf 16846250187) (lf 675614718144200712) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 115454224187412) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1122437) (lf 3359055) (lf 134148203773972) (lf 1122437)) (node (lf 131403519221903) (lf 8043744272225569259548) (lf 115455969345586) (lf 131403519221903)) (node (lf 122609439694991) (lf 1107974028549603342) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386740299874350) (lf 1107960283042988040) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 44533509398537) (lf 3441021) (lf 891795196839772182) (lf 44533509398537)) (node (lf 3825655861) (lf 9371783753541599313964) (lf 9076897073632771997770) (lf 3825655861)) (node (lf 134155184308437) (lf 8657600550) (lf 134155184308437) (lf 134155184308437)) (node (lf 1144050661371822294) (lf 909804095509004300) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 972878685320454294) (lf 5829873768000938803216) (lf 945840591391571994) (lf 972878685320454294)) (node (lf 4228309039) (lf 9371900852629469298742) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 141301337702468) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578824383) (lf 1071933684510982156) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 270367) (lf 9150666008041444212760) (lf 1126030756914511910) (lf 270367)) (node (lf 48933166964745) (lf 88520216551438) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114587343) (lf 630578715964833800) (lf 17114587343) (lf 17114587343)) (node (lf 3244315) (lf 9224317870850037137422) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110511187435657) (lf 3391835) (lf 137447141638164) (lf 110511187435657)) (node (lf 11879702701) (lf 6862999530218191224862) (lf 108858899480644) (lf 11879702701)) (node (lf 5436448841) (lf 141301337702420) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161132323242032) (lf 1107960283043086344) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10403111059) (lf 954870333587488792) (lf 1125982378402873366) (lf 10403111059)) (node (lf 12416524441) (lf 6863008546213539004462) (lf 9224471046013926146158) (lf 12416524441)) (node (lf 119311441748119) (lf 10805084202) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114393) (lf 693631311247785996) (lf 16712114393) (lf 16712114393))) (node (node (lf 120407060603027) (lf 7527055287578597376016) (lf 111055640805414) (lf 120407060603027)) (node (lf 9371806279240076607646) (lf 9371864826031473524794) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003676356811) (lf 141303753916484) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 7305586271203111387150) (lf 2105585) (lf 2105585))) (node (node (lf 12081004676) (lf 8855148809891132719132) (lf 130849266237482) (lf 12081004676)) (node (lf 181425459019851) (lf 141296371859464) (lf 181425459019851) (lf 181425459019851)) (node (lf 1810641) (lf 639585916695986184) (lf 1810641) (lf 1810641)) (node (lf 3326247) (lf 82470620020756) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9887797121271134789636) (lf 3211631) (lf 82467935797270) (lf 9887797121271134789636)) (node (lf 1482805) (lf 9297996769550045495326) (lf 130849266565188) (lf 1482805)) (node (lf 1522266157846528083) (lf 141297311055894) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8121131093) (lf 9076707886164538376200) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182981059645553156100) (lf 927848737299611694) (lf 1125984577425555482) (lf 10182981059645553156100)) (node (lf 138001394393243) (lf 9298239972726016966702) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076798002144061472918) (lf 141303753916458) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034555501134010) (lf 1071933684510441484) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 85837127663781805736230924) (lf 7822122132363240767512) (lf 108856349327398) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 9372081006510169096264) (lf 1515681) (lf 1515681)) (node (lf 6241820749) (lf 1126010966175072330) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 78069889318926) (lf 3547567) (lf 3547567))) (node (node (lf 12416524425) (lf 8043564128240474112028) (lf 115455969345578) (lf 12416524425)) (node (lf 59928551710733) (lf 88520081833996) (lf 59928551710733) (lf 59928551710733)) (node (lf 195720855257156) (lf 945830694041583624) (lf 195720855257156) (lf 195720855257156)) (node (lf 3522863) (lf 108856349081620) (lf 3522863) (lf 3522863)))) (node (node (node (lf 43433863553039) (lf 3375481) (lf 82467935895574) (lf 43433863553039)) (node (lf 65425170161715) (lf 9372026940224896368670) (lf 9002956972751445442630) (lf 65425170161715)) (node (lf 64327135158341) (lf 88521021358106) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982617780) (lf 639588117464072204) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 819742003801809042) (lf 963882483530252364) (lf 1125984577425653786) (lf 819742003801809042)) (node (lf 8389107741) (lf 9372026952319524274228) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 17247862834) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245757) (lf 1071933684510654476) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614550798350) (lf 7896026202248525037592) (lf 111057922768934) (lf 86441664369572614550798350)) (node (lf 46734412128261) (lf 9371909873022863589454) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087631) (lf 135247849947169) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 909805195021025294) (lf 3490065) (lf 3490065))) (node (node (lf 11879686285) (lf 7896044218846057807900) (lf 115454224400434) (lf 11879686285)) (node (lf 52232104534087) (lf 1157562552583929868) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584194605) (lf 693629111956094984) (lf 7584194605) (lf 7584194605)) (node (lf 3506497) (lf 135247849406484) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1597573) (lf 3227975) (lf 115454224252948) (lf 1597573)) (node (lf 26941189349391) (lf 9371783744745506291740) (lf 137447141310514) (lf 26941189349391)) (node (lf 100948774286038799349235726) (lf 88520215838734) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389500973) (lf 8781343808202534502408) (lf 8389500973) (lf 8389500973))) (node (node (lf 1216014783430770703) (lf 3506553) (lf 1107967979624480790) (lf 1216014783430770703)) (node (lf 65424633159703) (lf 7822320299542938452008) (lf 1126008766681940038) (lf 65424633159703)) (node (lf 64327135043605) (lf 945844442769276954) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 8781289767206029213708) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 981897981551394894) (lf 1071941381092048922) (lf 1253401)) (node (lf 12685058221) (lf 9371783759039157452854) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 141303619682354) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 7748524300655548481548) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 122606218076303) (lf 7896044216647034552344) (lf 115455969345574) (lf 122606218076303)) (node (lf 47834058006599) (lf 9372026969911710318676) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 141304022384748) (lf 6376054815) (lf 6376054815)) (node (lf 3326229) (lf 1107963581578117134) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40134925950981) (lf 3293523) (lf 1098987168514752532) (lf 40134925950981)) (node (lf 1071961176731410574) (lf 9372026939125384740892) (lf 130849266565170) (lf 1071961176731410574)) (node (lf 131406606491791) (lf 10804871188) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507191861423) (lf 945830694041763848) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 909809595349286934) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 8855355984270085161004) (lf 1108000964973789266) (lf 3825639449)) (node (lf 52232641470535) (lf 10805411878) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 1107962482066096140) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 8043483056850111528976) (lf 1107970178648211482) (lf 50029859676187)) (node (lf 8523341855) (lf 9298140897932261146678) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961290) (lf 130849266237473) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099733975230) (lf 9224443970540092112908) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319069) (lf 6346391615862070296604) (lf 108856349179946) (lf 1319069)) (node (lf 114912455614601) (lf 725156514947497992) (lf 114912455614601) (lf 114912455614601)) (node (lf 778321) (lf 630578717978099720) (lf 778321) (lf 778321)) (node (lf 3391773) (lf 9003083042754686468110) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294115631236) (lf 3408225) (lf 1126035154961088532) (lf 900812294115631236)) (node (lf 11879686289) (lf 8855256897381701435422) (lf 945866977925742660) (lf 11879686289)) (node (lf 14027448521) (lf 141303753916436) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731607728) (lf 74774039003144) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 29139004497941) (lf 954870333855924252) (lf 9224480004834669281302) (lf 29139004497941)) (node (lf 33539064422427) (lf 7600896323561772761134) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976631447) (lf 111061479538730) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727731871803) (lf 693631315676971020) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983952629915) (lf 9371783738148436525072) (lf 135247849406502) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 8043735281518988918842) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407790235) (lf 108862456561734) (lf 138003407790235) (lf 138003407790235)) (node (lf 3252619) (lf 693632415188598798) (lf 3252619) (lf 3252619))) (node (node (lf 161631833489447) (lf 7379454319987958022172) (lf 945864778902454314) (lf 161631833489447)) (node (lf 981897982156300482) (lf 1157503178955145228) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1777825) (lf 639585921125171208) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 84665214124052) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112710479093893) (lf 3408241) (lf 1071939182068547606) (lf 112710479093893)) (node (lf 11363716799950966136852) (lf 8043699237328807100446) (lf 1108016358136594500) (lf 11363716799950966136852)) (node (lf 118211795902611) (lf 1157555956185153558) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320629) (lf 1071931485487726600) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832447049751) (lf 954870335600754742) (lf 84669643440154) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 7896026217641687826484) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901719) (lf 8657600562) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 909804095509250060) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224588) (lf 7379409281792660979736) (lf 134148203773990) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 8855392030659290234956) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853205) (lf 141301337915474) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 1107963581577904142) (lf 3178765) (lf 3178765))) (node (node (lf 1342104577880981547) (lf 9371756723147742019612) (lf 134148204101674) (lf 1342104577880981547)) (node (lf 114912724082829) (lf 945844441829752844) (lf 114912724082829) (lf 114912724082829)) (node (lf 16644964552) (lf 1125974681820758024) (lf 16644964552) (lf 16644964552)) (node (lf 3326259) (lf 134148203528212) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 872488965) (lf 3539273) (lf 135247849472020) (lf 872488965)) (node (lf 61026049810471) (lf 7896125283639350624284) (lf 1071965570347876402) (lf 61026049810471)) (node (lf 114912858300559) (lf 88520216051726) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 74770146443272) (lf 1957999) (lf 1957999))) (node (node (lf 113260302041231) (lf 3244411) (lf 945838390623371286) (lf 113260302041231)) (node (lf 104465954168982) (lf 7600842279266732589100) (lf 9224317903835385970762) (lf 104465954168982)) (node (lf 134704738771155) (lf 1098966830100152346) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684415537855774774) (lf 675616911396077580) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84626873552489231146975240) (lf 981901280086278228) (lf 7453376403172240179226) (lf 84626873552489231146975240)) (node (lf 16980091053) (lf 9150503894947532996662) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978131) (lf 108856349327393) (lf 67626206978131) (lf 67626206978131)) (node (lf 115457138711704186634747966) (lf 8781559983183671934988) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122608365592727) (lf 7822320290746845429784) (lf 1126015363751493670) (lf 122608365592727)) (node (lf 118211393167559) (lf 9372081014206750490710) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070935) (lf 1108019656671526945) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 8781541969884674048014) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740061028098951421956) (lf 3424597) (lf 1107996566926999572) (lf 9740061028098951421956)) (node (lf 3288719377) (lf 6862963501421172195358) (lf 1099009158747635762) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 8657453076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374702) (lf 1107960283043020808) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 97316511015049) (lf 3506559) (lf 9224281846451064619030) (lf 97316511015049)) (node (lf 8120639513) (lf 9371873825534146887724) (lf 9224480037820018114642) (lf 8120639513)) (node (lf 65426781003799) (lf 141303619682342) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 7453160222693544607756) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1270064574955225115) (lf 7526983229984559317008) (lf 9224443978236673507354) (lf 1270064574955225115)) (node (lf 17114325179) (lf 9372080996614564446262) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 134148203773985) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056895) (lf 78068144308238) (lf 1056895) (lf 1056895))) (node (node (lf 11611218053) (lf 6862900449926877265948) (lf 130849266090026) (lf 11611218053)) (node (lf 14027399305) (lf 88519813251080) (lf 14027399305) (lf 14027399305)) (node (lf 106390194915959185433296928) (lf 630578721870413832) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490079) (lf 9224470993237368012814) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 693636810550755350) (lf 24740957921293)) (node (lf 16174686353) (lf 7527109338470707314718) (lf 1107996566926999620) (lf 16174686353)) (node (lf 16174948557) (lf 141304022384660) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 1125974681821151240) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801155093) (lf 927848736225869854) (lf 891797393312628762) (lf 46732801155093)) (node (lf 67624193450027) (lf 9297996778346138517550) (lf 67624193450027) (lf 67624193450027)) (node (lf 135804653068487) (lf 7248101409) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946306041455445753914) (lf 76970377658380) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 15944730714125) (lf 9371864802941729341456) (lf 111055640870950) (lf 15944730714125)) (node (lf 1564833) (lf 9150566947541339553850) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029609626) (lf 1157560357452955718) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 909805195020779534) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174537) (lf 8043555121041219354652) (lf 1126008766681628714) (lf 31338833174537)) (node (lf 1679437) (lf 725164211797442572) (lf 1679437) (lf 1679437)) (node (lf 1990891) (lf 675614712372822024) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 84669643309076) (lf 3309867) (lf 3309867)))) (node (node (node (lf 918828891648401540) (lf 3506545) (lf 82467935830038) (lf 918828891648401540)) (node (lf 1499191) (lf 8043744273325080887326) (lf 1126035154961088580) (lf 1499191)) (node (lf 8043744303020015894674) (lf 1125988427595989014) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028021) (lf 9003083039456151584776) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252047979033116695) (lf 954870335869190202) (lf 1125984577425588250) (lf 1252047979033116695)) (node (lf 4094124077) (lf 7896044232040197341236) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 111061479538738) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 1098955282677383180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882915351) (lf 6862963498122637312024) (lf 945864778902454310) (lf 52228882915351)) (node (lf 46734412161093) (lf 9371927886321861476428) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 1157560358258262098) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 945833992576712718) (lf 3244303) (lf 3244303))) (node (node (lf 1417261) (lf 7896026204447548293148) (lf 1108016358136594474) (lf 1417261)) (node (lf 114362968260748) (lf 141296640294924) (lf 114362968260748) (lf 114362968260748)) (node (lf 136355549610152) (lf 675614715459846152) (lf 136355549610152) (lf 136355549610152)) (node (lf 3522871) (lf 4563746836) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 4630618117) (lf 3293515) (lf 115454224400404) (lf 4630618117)) (node (lf 61027123585063) (lf 8043708243428550230044) (lf 1098989367538040882) (lf 61027123585063)) (node (lf 122609439695047) (lf 88520216379406) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826438094895) (lf 74774038757384) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 3375485) (lf 1107967979624628246) (lf 1187857)) (node (lf 1107989974287310998) (lf 9371765739143089799212) (lf 1126010965705195594) (lf 1107989974287310998)) (node (lf 1098999269854716114) (lf 17247387686) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 76969169551372) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119307280507017) (lf 1144052856904466556) (lf 9076689881661633511450) (lf 119307280507017)) (node (lf 4228341807) (lf 9150512902146787754038) (lf 4228341807) (lf 4228341807)) (node (lf 67626341195859) (lf 111061479538756) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578889967) (lf 9002956940865608237068) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8191210140627843104910) (lf 9298077831044803428376) (lf 137447141638182) (lf 8191210140627843104910)) (node (lf 117661570228418) (lf 9372063014101892137072) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967038159) (lf 1126035157578367094) (lf 14967038159) (lf 14967038159)) (node (lf 3473689) (lf 9002920913168100835342) (lf 3473689) (lf 3473689)))) (node (node (node (lf 84122371432581) (lf 3473751) (lf 130849266565140) (lf 84122371432581)) (node (lf 3288670225) (lf 6715398556030482104350) (lf 1126035154961088562) (lf 3288670225)) (node (lf 5436465225) (lf 115454224113684) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 945830694041829384) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850316) (lf 981891930814890000) (lf 1071939182069121046) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9371927868729675431980) (lf 1108019656671527020) (lf 16711622839)) (node (lf 103367511432038389123694614) (lf 10804936746) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775554777) (lf 9076473701182937939980) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102815008792731) (lf 7527046280379342618640) (lf 3355787302) (lf 102815008792731)) (node (lf 12819226783) (lf 8043699252721969889338) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066955) (lf 135247849619489) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 1071934784021889038) (lf 2105599) (lf 2105599))) (node (node (lf 12081004712) (lf 7822131141761518780444) (lf 111055641018410) (lf 12081004712)) (node (lf 50033081294923) (lf 141296371531784) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105567) (lf 639585915219591176) (lf 2105567) (lf 2105567)) (node (lf 3227943) (lf 82466727706644) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9887652997286160605188) (lf 3506533) (lf 9224065673668950442006) (lf 9887652997286160605188)) (node (lf 168228903354419) (lf 8043618172535514284062) (lf 1098993765584617540) (lf 168228903354419)) (node (lf 16174948497) (lf 141297310842902) (lf 16174948497) (lf 16174948497)) (node (lf 8389599349) (lf 909801898767892488) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836931263069331460) (lf 954870334661230632) (lf 1071941381091803162) (lf 10182836931263069331460)) (node (lf 67623924949019) (lf 9150548926545760272430) (lf 67623924949019) (lf 67623924949019)) (node (lf 8191327264458147414166) (lf 141303216980010) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067163835) (lf 76969169731596) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 51129237069837) (lf 6862891440528599253016) (lf 134148203626534) (lf 51129237069837)) (node (lf 1548449) (lf 9372026955618059157562) (lf 1548449) (lf 1548449)) (node (lf 6241869901) (lf 111059332333642) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 1107963581577871374) (lf 3449251) (lf 3449251))) (node (node (lf 1333096279248805896) (lf 7379481341585722294300) (lf 1098989367538040874) (lf 1333096279248805896)) (node (lf 42336231399437) (lf 141296639754252) (lf 42336231399437) (lf 42336231399437)) (node (lf 958573) (lf 74770146295816) (lf 958573) (lf 958573)) (node (lf 3457325) (lf 2818883604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1171471) (lf 3277175) (lf 1071939182068580374) (lf 1171471)) (node (lf 65424767508519) (lf 9150566932148176764958) (lf 9224281872839343685702) (lf 65424767508519)) (node (lf 1744981) (lf 141297579278362) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863540) (lf 9224470989938833129480) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118208171548823) (lf 981894683016511560) (lf 84669643505690) (lf 118208171548823)) (node (lf 8389107765) (lf 7822338320538517733428) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 141301337702450) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 909804095509397516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 34636696838159) (lf 7527082313574408159256) (lf 1107994367903711270) (lf 34636696838159)) (node (lf 46734143692805) (lf 9372062994310682837068) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832738461) (lf 130850541650028) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 1107963581577969678) (lf 3408145) (lf 3408145))) (node (node (lf 59927477723179) (lf 7527109337371195686940) (lf 1126035154961088554) (lf 59927477723179)) (node (lf 1695823) (lf 1107974028415385612) (lf 1695823) (lf 1695823)) (node (lf 137454927306954) (lf 8781325793804024987656) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408193) (lf 7248101396) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1155205) (lf 3457359) (lf 135247849619476) (lf 1155205)) (node (lf 131404458745999) (lf 8855419025868775440412) (lf 1071972167417741362) (lf 131404458745999)) (node (lf 131405532717199) (lf 1125988427059118094) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735787) (lf 1125974681820905480) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 82208726765350394861289480) (lf 3473789) (lf 8781541974282720559126) (lf 82208726765350394861289480)) (node (lf 3825655849) (lf 7600977387255553949740) (lf 9224471026222716846154) (lf 3825655849)) (node (lf 1761367) (lf 17247535142) (lf 1761367) (lf 1761367)) (node (lf 1144050661371822262) (lf 945832893064839180) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7969822190145161576584) (lf 6420169578360718196752) (lf 8781596019677272358938) (lf 7969822190145161576584)) (node (lf 4228309023) (lf 8855401025763917086774) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 7248314401) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204310388927) (lf 1098955282677858316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 270365) (lf 9372026936926361485336) (lf 1108019656671526950) (lf 270365)) (node (lf 44535120437257) (lf 10805583892) (lf 44535120437257) (lf 44535120437257)) (node (lf 14966972575) (lf 5534653800828964536328) (lf 14966972575) (lf 14966972575)) (node (lf 3277083) (lf 1071934784022609934) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261177481) (lf 3490139) (lf 1108016358136594452) (lf 110512261177481)) (node (lf 11879702697) (lf 7822230222052832739358) (lf 1071965570347876420) (lf 11879702697)) (node (lf 7583965261) (lf 10805411860) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323012656) (lf 1125974681821003784) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14161207443) (lf 963877532842246168) (lf 9003083047152732979222) (lf 14161207443)) (node (lf 16711622825) (lf 7896026214343152943150) (lf 9224480053213180903534) (lf 16711622825)) (node (lf 135804250415303) (lf 8657600554) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 693631311784656908) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008776339) (lf 7379517363785671557136) (lf 115454224187430) (lf 102815008776339)) (node (lf 516153) (lf 8043708259921224646714) (lf 516153) (lf 516153)) (node (lf 138003676356763) (lf 137449758998596) (lf 138003676356763) (lf 138003676356763)) (node (lf 3162371) (lf 675618016679084046) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 9150296715071022415900) (lf 134148203773994) (lf 30239724216359)) (node (lf 120410416455883) (lf 1157559253780561928) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105565) (lf 639585917232857096) (lf 2105565) (lf 2105565)) (node (lf 3375401) (lf 1071939182068416532) (lf 3375401) (lf 3375401)))) (node (node (node (lf 86321394720901) (lf 3244399) (lf 891795194289373206) (lf 86321394720901)) (node (lf 31339638579221) (lf 9371783745845017919518) (lf 134148204101700) (lf 31339638579221)) (node (lf 185823237144659) (lf 1157533965952270358) (lf 185823237144659) (lf 185823237144659)) (node (lf 8121131061) (lf 9224281838754483224584) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 954870335063883822) (lf 84665751126042) (lf 1237015)) (node (lf 138001528610971) (lf 9372026949020989390894) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076798001593970114710) (lf 137449758998570) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372081034555501002938) (lf 1098955282677317644) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 103914386186381) (lf 7895909108658213191704) (lf 111055641018406) (lf 103914386186381)) (node (lf 2105529) (lf 8855365009061525962828) (lf 2105529) (lf 2105529)) (node (lf 6241820701) (lf 1157562556744679498) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 909805195020812302) (lf 3383707) (lf 3383707))) (node (node (lf 1515689) (lf 6862999529118679597084) (lf 1098993765584617514) (lf 1515689)) (node (lf 44535388872717) (lf 141296639967244) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081609) (lf 74774038609928) (lf 16712081609) (lf 16712081609)) (node (lf 3195187) (lf 111055640772628) (lf 3195187) (lf 3195187)))) (node (node (node (lf 43433863667727) (lf 3408249) (lf 909809593067388950) (lf 43433863667727)) (node (lf 30239992635415) (lf 9372080983420424912926) (lf 9076743949046417866822) (lf 30239992635415)) (node (lf 46734814781461) (lf 891801247240732698) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 7305550241306580729868) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664914) (lf 981896882039767116) (lf 891797393312874522) (lf 963857191877664914)) (node (lf 12685107381) (lf 9372080995515052818484) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 141303216980018) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606975676) (lf 1098955282677530636) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664369572614550765582) (lf 9297978751853001097240) (lf 1071967769371164710) (lf 86441664369572614550765582)) (node (lf 5167947781) (lf 9372062995410194464846) (lf 5167947781) (lf 5167947781)) (node (lf 8523604059) (lf 135250735710316) (lf 8523604059) (lf 8523604059)) (node (lf 3522833) (lf 945833992576860174) (lf 3522833) (lf 3522833))) (node (node (lf 12684992653) (lf 8043618171436002656284) (lf 7248314418) (lf 12684992653)) (node (lf 61028197556295) (lf 88520215658510) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 693629112224530440) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 137447141097492) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1597587) (lf 3260743) (lf 7248166932) (lf 1597587)) (node (lf 26941189316623) (lf 7822320292945868685340) (lf 909835981346619442) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 141296773971982) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 9076491713382424199176) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124972175) (lf 3539321) (lf 1125982378402398230) (lf 113810124972175)) (node (lf 93696104730989123407855638) (lf 7822338313941447966760) (lf 9076870049835984470086) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1157540563290570778) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1684415537923154006) (lf 9002650696090946486284) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 13745439023113) (lf 1117005970372755534) (lf 1098962979258925082) (lf 13745439023113)) (node (lf 12685058205) (lf 7822338321638029361206) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 141303753916466) (lf 16711884953) (lf 16711884953)) (node (lf 69827243728991) (lf 891789699281633292) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 122608365592731) (lf 8043618169236979400728) (lf 1071972167417741350) (lf 122608365592731)) (node (lf 179225630408775) (lf 9372081013107238862932) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523604047) (lf 1157559260625666158) (lf 8523604047) (lf 8523604047)) (node (lf 3211543) (lf 1125977980356034574) (lf 3211543) (lf 3211543)))) (node (node (node (lf 22541666230281) (lf 3342675) (lf 945866977925742612) (lf 22541666230281)) (node (lf 130854635823246) (lf 9372080982320913285148) (lf 134148204101682) (lf 130854635823246)) (node (lf 8781650092566125297862) (lf 17247322132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 74774038790152) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 79724190736521) (lf 3408255) (lf 8781559988681230073878) (lf 79724190736521)) (node (lf 8120639541) (lf 9298077842039919706156) (lf 1126015363751706706) (lf 8120639541)) (node (lf 65427317907539) (lf 8657928230) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393817) (lf 1125976880844013580) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50031738724379) (lf 9371648630159615164432) (lf 1125984577426128922) (lf 50031738724379)) (node (lf 12819325111) (lf 9372026953419035902006) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 130852689133636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099197104318) (lf 9076897039547911536652) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319065) (lf 6420178592157042720796) (lf 111055640870954) (lf 1319065)) (node (lf 14564270279) (lf 88519813005320) (lf 14564270279) (lf 14564270279)) (node (lf 761945) (lf 630578719186059272) (lf 761945) (lf 761945)) (node (lf 3440925) (lf 9076870019049658892302) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294652502148) (lf 3440993) (lf 693636808537489430) (lf 900812294652502148)) (node (lf 16174686381) (lf 9297978755151535980574) (lf 111057922768964) (lf 16174686381)) (node (lf 16174948559) (lf 137447141023764) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 1071931485487398920) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 981891931620196380) (lf 84665214222362) (lf 46731190542357)) (node (lf 67624059232283) (lf 7896044228741662457902) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164807) (lf 115459526115370) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 8781343810401557757964) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983818403986) (lf 7822320286348798918672) (lf 137447141097510) (lf 981886983818403986)) (node (lf 1564861) (lf 8043744288718243676218) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675210) (lf 141300532609094) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 9224065669270903930894) (lf 3260675) (lf 3260675))) (node (node (lf 161631833538599) (lf 8043537106642709839900) (lf 108858899480618) (lf 161631833538599)) (node (lf 1053955576194228418) (lf 88520081440780) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2105553) (lf 8781289765007005958152) (lf 2105553) (lf 2105553)) (node (lf 3195179) (lf 84665750994964) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112711552966797) (lf 3441009) (lf 1098960780235423766) (lf 112711552966797)) (node (lf 16443187381) (lf 9371864810638310735902) (lf 1126030756914511940) (lf 16443187381)) (node (lf 120410819158163) (lf 1098966829831716886) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 1098953083654602760) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1252030385236410391) (lf 963877534855512118) (lf 1071941381091835930) (lf 1252030385236410391)) (node (lf 137451571470490) (lf 8855256909476329340980) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973401625) (lf 17247535154) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 945832893065084940) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1302559) (lf 7822131139562495524888) (lf 135247849619494) (lf 1302559)) (node (lf 1630403) (lf 9298113888429124780108) (lf 1630403) (lf 1630403)) (node (lf 14832853197) (lf 1157555960211685458) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 1125977980355821582) (lf 3244301) (lf 3244301))) (node (node (lf 163830319906859) (lf 6863008536317934354460) (lf 135247849947178) (lf 163830319906859)) (node (lf 121509793849485) (lf 945832896219463692) (lf 121509793849485) (lf 121509793849485)) (node (lf 16644964520) (lf 675614713446580232) (lf 16644964520) (lf 16644964520)) (node (lf 3391797) (lf 135247849373716) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1409359877) (lf 3195211) (lf 137447141163028) (lf 1409359877)) (node (lf 61027123585067) (lf 8043699236229295472668) (lf 1126008766681628722) (lf 61027123585067)) (node (lf 131405666967751) (lf 78073983172622) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 74771354402824) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113261375783055) (lf 3277179) (lf 82470620397590) (lf 113261375783055)) (node (lf 135252682408119) (lf 8855220876281263800364) (lf 1071967769371443274) (lf 135252682408119)) (node (lf 134705007206611) (lf 1157560354500165658) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775538391) (lf 693631310173995020) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84628054252200188107210772) (lf 1117009268907638868) (lf 891797395863027738) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 9298077847537477845046) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978123) (lf 108862456250436) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138711704186634616894) (lf 9002920912068589207564) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7010483411371519295630) (lf 8043681219631762702360) (lf 130849266565158) (lf 7010483411371519295630)) (node (lf 963883583378350274) (lf 9298239996915272777818) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967070927) (lf 1108019657409740916) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 9002902898769591320590) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205143287027277828) (lf 3539285) (lf 1126010965704917012) (lf 9740205143287027277828)) (node (lf 3288703017) (lf 7527046288075924013086) (lf 1108016358136594482) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 10805084180) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913600174) (lf 1125974681820938248) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 114908697059465) (lf 3539327) (lf 945838392368316438) (lf 114908697059465)) (node (lf 12416639157) (lf 9371900847131911159852) (lf 1099009158747635820) (lf 12416639157)) (node (lf 65426780905495) (lf 135250735710246) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259286072) (lf 7748308127873434304524) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1270064576834273307) (lf 8043492064049366286352) (lf 9076897047244492931098) (lf 1270064576834273307)) (node (lf 12819292335) (lf 7822320309438543102010) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439131) (lf 134151224066116) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 78068681179150) (lf 1056893) (lf 1056893))) (node (node (lf 12148088965) (lf 7379409283991684235292) (lf 135247849472042) (lf 12148088965)) (node (lf 14564270217) (lf 74771354361864) (lf 14564270217) (lf 14564270217)) (node (lf 1827037) (lf 8781280757807751200776) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 693636807732150292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42333143965709) (lf 3539297) (lf 693636813235109910) (lf 42333143965709)) (node (lf 8855234388183685070992) (lf 7600896314765679738910) (lf 1126010965704917060) (lf 8855234388183685070992)) (node (lf 14027432081) (lf 1157509776696098838) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 7453376393276635529224) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509573) (lf 963877533244899358) (lf 909811792090546202) (lf 46731190509573)) (node (lf 67624193450011) (lf 9371783754641110941742) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804653068439) (lf 10805411882) (lf 135804653068439) (lf 135804653068439)) (node (lf 1702428837122097210) (lf 76973062012940) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 33537051025429) (lf 9372080975723843518480) (lf 115454224252966) (lf 33537051025429)) (node (lf 2105535) (lf 9298140900131284402234) (lf 2105535) (lf 2105535)) (node (lf 9224362949183415074970) (lf 1126008769299300422) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326211) (lf 945833992576614414) (lf 3326211) (lf 3326211))) (node (node (lf 10920724719606218145800) (lf 9371720694350722990108) (lf 945866977925742634) (lf 10920724719606218145800)) (node (lf 59928820162635) (lf 1157509776025010188) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925315) (lf 693629111150739464) (lf 1925315) (lf 1925315)) (node (lf 3326251) (lf 1071941381091704852) (lf 3326251) (lf 3326251)))) (node (node (node (lf 918828892453732493) (lf 3539313) (lf 909809593067323414) (lf 918828892453732493)) (node (lf 31339772796967) (lf 8855401012569777553438) (lf 7748542346939895201862) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 1157562553255018518) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641074869) (lf 9076870015751124008968) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87421443301523) (lf 981891933633462330) (lf 84666959151130) (lf 87421443301523)) (node (lf 4094124061) (lf 8043618184630142189620) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 115454224252961) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366077) (lf 1107962482066341900) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 34636696870927) (lf 7527046284777389129752) (lf 108858899480614) (lf 34636696870927)) (node (lf 5167980613) (lf 9150666036628746534988) (lf 5167980613) (lf 5167980613)) (node (lf 16980353237) (lf 1126015366369067090) (lf 16980353237) (lf 16980353237)) (node (lf 3293455) (lf 78072573739022) (lf 3293455) (lf 3293455))) (node (node (lf 26941055131661) (lf 8043600157037493141532) (lf 1126030756914511914) (lf 26941055131661)) (node (lf 990906280989769868) (lf 1071945231396356108) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846282987) (lf 7453160220494521352200) (lf 16846282987) (lf 16846282987)) (node (lf 3391803) (lf 108856349114388) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 4630683653) (lf 3342667) (lf 7248314388) (lf 4630683653)) (node (lf 61026049777679) (lf 8043735265026314502172) (lf 1107996566926999602) (lf 61026049777679)) (node (lf 131405532717255) (lf 1157555955648282638) (lf 131405532717255) (lf 131405532717255)) (node (lf 1648386740367253550) (lf 1071931485487153160) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 9346855575561) (lf 3391869) (lf 1125982378402545686) (lf 9346855575561)) (node (lf 135252682399894) (lf 7527109346167288709164) (lf 9003083075740035301450) (lf 135252682399894)) (node (lf 134154915848402) (lf 4563714081) (lf 134154915848402) (lf 134154915848402)) (node (lf 140204310421719) (lf 76970377510924) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 828750302635278472) (lf 7379382255796850196496) (lf 9224263834251578359834) (lf 828750302635278472)) (node (lf 4228341791) (lf 9371873831031705026614) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905947) (lf 141300800766020) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578889919) (lf 9076743917160580661260) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191210140627843072142) (lf 9371864807339775852568) (lf 1099009158747635750) (lf 8191210140627843072142)) (node (lf 1646665) (lf 9372081028500401651824) (lf 1646665) (lf 1646665)) (node (lf 17114587351) (lf 1157562559697469558) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 945833994321805326) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110510650499205) (lf 3539287) (lf 134148204101652) (lf 110510650499205)) (node (lf 7583703081) (lf 6862972508620426952734) (lf 909835981346619460) (lf 7583703081)) (node (lf 7583965263) (lf 115459526115348) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 74774038855688) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7674638256168252850312) (lf 878297595049787416) (lf 1098960780235997206) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 9372026947921477763116) (lf 1126034055449444460) (lf 12416622745)) (node (lf 119311441748167) (lf 17247387690) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130777) (lf 9224047653772882788364) (lf 16712130777) (lf 16712130777))) (node (node (lf 120407194837147) (lf 7600833256674315042832) (lf 4563746854) (lf 120407194837147)) (node (lf 17114325167) (lf 8855355991966666555450) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356819) (lf 135250735710276) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 1125977980355641358) (lf 2105597) (lf 2105597))) (node (node (lf 11544100996) (lf 7895918118056491204636) (lf 115454224400426) (lf 11544100996)) (node (lf 181424653697099) (lf 945844441561317384) (lf 181424653697099) (lf 181424653697099)) (node (lf 1826977) (lf 5682236760618164142088) (lf 1826977) (lf 1826977)) (node (lf 3260711) (lf 82467935666196) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9887797112474236461060) (lf 3539301) (lf 82466190966806) (lf 9887797112474236461060)) (node (lf 168229171789875) (lf 8855274911780210950174) (lf 1108000964973576260) (lf 168229171789875)) (node (lf 1728595) (lf 141297310908438) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 8781559980984648679432) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046451145187332) (lf 954870334929666092) (lf 1098962979258679322) (lf 10182981046451145187332)) (node (lf 67623924883483) (lf 9371909855430677545006) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798002144061571222) (lf 134151224066090) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578791643) (lf 76970377691148) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 85837127663781805736280084) (lf 7379400274593406222360) (lf 135247849472038) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 9372062984415078187066) (lf 2105533) (lf 2105533)) (node (lf 8389369947) (lf 141300801044554) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 1125977980355788814) (lf 3482023) (lf 3482023))) (node (node (lf 11879653513) (lf 7527055294175667142684) (lf 1107996566926999594) (lf 11879653513)) (node (lf 59929625469003) (lf 88520081686540) (lf 59929625469003) (lf 59929625469003)) (node (lf 892997) (lf 74771354255368) (lf 892997) (lf 892997)) (node (lf 3506477) (lf 3355754516) (lf 3506477) (lf 3506477)))) (node (node (node (lf 25840603766799) (lf 3309943) (lf 1107967979624415254) (lf 25840603766799)) (node (lf 34638307680295) (lf 9298140884738121613342) (lf 945864780647383110) (lf 34638307680295)) (node (lf 48933972369429) (lf 88521021210650) (lf 48933972369429) (lf 48933972369429)) (node (lf 1117027414004367540) (lf 9224479997138087886856) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 100615985488019) (lf 927853686511222860) (lf 1071941381091901466) (lf 100615985488019)) (node (lf 4094009373) (lf 9298077846437966217268) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 7248166945) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792886373586534460) (lf 945832893065232396) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664234464075638292494) (lf 7822230218754297856024) (lf 1126008766681628710) (lf 86441664234464075638292494)) (node (lf 4899512325) (lf 9372081008709192351820) (lf 4899512325) (lf 4899512325)) (node (lf 16980353181) (lf 141303216980076) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 1125977980355887118) (lf 3440913) (lf 3440913))) (node (node (lf 59926403964941) (lf 7600896313666168111132) (lf 108856349327410) (lf 59926403964941)) (node (lf 44535523139655) (lf 1125988426924900364) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389533805) (lf 9076473698983914684424) (lf 8389533805) (lf 8389533805)) (node (lf 3440961) (lf 130849266024468) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1122313) (lf 3195219) (lf 137447141310484) (lf 1122313)) (node (lf 104465417232526) (lf 9150566931048665137180) (lf 1098993765584617522) (lf 104465417232526)) (node (lf 131406606491847) (lf 88521021014036) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192090799) (lf 74770146476040) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82209907356971112272592904) (lf 3506557) (lf 9002902903167637831702) (lf 82209907356971112272592904)) (node (lf 3825655833) (lf 7822338316140471222316) (lf 9224480033421971603530) (lf 3825655833)) (node (lf 48934106587207) (lf 115459526115366) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117028513516011702) (lf 76973061865484) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 972878685320454280) (lf 6862891436130552741904) (lf 9224317877447106904090) (lf 972878685320454280)) (node (lf 8523341879) (lf 9298122883533751631926) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 10805411908) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310257855) (lf 1107962482066817036) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 270361) (lf 9298275989428408090648) (lf 1126034055449444390) (lf 270361)) (node (lf 48933166948361) (lf 17247862817) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114587295) (lf 5682227753418909384712) (lf 17114587295) (lf 17114587295)) (node (lf 3293467) (lf 1098956382189486094) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110512261243017) (lf 3539291) (lf 1126030756914511892) (lf 110512261243017)) (node (lf 11879702673) (lf 8043591150937750011934) (lf 1098987168514752580) (lf 11879702673)) (node (lf 5436416017) (lf 17247862804) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132188794928) (lf 891787497708224520) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14161240211) (lf 981891931351760920) (lf 9076870023447705403414) (lf 14161240211)) (node (lf 16711622809) (lf 8855256906177794457646) (lf 9224480056511715786868) (lf 16711622809)) (node (lf 119311441649815) (lf 17247535146) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 693631312992616460) (lf 2056315) (lf 2056315))) (node (node (lf 120407194820755) (lf 9371765723749927010320) (lf 7248101414) (lf 120407194820755)) (node (lf 516145) (lf 8855364999165921312826) (lf 516145) (lf 516145)) (node (lf 138003407855819) (lf 141304022384708) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195139) (lf 9224047654872394416142) (lf 3195139) (lf 3195139))) (node (node (lf 1324087980348211239) (lf 9297870667660967264284) (lf 135247849619498) (lf 1324087980348211239)) (node (lf 129206509478091) (lf 1125988426656464904) (lf 129206509478091) (lf 129206509478091)) (node (lf 1810593) (lf 639585918440816648) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 1107967979624251412) (lf 3424553) (lf 3424553)))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 909809593067290646) (lf 95118293082253)) (node (lf 33538661834773) (lf 8043681222930297585694) (lf 135247849947204) (lf 33538661834773)) (node (lf 185823505580115) (lf 1157536164975558678) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528305913909) (lf 945830695786921992) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650343447) (lf 963877534318641198) (lf 84666959085594) (lf 30238650343447)) (node (lf 104466222637210) (lf 9372062977818008420398) (lf 104466222637210) (lf 104466222637210)) (node (lf 1777753) (lf 141304022384682) (lf 1777753) (lf 1777753)) (node (lf 9372081034554964132026) (lf 1107962482066276364) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572230797) (lf 8043483061248158040088) (lf 115454224400422) (lf 121506572230797)) (node (lf 1450145) (lf 9298086866831360507980) (lf 1450145) (lf 1450145)) (node (lf 8389369933) (lf 115455969345569) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 945833992576647182) (lf 3178761) (lf 3178761))) (node (node (lf 1384585) (lf 7379508363183486566428) (lf 1108000964973576234) (lf 1384585)) (node (lf 51132458639373) (lf 891801246301208588) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712081577) (lf 1071931485487005704) (lf 16712081577) (lf 16712081577)) (node (lf 3227955) (lf 115454224154644) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1215997190170869775) (lf 3424633) (lf 82470620250134) (lf 1215997190170869775)) (node (lf 65424633258023) (lf 7379517376979811090472) (lf 1071965570348187718) (lf 65424633258023)) (node (lf 64327135158293) (lf 1157533966220705818) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511255) (lf 7453124193896525578252) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386017198226) (lf 1144026468625399884) (lf 909811792090791962) (lf 963870386017198226)) (node (lf 12685107373) (lf 8043618185729653817398) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 134148203626529) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606779068) (lf 1107962482066489356) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 87421577519247) (lf 9371765728147973521432) (lf 1098989367538040870) (lf 87421577519247)) (node (lf 5704818693) (lf 9372081009808703979598) (lf 5704818693) (lf 5704818693)) (node (lf 6376087583) (lf 135248588226668) (lf 6376087583) (lf 6376087583)) (node (lf 3178773) (lf 78072573886478) (lf 3178773) (lf 3178773))) (node (node (lf 103365905588364) (lf 8855274910680699322396) (lf 130849266237490) (lf 103365905588364)) (node (lf 43435743043599) (lf 141296773791758) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 693629112761401352) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 4563812372) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p35896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20466698d77041a32a23e4c7c91022079c30483b8a78f0b4c98953c588c24f0e000882310be1d1a63fc17f02852226083800100661d7c39e47b18f621d7e444875e8f771eec63f8388a78309f457353bf89920e529dec0bf00114eee28e845ea7731cd42cd85caa76f112c1d853918b6a1cd49c853b5869e16d40ca53b3827200229d8c1a502c14e2e2d6938b108d4eb62d693ad0e1d4ebe2d68713275b4e1442153ab834a04ec0b0539d834a4e729d4c36b09a94e762b5939ca74f1d4c3f38264a74b0694180832706c94e569ca8548a74719242e953a1847607fa9cfc80307114e762c785caa73713f424a4ecb85020a147654bdd97b62f741b25399987a175462053978fea0d129cac46d08de19442a65387a70e0d129c9c6470d394e46214842f0be218b29c7c64d0d354e361698258a60f1d6c4274787a60e1e1a9c5c6af10971d5443f482b91321f4a40cc89910551d663ac884b0b591d26291874887c70be41f1455f8b6210a21f1c55f0c1207e41f187d7109a20629c4c7d510d622729c3c7f3270b2294451538391161e1a9c0c8990fcd4dfe410879b90e61e6a9bec2d523454dee007800d1d211fa638b869c8f4f056c13287a711021fa29bcc64d0ba5045e0d38116831f068c0c7537787fe0e1a611c00f00223f62610cc2118460d929baccb7196a0d929b9c5d5227d4dc68a482d1226d4dbe19382dea6db003c8094b1996321e1a9b5c85f0f954da66128c2706c904760d3850502394d9e0d3811ca6cb0ffc91c476b8ed6222c407536387724d8655f8820a6bf2104448535da6ae20129add2c7101d4d6604287b526af21cc3b65355870e200c3a0880f076d4d4e2f785d2a6a31c54351439586ce0e521c7c367071d1c4e3968712a69f22643d2534d8e6618f41a2886910d61fe23a4c1310f3a1d2440983baa6972084446c873111920c64528830a693229440d52dfa5be0ee29a3c6b3268b193434f53438f6e1e2642f8788a6830d841a785f104414cfe2e385bd00124cf600c83f29653193c59448099082202299dc20b03d54ce60099337a64e000499ad2eb0f351d463a887ce8e9b1f343a5c0010e9a1d2a98ac3bb25be07aa6a1c7510f7533ae3dd838b18ff1d4440546638cc617bc39d87390e6e1cd42de85b518fe193436c86db165218ac34d869d0a120b042a483f5093a09b420b8ceb04b24c4c3ee8d430e82200c1c54ceb99ea4c64675530991161daa573cae7038d4b3e264810298ff198c2f7873b0e6a18ac1a786630bde1cdc39a835718fe0b7c36f4d4d84fe4c0c9984cc38e761ce42f285e7072e07241c381c3101221043dc4c7f87ea4c24331873b0e72142498a853f082e31fc6a68d6d259e1d044018cc2a59f1ce439b881f08be11d469d847b1b2219243394d4d8bde1cec39c873504fe18b410081c70f721d344048cc3a59e0e1a63fc73b0e72353463f827f19864cc43ee87410bce1ecc98f4cc385a2330a98ac34f0cc617bc39b87350b7a16d41ab93150a914c2633185ef26114cce968838aa62b194498a532d8e761cd4315531b89524c661c5846125a3200c58cc88b103d2afe43988108cc71cdc39a8abf0cc61b7c36c86490c9a194499685bd0b8612441a7835d051e0b04968931b26321ce439a933104fe1f8c3a688250baa2c64691533184fe096258cc47b08ba2c6433f8b1a8cc7198c55f9309a6121924996532f892619ca996cd050baa33ea995c7370e7219cc994c5c30b7a124a3bfc8890efd4c9e0a6812ea64b09fc2549312a647196432b932184ae4c4422f531790822092985c85f1045198e98593170c9219349688663263735e4970c5d71a65198e98d834f06ba0a3c284873b0e72198c3a487b725c14c7e0e481c4a63b08340f346638e721cdc3f0882304aa198c22f531b84fe364498cc5d51b014c5e55f93098e6e1cd4984531585be1b6a989c46104b24c4641288410fc54c3e10b81c6a61b364423d8d3aa6172afc39b87350ca24c2697286daa60f222c3ee4b298e721cd41ae834f0d361a74265828c95d3053400980da8cc7197c3318b2895cf1ecc3a087dd04b12b8e39d873715c62b9c2fe8ae8a60b170c2de849aa607071c96387dca60309543ee87410f66071297fc27d18d54bf65f683d51a454bee12d8256a5f3171c2de83e8a5ef098412b476591121d9297acd2b1aed4bce42f87e0a5e30ee4977c00110224bae439874295bf1a1456f4b7d8d062df2971cd4707754b7e3e68d4790822052645c3d307712afe39b87350b9a17cc97286dd1a2e16f42da85490a120d3c1b082210b9e173496f8c8b19a635dc1068abf077620543a687cd25c60b4467d4abf8e761cd41ae834f07ea0ff46a392e9072a36042648c63052a0a1455f860f15854b7e96f92eaa5db0e2c96e880ea5d7175c65f52df9a2e0d3c1b0822125be34ae2eb8d2aa5d31ce439a84c70d354b9e053808ea5bf142410692e70e821ecc39d873925be070a973c7c7101e079c1dc873b0e6e18043048ada9a2f355c2eb8d16a5ab4b546c352e586ae0d3c16f52e399a64b0c6bb52e1838a4b7e0e485e6a5bb222c40152db90e61f2296cc5cf0b9a4b5e2648472a5ab17546bb52d38c0218245c752d19ad617546b252cf872e1792966c20d25864b2e0e392c98f8e4b1e44587b2a58b0ff41c54c6598ca083462a52c3841a07aa960c20d038d) (ReplayFast.packedGroup 6 0x2c9c07980f1017a02ec53d8a25171608dc35084e50d060a8418e8c8f1ada341c092812326462d5435693c9110e0a243f6c75b0fd92cee595873b0e6a244c00447eb914a1faa595c5c306c60d7400c811e964f16f41b18357163602ec0b04b1b86c60d742e1811a962f22143cbc84d0f2d056e17d815a85973414656835d069e31a414682ca96232be442147798f26220442347578eae1de257cc8a50f55196e39b87351af21ce45cc865b170d279608989e502b52aa634687dd14cf222c4384a498e721cdc2e8867294271ce439b87350c8e1a6c34e8675093a09b412d89f188ba4c4412a48ff8e721cd447f49978e721cd434e494d8e721cd41ae834f051a0a3c32388ff89a21a6a3d3c1df037119ee39d87370e6a19ec3d38b968feb33ec6c0835d069e27c23f3cd3b07a635623eac7390e6e1cd45cc868317191f4e2d686b11096211a3d3c601157119ee39d87350cf51dd668392ff196119ee2fe8609156d168639d87390b8e170c1d885e4859709f411b42638eb61df20bbc659018a310a039ca810e721cec03985e482eb1ce439b85c30b7a19d433d864b092501ce039804b0e6a1cdc5bb873b16e205dc00f803d129a068411c8441014a1dd43a987d302ea2be40d58aa90bfe0be40fc41758e6a05dc01f8997007a253439c8b750e6e2ddc32c817482ef1cd439c8b750e6e2ddc1ae835702ee194c32c826b15f105de039801d00961ce439a8b750e6e2ddc2e1836306ba098c4a68177142601c42b182fb03562be415382cb018a2922165c19d0f4d05de2e3836106c602dc03a807300961cd439b8b770e762dc439585c30b7a0d741ab805f155208cc2ff82f9173e2eec0fc87d10faa1d743ab87ab113a047c61f81610dee265c08381210b42318c0bb817f14cd098e039801d012a098c0d5806c84c71cd42e1836306ba2be452481758e721cd45ba82a70e6e2ddc17a873b16e208e40d08073003a1cac2de836306ae13cc0ba80c5142605843fa87530fce225c13182cb0eab0d143fb875510fe1ac2165c7350e6e2ddc39588ff14ce04d409b8b3b16da0b2c2ab86f291ff1cd447f831727662cea3fac7390e6a2dd4153872b0f2321f435841758e721cd45ba84f3054e1cdc5bb82f50e762dc42208239034201cc025872b0b6a0d8c1a782650fce1d4c3ba87910fea0284087834500ea03740ba819714cd2a562e3836306c200f405c40738e6a16f41b18357150201cc0b28a1295031cec39c85e69493047c4cb40738e6a292457c873716ee1cec5b885c706c60d840d581af03be2aa405c80731299292639c873516ea1cdc5bb835d069e096c32c8a491af219d467d86471b0227c64f88ca894931cd439b8b770e7617dc5b849f1851e09fc11b49e58f4a22643c848698eae21a2039c14b03da17fc026807317d924fe39d87390bce00fc2f248e9819a031c4f247c58e761ce40d585ec8c771d6c3e24237846e10f639d87390bc908de39a873b164e1cdc596843d162217f411b8b1b06f2348a11bc237003e170c2e383b10e6a1cec5938737165a10f458885fd0b7a0d8c1ae8c3f023e124c4bf810718c602f426480fe887b10f431d8d7911d21cd439c8737163619cc3258d651a4611f461f48e9887a18ec6bc8237003e1cd447485c70b8616f41b1835d276e0fa461f811f092625fc32581070ba6318c1df93be8c771cd439c8b2b0e6e2cb42e185bd0ca6195c24d8b1a887b08dc00f87350e762c9c39b8b2d0b8e170c2de85ff162e2a549e9893f07e6012c03389f114922c6c540863b08792a0611b801f0e6a1ce459585c306c60d7427993d4887b1cdc39a8b2d05f6158c39d8b27088208e40d0873916561cac1b1843c94931cdc39a8b2d05f6158c39d8b27088208e40d0873916561cac1b1865709d610f6358887d10fe1d4c3aa87a50eee211c0ac80a10b5a04840b88075276a292211bc7350e722cac39d8b270e6e2cb447485c70b8616f421e85ff0bfa2a545888b17046e0fcc025806100ce24fc4f881a10472158c17d8a810eea1d4c3d2815902b64f6c24984e509e62c844bf8465267e4f8a58bc7350e722cac2e1836306ba0ab49f293d4846f1cd439c8b2b16361cdc59686570e762c9c21e85ff152a08dc5de93cf0cf508de39a873916562c6c2758737165a195c39586b110fe1d543bb873b164e10f42fe8b110bfe2a542e385bd046e0fcc540c04b00c224fc0d093de887b1cd439c8b2b0e762c9c39b8b2d0e562eec1d58237087a219c3aa887f27ca2a0458d865709d61ac2540c7350e722cac5dd93e507561cec5938237087a219c3aa87bf162e13cc4bf803f03aa2a029f2c2ab055a2a0401f897e962f2eec1d587350e762c9c11b843d10ce1d5443f873916561cac2e185bd0d6218ee329849a887b1cd439d8b270e56171c2de85b50c7e18ec21e8437088218345888b17127e0fcc053842e846f08dc11c8a81007a24fa9f1c5c306c60d7408f53db82421cd439c8b2b0e762c9c39b8b2d0e56171c2e185bd06c60d5c24d81610ca627c435893db029a21fc2ff85fd0eaa2a54588877707e6018449f93e184724f7e22080a4a7bb08e4220863ea7b70bec2b186b10dee4f6643e93d79132225a9eac11f12fd4f4e2e3836306c2018405c47998eb61e629e8c2370c7d4f3e0d585e6a79b1b1464953cb8b7a0d8c1ab8164a7930d5c1a7866305c5)) (q (ReplayFast.packedGroup 6 0x31c5d4465b806a1cdc39a89150b8616f43bd800900ca018c24d865b15711dee39b87350ef62d6c2e3836106c619ec05b894f000600d439b8735122a0d8c2e185bd0b6a0d741ab811f02c2268423280bf027600a424a84d517262ee45c3845917191dee33d8b3a8ebb00d439b8735122a0d8c2e185bd06ba0d5c08f81611342002405f939b04d62e1c0668afc8cf71cd439b867b03be2a2233dc1c91501196e39a873716ee00d407786010cb508ce0638232887b00d439b87350b8616f4242823389362e1a0adc84d0ef500f611c8441014100d639c873b006a056c21e803d0466168454a85e68b43077c0204233927e00d201ec0350e6e1cd401e893f134100f60258035003e194c39b87350e722e64077872b033e0ab427986b110fe22043bb803d27c2253a01ec739006a10f439d803d0bcd056e00d80358ca61cdc39a873917321cac1b185c70b860d7408f89a1087a056c06e8927076200d400e87350e6e268448a83630b8616f41ab846502c2289c0638b870926058e05e800882b710f439b87350e722e64329836306ba170c08f89a1055a1cac27986b110fe220443385a11502056c1c68b7f01de10dc0ba87370e6a245439585c70b8616f42da835d069e06ac1468ab90c6208cc26b863f0c7a192c33d86130ba62ddc570934107d1056e39a873706c60d742e1811f13421ce40ad86470d35056e39b873506ba0d3c1488793165902d62b1815b11d21bda01ac98b02c60d9c39a85c70b7a0d8c1b0835702ca1d7405d87c100e6244c3d980b5017205fc00487350f6600d43ea84c901f9244e48980728ebb16f44c5835706c605943ae87c106c60d5c2de816500e619ec5f687d58cf6359461f87350b8616f42498d2308fa28640298aae8ebb262c0b185b506c60d3c05f87c100e619ec5f68d2307aa355c2a081430eba065a3c9c7370e6a1f543c98b8c93170d841ab81fe928b191c50984750ce5249e0cf82ad09e6043c58b86b091d3227c3d4c84d0f51206e32385d2836306c40ba479381c631aa0b1d2e502c51d063a08a23140a04a44e04741932e29740928b50880b0d9c2e941638b7a0d5c1b1816306ce1ce439b85c70b6a0d8420287410a96192c33a867308ce002400d81b10f8202e44934741880a16f41ab836302c60d9c39c87370e6a171c2da83610c921b6c2f986730a920fbc0ff846308ce249c1c98009006e02e2202c4050e6e1cd432486dc880b16f41ab836302c61cd42e38361139e1ebc5a88405016a4ed44a28a5d024a2f3c02681ff0f25101639a87af16a216f41ab836302c6273c2e185b506ba0d3c2028c930eba320c28e8c87133a046c0c98c4f1316297406f80e1046e1d045a4475d86ce171c2de88e8880b01d439a873716b20bec2b18b510ca60e0c077872b0b6a0d8c1a7812514ba064c4ce89e51ae21bcc28f8517112a35743ae841910362d0c21b840493cb14845f4814d187526761b380bd0c964b5a3d7c99d0f5e0b5416b8cb6939f1cdc39a8a2714462814362899d0f5f337c1688d0a8eb71d6c3d7499d98ea324c1698c788f271cdc39a8ab914662ad43c98a9a924f01cc33d8926932f049c0918a7892730b5c0f449278e6a0d841ab8bed03fe1ece3d9892700a624e23d9c04f00a2273a077c73b0e6a16f41b1835701de1ecc0b28a24922719ec5f648e988320fcc1e2489786ae0d3c17047f785f6158c37993d90d591f2623184928f83171c2de83f28f6703bc2e385bd07e601cc3e0807301de0d841ab87b317d91f06077873b0e6a0d841ab805303fe2ada3d9c1ff0cf51e960cf8563018a056a3c9c12527991e460e787950eab21ac3e04753833e27923a0c4c7052118c639c87352725119605d8008859722043c940f78fee0d12078c5bd06c60d5c099816081df1cec39a89130e722e5400e80f1001202ec0778a7b01ee03e411b8b8b0d421a0c6478cb11a0e198c9e48d9705aa2d52077c7350e7603c400e8913001203bc4ce82cb0ca61ce45ca82ad09e61cac23287530f21119639b87350e762e5c1ab80f1003a244c00480bb0b7a0d8c0b08a2505f6158c077899d0596194c05e819f00961cac2da87a5112e056437981250d7e152c5c842cb8e6e1cd439d8b970e722e542e185bd06c60d741ab80bd017609ac24a816115f62e144748659188503c600e87350e7603bc4ce891306ba0d5c3188009059609ac39d87390e6e1cd42e185b506ba0d3c078828d0ce608dc0718b8b08ca265c26b42cb8e761ce439b873515f61d0439b87350e762e5c39c8b950cb20b2a3a0c67501e31cec39a85c30b6a0d741a786470c960a5426b80f08c6318c43a0474587561792318cc510e761cd462a874518021d5456e8c65084618c23aacc5118aa1d1460087350e760d841a78221084618ac9a08c5f18c6171c2de8c5b07d20f4c03947458e761cd41b0834f00ea082c10f8adc8e831d541a78361044231541008c5118ba1cec39a8737172e1ce42f38cc303920fd40e1862b0f661ed49a085ef0e821d146318c5f18de1f1c3e486c503d51d5662887350e721cec5ca80ef133a0ab4279819f0e6e2e5c3958add18aa319410482030c5a17bc6318c6f0dce1bac3aa4b6d8e761cd42e393910c612cee2e185c707612c9e0cf8113014a2c6e3c988810eed03c65c580e3046d03be58d8b3b01ba1cec39a8737172e1ce45ca872b01de) (q (ReplayFast.packedGroup 6 0x21043c5478390821e0a3b4c8410ed12076435881c908f22044234833910220ca416c8811059212644c88489077226441d47ef91321fba41cc8a510711e7642f879c8f03217c3c0476790e61d9a3b0c88b0ec1176e42b85da909f21542ed484990a2176a423c8530bb516b642785ac908b21242d64843908e16b23fdc8450b591fe642185ac868b1fec1a2473d8ff20d12000c73d00011d3e3a780008e7f1cfc00045258e5e15f436085570a4905e60cd817881470684051417d833605f23bec7370ef903c60d380f0815b006c056403d834200f25bac73327b902e60d480b8816f06a405b43c786d20f1a0cbc1a3032d064e0d181928c8b1cec322446f86d611ba236c36b08d911ae1b5846a87270d9c1c9439186ce0e42238c36b08e111ce1b5847287870da41e143cb86d20f2a08fc1a7023d04660d381188237069c08d43c586d20f121e4c36907911c0639b87008e531cd439446bd8e721af2451c0bd25b106460d18190832b068c0ca47278e6a1c9a392c7350e491c8e39a87228dff1cdc37f46fd8e6e1bf23dfc8810f7d21c612c87e103d11ff61a285ad260e1ff2412c7030a12144c37187110582228c0f488a503ea1fce3f983449047118440f8823104a222c42f884110e2204c3f1868d0d160eec12a85870e220a9c9c34b71868a1ffc3fe4b6984b207ac3f0d36b0fc12d7e0bf808c96bb108c1ca4b5b814e01b25acc0bb15191a0e1dd8431a6c21182215c217042244e2113c4310b6610aa111c2230696089a11bc2370c261a0a5aac64b0ba52d0e5a18caa8fb322943ec4aaf8ca2174a11bc2370e721cd455748158da24d7c40a47478e8e00025a8c00b00112d261609312968733f413f8d88967f025c0414b3b80321192596d2dd0fb92cae290845e964b09b424e8a048ee31fc43b8476f90821dba58bc4af07152c562908460846f1ce439a8b1516fa08da58ac67f0d0a2c523a1c74300012c4e24e826d0d412b4e2a083ca9007200c44587dd266121d642f8874911f217c4474aaf955e2dea568c73b0e6e2b442ff8ad2962316f42da854d017e151a57ec0eb019209524e0c9c113421cdc11b89c10d862c9257dc73b0e6e03bc5c786c3169520f628484608a4b1494387883d109a22b242ec87310b92be628e8ae1a5de0eea56fc03515bb17dc0774adb8e0a1b4256bc52307752b562ea8d6a95832cac9e54ab98e0a21cc42e861a956f071c55ac74b0f712abe589868116f12a7639d873917121a0458e4a9b800207ac96d8742944f12ac53d4775944e31443ba828119292a56368934b08c12a3e05d817f02052a360bf81489513184c39d8735167e18445a147cf8f9e1b443f8889294fb127453dc38b14f30004401888b0e7d2976445939e946721044128460944f1dd413f828518ad289656586c315b51ece382861a8d071ce439a87b30d061a0433f8abc8d071cd439c87b3046e1a0c56b4a2382fe024a42dc88b10b528661fa83ba940b33ac0e349e5994209fc67a49cf893a0e2a4e4cca91b0209fc67d49c18e6e08dc57f86c11605268636386c50069265e39b807316721b0459a498b951e183c54649339392013c499493b8e6a2ab42e383b30b7a0fbc39d8a9d15562a34308893a929f0f6c0fb8614929309b40e3493f97e207dc6bb493b97e20f6c6bb492795321b0c559491597f60f6c6c24615a5be07a2309c6150c2603ba489c93b129201f449648e980f201ec51c487f96d62da42ff8aa290cf01cc39d873716ba183c54e85ff16bd20360b4876d810a0004975876c8ccf199c2e947d58e664f423e0c619076e351c43047bb8b2e134a3d9cac115be2b523d5c27f05a6071c3c9d2c903c91df618786fe8ef7112c2b385ca8c7b1ccc31e47798e6e0ae433686bc82cb06940b2475d848a07fa21ec2fb0de90d8e57c8894846713dc2ca84450b9505ee0cd843300fa16b4588817c82c3000499a812a82770ab427985ad0ef2043a078c4fb023502b605681d7008900d63bd801d046601d439b8735122a03bc1b185bd06ae00d400f80a70012253c21e81a1047211040518a270ee605849d980f1027622940908b5914fa2e4c3d583170afe05ea01ac03506ba0d5c39a87370b8616f424d8b870e722e643ae87350e6e0d8c1ae85c3023e268401a85bd09362e1c00e891506ae2ef462180c7020e289c634846502c11dee39b87352796289c21ec0350e6e1cd42e185bd06ba0d5c24d8b870ef6034421e477b8e6e1cd401a85c30b7a126c5c3873917320d741ab875d18851d163dd81c48cb70aac0ea42338cb61cdc39a87390e760d8c2e383610466253c3a280b68467196c11983ab0466006c04a867b83be0112119c0350e6e1cd439c8b990b8616f41ae83570cf600741198c4309362e1c3aec65f087b09ac57e43a18c9e4ba2119c7370e6a012c1d08b5b06c60d742e1811f134200d42de875d04650e8639a873706c60d742e1811f134200d439c8b9901de00a41d08bbd087a2ea233dc7350e6e0d8c1ae85c3023e268401a85bd06ae05943be82338466289a32dc65b0e6a1cdc2e3836106c619ec05b894f0b7a0d5c0b2877b144d1df65e48ba9012e2ffa32dc7370e6a196c51385c706c20d8c33d80b70ef6253a1d0c4f3088208e40d08029014a0e843be87ff10191dee39a873706c60d742e1811f134200d42e385bd0762126c5ad8b870052) (ReplayFast.packedGroup 6 0x31bc91f8d0d1a22456c9d1820b000a3de442690fd0a3e2e4ca1283b907ea0f6c1eb83cf1de64b9c2538e3f1082209c5f69010894f12842538cf497274ffc8fb484d9ef217bc9d1864922b619f48fb827f109a4ecc5c9942987ea18cc5118719052613744734b938bde4e8c0028d131a1e0edc1dd83db0a123bcc127d40b03b2190c05481fb049d21368ad91f704fe04847bc85ef2746001c00286491a26343c33e849d095a4224511817f151e104c07e82b3051e0d2c16e940b109a0504409939d25e61aec2808b9304a9509e8a4828120b550962eb83bb0a3e43f2a11c16701d9508637785570ff92bf64078813102e4e0c9798afd0e9d507e0f681b6a81b12a41c44c6f98de5034a0ec5d724a5503641292e58bae31d62ea925498df080435f867d25ca505c10585d71f0231d40568e47283a31bc1db8b8507ea44141c8839514460e9ca06541d902e506e5f69018815b0eac9fd80ad0c8a5066223839098eb505c1b3867d07b63bec00e800918ea31bca0c8e47283644145c48b87074e0fd41ca80f98126166407c84d6a83700744359019281e4242a0cc01d03be0eac63c4c7586ce0f6c77d801d101e204c53392f3261631d4256909108ca47fc9ff910498eb21041e98c752209505e2eb9162a5cb080433e8825282a082c2eb85d51f06480421192e504fe0e54883849d0a3e0b449895415904a504e2eb94118baa45929c3d3870e21503e1428c54a5cb17bc2118a2307224b941ca540d8126166426b540b98ca50260ee940784ce06e29f9c4ad27e550163e687e31659500e1ed83d31d9a500600e8008a7ff205c3a8881325e62cb29fec1f700b14fee0ef83ab0bd14fe61cb849d07254fde9778a7927b51b7e36f88168c030edc3008618a7eb127462a53f3850231529f8c39527df127434647c18f8217e4303861903ce1d4443153db87fa4b149ed83baa7d713249df8393088a4faa9f6c0110e854fae1c993cd074e4f4a9f4d2f30e8d4f9e1689104a7cb0c2438042b5856a1af29f1c40f1b130e8c1c844ef83d20aae3f08256852f071c0e282090d1a1a2c277871105563622149c29706920a4a9f0c2d126614b5e96381c704024b5a9efc65107460e9c9e993cd08e2130c24785caa7bb0e6c3fe53db8a1212749e653d9a7b64f6470053dba7b64b9c75f82d11dc54f6e7a082d11ed14f661688e30a7ab0a1413f907aa7a714b429b85caa7a3457c1058f7ca79b1944239415d82ba05029e5c00f0e8d4f2612d8254a76f4b74962444d889a19123b4c0bb111611940bf81430f9a002c0a5876900b54ed62238644a767203c4098a6725e64c2c5cacb950d154e7e1dd939ba6c2117a9c9d10708fe3f229c8c143034a057c2e5536b88fe11725c3c51f170d4d7e3b787cca6831af42f3533fa78611723e0c3b70f82205c2fd86df8ea2079a36ec6df0b9a1b7299aca2316b205fc29e808b0892109a983c285038d4bfe9c180eca5db09fc5b4443188620ee2975c7ad06894ba60b38092a5cb18cc27b871909ad4b7e2848b58a5b309fc12c87dd25af4b745338b91071513ae13f83890e8a201c979930b10ea095422e84610d1a1a2c15185130e2213ac6c4c6b1109622a26acc27f038d355e10581c69a4b4b2c0f34283850609d43fe484da1fa3de48448b59109a288a67ac409103b20744224b958d4a2e52661c2c116b132ae28f90ca99431b8c37081470e6a06942bb85ca991f004c3a54c838416079a63cc0a7008931d61ed83d707a60f3c77d8d251a52214c848901908ba11848ff84770a260a043fc868d04b24e1418c871098df1274256839507ea0eec1db851f07b60f4c8828efb10a64242635c1c9036d31a691f87ff1f0531965d48bbc98bf1d2c10087cd03cd317697683b698af0e24968845c98ab041c0078c5181d61e243a34c4f8e961f8c12a4c018e9e2ffe40b83b697db003c3a74bcf82fe022a5d4c2db17512ef632485ef0dc61b8438d86fb06c92ee612a80cd08b902de22780b697530b741b2430f8aee0c3c0b24b9f90fa4f5c37941b384b606ca5ccc00f0e952e5e04b8058972b117412a84751727096c33b4b9187ea1a343818632971f0eec5c6c49d17170fd41ca4b898a3e0e441c983f5093a2e1e1dd936110812e1628f936310812dfe3b487cc96fb11fc13089f096f708040f34b79812e00343a1876700b12dde1688870965b0b4454ec25703d2297612d88a583da06ea412c5ef04f70d9c9d142738d7e1a2c343827b04e620920bdc32102f522663ac88ac9117288c5ac8201058207aa429c36710a52206596838890e7297439f478781a6032c12a878701d521ae1b3846490bf0f6c1db48578a3e0b441dd885584b21f9440b4853803a1192428c633109b142450c48418a3e11823ffc3ff07151fde39787f68277067c09d40b5833a02d23f8ca9d01dd10f6397843c8d631cc435846af8e621aba355c7310d5505660ce815882af06740ab470f8e5a1c3a388c72d0e211c2e396870a8e1b1cb4386409d8342027204fc1a1013d1ab639886ac814b068405240a18342028231fc7330c7d044e0cf8112821f067c087410d833e0432088c19f02211bce39786f28def1cbc37b46f18e5e1bc237ac72f0de91f6e3ff87da8f5b21343d6474f8fe21d3a3f2c7f10fc91e863f887a08f1b1fc43c647858fe21e123b1c7f10ec51e7e420879e8f17)))) (q (q (ReplayFast.packedGroup 6 0x83407c915b09520ff462e85d722b60ff42548b87219645249a98f4b0c1a0ecc303838b100a201c96d930b03d21174160933520b6509c7ec878714f503e606993530bae08347a582010c1a19f41b393dd19560fd41ca8391093a0e9c07c8b852196288c049818509ad03e67a580f928054f76069820d0bae4d4c7a5860d015a383c40b8bed1fb14f6604a8058a6b7119482d8fd9284e4d6a655c3b70fc200746558c8710a64f64707905b27e63f62655c5d719560eea9ecc5d722914f261fe83b6a77b083497653b3841a0ff43e0539d836e06e40f6825b09dd4bb616892eca6e3166c213535b895a31529a9c401265b08443e052e5820603ec27d811ea5af1bcc650d3d7272d2fa613693c881a72fa4069800b0006007400d85d71df607dc1ed9163194247fa698c2c11a25328613f8ca1000221c440b876505820b441dc805b220a0a5e284814b028d034e5f480d3052d344e3a681e89a1b004c0a6805b0ece1d0a67ad35b076d3286a0d8e46990f077c1d593fb036e0e4412393b481a72fa406985d722c60f5c642c2c5220931c61058ae698df4bcc9e54c6b83ee004c6074c698372178c33b4be981a62e46328836b26a529262a180bf279920f614082588f8b07b46354687914a07a2321c3f5277d0f5e1b593bc84eb1d1c3ce812c83e3064c04940d383e250740f880d304ea175c9728d1b1a32190c3dc87b50f6e351c96d92f303ce07ac0f681f70c0e0b041eb83b903ba07649d94643838e09fc8fd43d7836e06d41eb825b1a210a0e13f81c084eb07c413a42738dc61b6c2b493e4840b2fa45f2836483eb321c642836483e3034c0f89417040a002c00e85d703e908162eb82050392077c72381c3258e292480c42059a1a47fa0facc6f1df507c606985ef040a20f42eb85d503e200149d1937083e317542eb84a9070617bc32181c903be07740ec81c30f721ed44048d47262e4b6ca06838b1082079c0f5843507ea0fec0f881f50c0e0b0499683b90a12142c1398c69220e34c46968e4916b20e6c849828318aa406a139c6bf0c9209cc6718bbc8c8712a42f781b7037207b418281e70f8e4b7453392d7281a1ffc1c5827f072e0fd43e285eb0bd21a9415c86430d0e1c0c3198f6919c608741b24a49801e1cfa426c6490ce21b8241ec2050952034c2eb85d5149221340ef81dd03b2326464e8e0f22ca2e440f681e70f9a4c5c42090cb107a502a5c8cc9d0376096c7ec9149001e1d1c3a592f326161f34596825705822e42524c5ef0016001400e93a319e921362ea85d709520e0c0db81ed03ce1f1c96e87ff109a45940db823b0bde4e8c8a481b904ce06dc0f681e70f964bcc3e6931704b6117412b846108ea0b042848a4919322ef25c8c5ef0c924e8c00384610a121b8c5de87190b9217146508c70840b17bc0698b91040a175c2ea8d131a1e48fc9d18005273a07240ee81d903861ee43da8d4725b6079c0f5860705820ee49d9c50917794e7668691f6840b20942eb85d5240209fc9b881c1840a07240e05371801600746378efca5b3072410241b3839206ca688c27f04a907060e087b50f6e4b6c97981e714ba0952686c27f040933d66058c6f83ee303e3a681e69817175477e4b9389a603f25c8d4150bae456a5b6c3db07a63b8a55fc261189d20a623d8fe48fc30f6c1e98ecc840b06e40db825b03da09543f081e681a731bc06982052839208e257940e89d70adc280811a89d3091c32242058402081413a85d70baa4f4492a91fb0bde4e8c0028d191a3609fc162910109d24b5c3ee880f279206e40e481d9038a502c3db850910ea2e441dd44e98bde4e8c00380051a32346c33e849d095e42345478a2302fe0fd420980fd05660a3c1a582dd28160504284939d0776045440b8e4317da40521ebc01d1dcd0f3e12d81b8858b09fc9f082d10fba21c496381ed18d6071213ac5d722bd08162eb923881a731bc0698205282e082413a82978bae47fa13ac4a90d7e09fc2eb85d524c613ac3248275103e1cfc005827284eb4b749638a6707160fec14b427384fe12a422e846108ea144c139825b04aa1f749638a67052d09ce0dc867703921a940e2868b049f21d43db42058bae48f2069cc6f04021afc2f785d70baa0f3c2548205109a082410180d3049e12a42eb8ce519c243bc4208b87170a207c41083f507f60fdc1ed83d70c0e4b7496b92db03d20e2413a82c527ba4f62127c6bf0bde175c2ea83cf040231bc2548205109a082406982030cfa208c90093a3000e093c136828504e641ea127c5ef274619f496b880f285217bc9d1800519ce338c1db83bb07b614241278ee281a712a413f84eb25ae1f7440f873f04aa1174230800b04b6034c2a984e90a2606e424581c9105207149c287b70e2221d43464823895217bc35f8b6d181e302c6068f831ed24e8c13f92d9000a4b5c16187dd10460954284825b281607640dc484d8baa175c7a59165109a432c4208b851042181c96d937103d121362f793a3000e192433e9149109a4ecca1485ef2746001464e8c99076e0eec1ed8509049e3b32426c67d04da509c139ca2302fe2a3c21280fb09f6134a102c4a90bde080403a820b07fe08143ff8b6d1936326464b9165170e201440386492746432c96d8abf10ea00141dd91490a1209cca0586a503b2129e32185e6879f17542eb82010bde) (ReplayFast.packedGroup 6 0x12b44f641778b8616f424a8d930cae19644f0415781ba170c1ae811b0ac603742da834f0326048447f86311a2e1cec39c85c70b7a2a8c1f781770cae1bcc44f87a902ae056406380d107b6264c4ba85ff279e25ba0bbcaa30b8e16f41f78d170b86222c0ba92fd09362bd40bb89909617196457a488b81ba16d41a781931546171c2de83ef0e761ce458593cf11152c2e318942706ce1cec39c8bfb027a04fc004488b8e761ce409f8d1711fe0f6c06e85b5069e064c318942706ce170c1b0835d06ae00241eb81b7027a35c41358d0b128a135c6cb84ad111504fe0d785e6827b1cdc39a813f027a1b72551c563029603742da834f03260484318804b02b21ea444f86f30ca6195c32c863125f22a8c00e8ab3a84e2ac61b38008954703742da834f0326065c39b87350b8616f41ae8357000604fc09e80bf00d61b741358495014e31344bb81071781272656f88fe8fef0ab427987f691ff23fc3188d85284e2a8c6b28cd3272a1cdc39a8ca91022198c2a186dd19f62724556c2c116d12a8e22b86311b0a1ce439b85c30b7a2a8c6bc8649265d2a8e47f8d81154612b4631942711fe36043188d851a2e1ce42e385bd06ba0d3c654828f13921fd4331867f10a60fbc97e8b0c954733ec47f89c916fa30fa47fc6311b0a509c39c873506ba0d3c32688ff15270a3434e49e59af2176469149c18bae34ea039d35f00e521fe39d873710fe2a8c55985fd156121fe0f6873b0e6e4b4c43f4631964618c44cbc5d70fcf175469946319646509c2de873b0e72179c35f85b506ae0d3c3f38175035e0b8431883d70a99253697e8b0b161e17fc5494631929a18c44ce8aac8fcf509c4a686310b8e16f41f486bf1a2e1cdc2da85470fce147468d8d6d00e627943608b0e8fcf509c4a686310b8e16f41f48d171692265c4e083d30fce327413f8ce696931afc44b4b238d7e509c68b87390b7a16d45dd85471aca14745c08cfb129a25146c089c90fea2c8c4e0867f16912e0668b8d650a3a16f435f85b50a8e348c39b87350b8635e4248847b17062e04361889716892eeea13873b0e7217941d58bbb0742348c00885d91af205d412d8cfb1392313a4a2c7390e6e251268dcd6507a6346a304c88d25b607a430486cea8530b5c0f554278e761ce42e385c30bce17940ef83b0a84b1274a0ec26d0e89506e25782850e895056268828ea81f171c2de806507dd502e5a781231441500e1698b68a7ff132423953e58a460b5c98a4cbf9aba36125b5ccbf06ba0d5c1b0834f26d2334c39d87370b8616f4665849308fa2a7c5b2cb670bfe2d924cbc73700e62dac361899690ff1cec39b887ea5fb0d841ae8357069e4bf41ed8bdd07a64bf2309c5c70b6a0d841a7842d044a184a5adc01916b54f7628f845ea6bf03bc2fe803499ab1c1454a4ad18a820f22548d35f010924fe5298a4101c6258a49dca891521219e2e385bd06c20d5c0ff83ef12762b444338bf104222f52433c3db03ee219c66a493586c20d5c0ff840119aa24fc49a807b15154f5637787fca6ab0ffc9aa53958e761cd42f7862b0e761cd41b0834f084617bc10f862c9abb35741e98d3ea6b71c146c35335a69e0562971c00d0e992b165628d1b08fe30c265bc5bd0b6a118c2a34a138e721cdc323867308ea332c5098cb6879f07241e746df8dbe0eda550caa119a948e639d873506c20d3c110821f083a18aa655c16901091f3e3e781ea98df085c0e14c699a8e0ee2512c73b0e6e289256cc73715f6184456c8ac8806f00dc05c4c3ba7ae1fea02ec14100ba022a56cc61115b12e5697187cc95fb34fc3828d3a95b31b0c56c4acb958a35ac23e8c42958b11ec2428c3a95232b1439d873515222b3a556c77513812aae6b687051ae12a8666f870519b52a463078aca94f314742184a33956a0712309c73b0e6a184a4c5c00d0e9522ae43488aa8c27184c4c58a908c27184c39d873515561844556494b85a621c2445c04b0b8e2a84026894b03be02e21a1c1a1108a210c3ab82cb01460d0c08948058b7216c428084fb27291da62b2854c807f00fc15d811e8c0f13f427a838e8bf719442a180bf08e1061653c838681f30e5c2f440ad81a618342eb935301f2457c7be820d0f820ff491c80ad1c8647ec80a827f001e2ada07cc0d326a617542eb860d01f21f041fe818522b63de491f85fb21fa4bb48fb45fb8c92456c1d991f704fe28cc5b482c10cfa12742569089017605fc99a8a8f01fa0cbc159828e830b034c07c87c107ea17542eb8395072212741d58607030a2e142fd8e01220e19243b48827100a3afc0fb800d181d201600e845d08ea31a412d90ef1f9231bc688476997da3f222fdc0d301f21f041fa8395093a0e441d58607030a0e9c1d193530baa175c30683b30cfa20141dc850915fa1da40fb85fb172a1ed496d888b09ae16bc2cc83e90126023411f864527aa0a4c585476986ce19f40f387c7258e2e54025876909ae1664049808d18bb08fc05c4b95838e09fc1428ee310a641ea57ecf830c923da4519c27f038e1ee43db931725e621d45ca48058bae203c40b92c70ea2079c0fb880517da071c13f8ffe900b369c6eb88531bda4f5457e8e308c0f0d9c06987c10bae383c0c28b8521963f6430381f71d9a00749ad460783ce2e643e641858c0e0ed40f38a330f9903e606985d70402)) (q (ReplayFast.packedGroup 6 0x2daa099c8ff0e761cdc0998aa6852320e447f8073284e345c39d8bd505420a449ca8bf085430d3c1b0835d06ae081439d87370b8616f45ee8bc9092611f45b2429185422a9209ec1f703cd018e559813d00c623fc2eb8c5a827b1cdc39a85bd0b6a0d5c1a780bd017604f2031d4270e764fec06e8063052223fc68b83d30b860d749b382e5176a041c14888ff1a2e0f4c61842f98b160c949d642e58e761ce439b899b0bfa267a148c5c70b7a0fa414842a18c1e184436f429180c61cec39c8b6f11fe1cdc2fb8b7283634f2c3c480e682b3509c9ca85c706c20d3c00e801b0172184c09bc2210115018e4e480dd0c62171c2e185bd0b6a0d741a7813700c60fa499586470c92135c1488d97197e0562031c063026e06c432687350e721a6c24e869d04da23fc68b82a107a6346c6738d3316fa30c2150c13711fe4b842de85c30922171c1f4873706ba0d5c1358ac516162d9a0d8c6310e6e171c2e185bd06ba0d5c6c98d7107d2124469f8cbf08f62d9c32c826b15e9018e1a7835d01ba0a4409b80631392345c47f85c70b7a0fa40d883d30fcd06c62de85c3092203742da84d702b235b49868a6316c2039458341598cfe1a045844137869e0d7406e942707420a4409b88ff1a2e1cec39b85c70b7a1dd40ac83e9003a06c44a6415981ba509c1d08775069e0d74148813711fe345c2e385bd06ae09ac00e930507de059497e8b0715c627ac32f80d1188504e600185c30b7a126c237413780c6272406e94270e721cdc09b87af156605641d088670ca204e4331846708d219cc1ae835704d60d3c148836119621dd464a8cad184219fc44a415981ba272403181370f5e345c47f87390e6a0d741a7889702421fc405681590c9a2a4a0acc5c306ba037408d89c900c604dc17287af009618c439b85b5069e135c17c82911742341c62284e5063e0a8431b863902b2266406f8a708c7326dc06f895c82b323fc318873b0e560bec2b181590f461ea49c283450e1e1c342c5863914dd18de18f858301ca038c387896b12a2229c17d856326691396172804b026e018c4e486310e6e1fdc27285830e1618dc52380e112f91c2e4d580e112a518de47f86310e761cac17d856302b21e8c9a793850ff61c3c38583250c6e29123fbcb1f13da25ec5be87f68fe3170c1ae88ff0e6e16d41a78c27126a135c1488cdb0cfe1fc249ac34f06ae0d741b0937519961ce439a864d14261a7434d8cd9122b09b424e8b7c912f03744e48063026e24543d7c6310e721cd466f8ab3112e2c440a28c930f5e35c449a8945162618c46b88d17284e251424e839507ea215c68549459a2e23fc3188d5d170924d63188d711a2e509c2e185b509ae365c1ca867f07ea2e1a3d7c8970c62509c1d08d970d02509c1d0863119be23fc39d873706ba0d3c05f87af0522342c5818b010bfe21c244ac26115c91fc63408b1f0bee1fc2445ca0f14ca048c59a42e5826e2acc031888b1622225c0a282e491170d841ab81ff06ba2254324888a912b04dc2de8ab300c622541b0835703fe1ce439b85c306ba06ec997826a922b0d5c2de87370e6a16d41a7813c912b1944433813906c20d5c0ff87390e6e0d742338673111709ac0dd41398e6e1cd41ab834f0271219e05f85430285184e1b0835703fe23fc2e385b5069e10b41128867178a305c30981f7180d219e2e385bd07de23fc68b893510cd21fe54b89cb024628ba41cd2fd1a2d0be668b88ff1ada02b466542e58c622fec68b89150b7a16d42a68c930b8e0fbc47f836106ae0d3c0ff8cdf05ca21fc0fb815702522a5a0abc9a51462049c516413d8a9204e616f86dc826f04d4a1383670e6e1cd409b86dd001216f41ab8139276104dea1383670b7a0d5c9d58008826b23fc3188176826717dc552406381ba509c1b387370e6a16d41a7819300c604f40998135026e1b7400486310e6e16f41ab940f158232fc4ca8165189a041c00c8bc0827f029c021413d82ae018c06e85b5069e064c31887370b8e170c2de835d07d204fc55980bf027a046c6268493197e26540638b6682ef175c69f413f8b860d7406e811b0b8e16f41f480630e761ce439b8177132a0be409f8af685f31cdc2e185bd04b603140ba8c430936197c5b341779a2e007497e415780c603742da834f032623fc318942706ce345c39b85c70b8616f41ae83e9142232fc1e992fd027a002408d8c31003225840838bb480c718c40ab82f905f605dc4458ab300c64be468b801d03624bf44e5415781ba16d41a78193139218c4a138d170e721cdc2e185bd06ba055c0bb8ab325f2222c03188390c9219cc24983a10522007497e877513d520e63298945024218c42e185bd197e34fc507857d0aae1bcc44a88390a4e115c626849308fa282a4a2c631284e1ce439b85bd0b6a151c1d0864b1b2e32fc339867f196e2832031c0dd0b6a0d3c0c98ab325f223fc318873b0e6e1cd42de8357158204d409b81650dba00640318c4d197e2f0408389930bfe25ba445c0dd0b6a0d3c0c987370e6a222c4a28135026e1b724a2c88b01ba16d41a7863102ee064c55992f9128a11d432b85fb159634ca4a2cd17003a4c1497e8a0a911718c447f85d51b2505de06e85b5069e064c1ae8357026602fc09e8d711a16222c4a2826b02ed222e6858d7101ba170c2da835d069e0a4426b8d970502) (q (ReplayFast.packedGroup 6 0x2f1c0d481a70f6201245d28bd117b617141ad85bf069a245c49e89470f920a542f586b312ad1f264a389650f6206a40d38049174a2f4448b893d17b6000c1ad81a3069a03f43e4898d08fa2f94309828e8f9317142df87c892cb069c0d18965000606940a1898f024a2f324a3c7b10352069c0248ba517a2245c49e80030b8a068c2df80c7020e2f2c07e849d128e009c5428745092613245ef49478b8a0d6c0d485bf069a251c249897989960a3a49ec1a9034e29fc4bc80271279245e00181a3034e245a4abc49b17e612144c647b197a2000c0d181a7178e1ec448bc26d01f62f2c13e8bd68f6307240d481a3034e255c48b89650f62080403b89d581162f0a3d8c00b0f62271600d8ba48f6300cc3d881be92af072400185c5034616fc0d380c7018a006c0d78ba515e6041c2498bcb01fa1274264874517bd248600185c50352068c0d285bf034e24844ab8027138a275410089e504da2f440d781bf178e277c3dc8107019a20245e58a0701fa124c24e84c907122f7a4f2c1a7034a255c0d189af000603ec4f480df179527560d281a3135e06a4490808b13aa01dc5e149c98ec21cfa4e0c399283526860bf8b590176267e0a0856b02c9266e1d583908ccb179c15c866504d526661ff8a7a932f011c02084f708a604ca4cac239088218f226ec2ad09e6044458d80a289b313742d884d893270dac1b383690b2a10a42e084d293230d9c1b48445085125f62cf819692eb13f427a839292d716bc2dd842c92c307ec0fe80ee92bb10641e349538be210741e3494d895611724a2c3390b3e065249dc5690dfd24d622480b891ff006c64348ab8dba1b8c3248700914f0e441ca81e58b1a079244bc51d273d225661d86f2907315d40b248118036076c0db47f78036076c0dc47a18f42205a3fac1b7060a06e23f8c4d101fd1f9e17e81ba87e3147423043ed87e216ec1f647af8072047a3d4c59b0e4d1e8e08380328d07147434147858a7e4f320f2c4f703c91dd620083ba85630ac43ba476b87761dac042477b87ea0254047477584860bfc077473b8f0a209a39cc4ab26311cde17081408e6b16640c8472b81da0e2c385c78d10151ab627a867f8b2a04ca334c7150d35198e001800b25ba1d8496383890066071424e810504da03fa330c53f0791197e1e983b68c7709f45194639814e00645ad806b0c6f0c2c9d846318be60f2230fc5ef274516ae2d385a90b561b0c18c92d68c2702f4265864f08dd074631d8b7104ee07422e5c2a70cb21ab22e3c507057e047a126c24d0171170e283811a8b7b187c32245b58c8a139637f85ef077f4e8c38043a189a20e521b2c1b503be047a1b0c6690612174c2f786fe86bb159c2b68470806b00d49ef4357806a4faa1a7c03518c90c7e01a8bbc85d300d49c842e7806a4f4a119c0351751079601a877a827f00d41194135806a4e92099c0350b9503be01a836480e70b9c1a382e880c7006408a813e806b00d403186490741018e03180350be61cdc39a8357069e1b6436d854505bd00d603180730b9a1cec39a81e5026a00d407785f700e604cc09a86470fe904ce1ab834f05c204ca172c50905430fd41e54133826a00d407781330bee35e2099c133026a00d417282a10dce334c1698cfa85cb13946bb42a1826a1cd41b0834f054233641108cad041a2b3a150c7390e6a04d45ab8655006904d6099873b0e6e0d841ab834f05c20b9418f8cd319f60b4c1df831f19a604cc039813519f60b4c15086471af20d5c1a782e10e720d7436093230cc209ac578431f80e60c7c09a43bda62e117a172c073026a191c96a4135a5ea2a8409980630e760d5c1a787051b020b8417282d30b6a1b042fb8afb026a2a241de8603166d04d61b0834f02661c146c085b50bee0d5c1708221026916d6550813305ca0b4c1ab834f05c21cec39b8361077f2d4c308822115990a8603981330b6a0a84325864f0b7a0efc6bb87051b0116f69ad8d90877f16d403982a10c9e2a8409982e505a61b9c1df42e585ca33f21dfc357069e01cc15082e10c9e16d439d873706c20d745a98221051e2b34581861116850a862da80731aca0efc15045b580e604cc01a85b50c8e193c6b586e71ac916d656f87f489cb1b9c6c343bf8c8e2b521d0c99713c90c7e323899685cb1c1468342a19556359a148d40b14ed08de0928a0280e7018c39d873500e617c40f2d2390c5905d63e281e480e705d40398d7719a604cc1b08357069e33ec17082d3044224ea0bac0730266334c1ab834f19f60b841698174835b4fa412c4177959a2b3c3608ac882eb35dc03183690e6e1cd41b0834f044220445678acd0d82174c1e08ad880e7018c1b485d300e6018c2f88d2a827322ac31e407380c60da42e9813300e604e43608adc827300d409980731342018c39d873706ae0d3c1708b530c1e2d041df85f9167101ce2ea81330e721cd409c869b13821cd439c869b0c1a018c1b4836106ba0d3c3828073051e088411b8159877e174a09cc1390bae2bf456f4139893a04cc39c87350d3a09b409c8cd91a0a4f1c5948d6a82731ce439b867316524ca209aca2501dd04ce0bb8d8480c704d4031801d284e018c97c81330ca2345c2da834f25fa2a040d78175260a04e42fd84c903260562099c063003a018c39d8739026606b42f34133907223fc148813303ee) (ReplayFast.packedGroup 6 0x66411882ef01ee0b2c1a2815b0b0a297c2f08a7316e2228444383550b7e1b0438086530d611b0604f82ef0246026c0d181a50caa29dc21e86f30cb217fc51f81ab02ad1616014843f0a37044c18bc14d014908c60d187330e6229cc2ef8a74813f0d0c0d481a3033206941aa85bf1372249418b809f14421c04118866d0cd6278c50b82eb054a03342768b9d05da271c2ef8a1d047203dc16581130052178c50442ed804e08d448b81128463069404f8a210686287c15684f3034a287c39885bf06aa1bfc3808653034626e418b81a9124a231c0cc85c906be187c3588645110e287411c8b7105da0bac4e693cf13c505de2db834d0da6206c550409f834606944dc8317035224941a185c90dca0bc404f8a1f055a13cc0bb86dd0a3608c41168239139a276c50e862309d1146e27982ad0e5e06941ad819906aa2dc444386b10ca6196413589e282ef06940d1809b0b6e0d346c181770e4a1d040d181a51372162c39781a9124a066428d8a1d047211045b887fd110e1bb4358451b834606944dc858b0e5e06a449281990b920d7c322860d0e2222a445688af10962dc4358822d0dda276c3ac8625087228520bbc72f034a06a4492809b034606642e4867d0d5e21ec443938516e208c41168239139a276c50e84e90c4618343868740813f1b941a1809f0dba026c6c181a5035224940d18177143a17f44458511177e00a40138a090bc6271a288c1a90b9216fc0d385110bc64cf402045118352069c0ef804882ef06940d48925034e177c2ee89c701c701240138bbe813f1b942e285b706b60d3404f87290e4a1af42f786490dc1027e178872f034606944dc8317035224941a1809b033217241af81a70cfa1a4c34889ef0202037c14f8c6d0e2a191450e8c5304720b443f987eb050d026e2db81a3034a0d340d386bf013e1c940bb86930d22040404d851105ae0d0c0718123143627bc0728c5281c7068c0d38101148629b40718c528a23068c0d381010b7e0d5435f86ff14aa2d3c5a38aff01ca318437386b318cd026e35f85b7069a1c9433e87270b7e0d5437f81a30332069c28885210a36161434c82370e5e026c09286c1127e294c27384b1908620cc258409b8e5e068c0d38101035206640d289ad123e279c4fd80df053e0c7427384b118c220dc41886eb0f321fcc3fc809b022116160d181a50d8905de04f85bf06aa1afc37f81a3034a05dc2c286c58252049c36289be8b0b1afc2db834d0e4a19f439381a9034a1ba42c286c1024a247c220843913fe18844fb45858b0a1a62441c1a9034624ac11c8a568dd3068c0d28a59024a280211bc1a3034a08da360c1a9034624ac220843914ae18845274699834606940d38955024a258a2c2c51b0a220b3e0cc8290858f00f40a6810e82ef1afc2db834d013e1c9433e87270b7e0d5437f81a3034a05dc16a82c7059e1b042c28a1f024629d22c2c3430cfa06a40cc81a50e620ab427986af10f6220c44387eb10d22dc43748291124e048c2c4858502da249450a8a1b050e08b4314869913a1249e30681a9034624bc4ca822d14e6188c51c46e98c1a06a40d186e9024624bc4ca843914e6188453446e98c1a06a40d28925132a10e450e862114291b0616b85bf06aa1afc37f81a3034a195451086e9199d1956091856314ed0d0e0d181a5034e25a4091895e85231cc415684f3271505de30681a9034606640d281a714aa250c5a789fd130e2d343978563055a13cc3578883110a21a44ca8b4b0c422cf42c484390eb1027e2df83550d7e1bfc0d481a3033206942e481a70e821cb414886c114aa250c5a789fd130e162c2b18ac10caa08c411c8235045a249c5a58a8302ee13a42ef85e10c4a2d345988b3d09e600a421f8079108a0d0c3ab814d013d19560d289fd0b7e0d5435f86ff169e158c17d81a314aa162c19281a7130e06a44a1872d03322b145b8888715962d2c32a8b4d0bba2cc421f84f10ff919562df83550d7e1bfc5a781a7130e13cc32a86b0959706645b8886f035226544a14ac5834629542c581a7130e06a44a1872d03320aa41568a83169a177c5a584410bc618f4598886d09e21d62560c5bf06aa1afc37f81a3034a1d0414886c10b920d7c3068645169618440bb86c386be0d3411040a381461d5c39e42918346069436386c305211b060d181a50d8208de11b8a5a95670b542918ad70e0a2052555c97502652a9e2c684d4834306740d08054954b0adc551c501023d2a86392861f0e512a4e27185810b59019e03388388ed7100410b876a95230e4c222839495132a440f54a858792110c1e54a818e8e1e0497980db024e095a53fc40115c129c60018c7e94df167c3924a6586d202fc569854114c7173423942b1864e06ec15881b88d5b110c328835d0ca24f343568470948f11f422f4a458be20f2a518c0190011289622f934b0d9d284e2e485bf07d2283a508c00300d5283e0d481a5003a01aa506c5d717d5282e1ad81a3069a069c07d941501f918ae38a862a940f12b498949ed9a02176467149eb895609f45be49e9872e27960e485ea93bf20241c349c58352068c046498f8352068c20c808c931b31ec4b2c5d71911255e65d89478bae333a14ac399052924f63598674924306a40d1808a852b007414a4917859603da3e4c2fb0de51ec635985ea852b0a5449089c4852b))))) (q (q (q (ReplayFast.packedGroup 6 0x30f2010c09f0d3206a40d18199034a0d542df81250afe247c05187410e5a038c4ff844100421bfc38088ab0ca617cc08786e90cd619b44fc89dd0aa613b406687fb1866206428f8488821f069404f812501c615fc0d180a30e821cb42df835500421c0432986ff115617cc34c82ad09e606a40d2891f13fe11040cc85c90b7e1ac444287590aaa0fa44fa40218352069404f8125123e038c4ff84410472068c05187410e5a00842bf86990136066411b86dd0aae360c2fe89f5021e1ba415684f30ffa1d6437788850d61043e0d481a5123e14445df8029004e27cc2f189c281ef04e438840e38346069405187410e5a00840d4809f024a247c461857f0d32026c2e4835f034e1914306813b0e2208dc36e88a9115a22bc2ab8d83109603dc37485df0bba038c4e140f78352069448f8199055a13cc35887590dde10e45b889f7045a18944e940a3804206a40d2809f024a247c461857f013617141ad81a3033217241af80a313fe19142c386210c3a04ec4e989f7012203dc11b822d00ee10e460a8c1d0e5e1c5430f8c1b0d7a306437486a70d524f52051c1a5013e04944618699013617142db835b03460d340d3810f01461ba431182ed13ce040406f8c6d0e2a0b2a051c60d03520694092891f088208e4399857f0d32066427980a3034a230c2ab813b1405043e04f8125034a00842db834d0e521c9c33e810f0dd205542ab8a030da603da0aac09f0d3206a40d28125123e11042bf82ce821f16dc1a6872903520694092891f088208e439988c30afe1a640d1819906aa16fc0d3862305da279c08089fb01be0a7c63084e70d661c046339421046d03de0d288c306aa16fc2ab8553140627e4333870081471d64436863c804306a40d2809f024a247c46186990136068c19f832502de05ac190831d0e82274c4f385870c4627fc374844109ba009c010874b0f7206fc3618cb30e2a1b9a04fc1a3034a027c52a810f1696028c19283210e82161c56440a3834a027c4fe81a314aa23bc2e4835f021e2d2c322813b28160bec2b1860d034e261c0518b4d09e60ab407b81a91286026c0cc81550e82162c38888ad115e1d645b88439045a2cf43128ac882ab17241af86450352250c0d18a550332161c3108ac9167a08b42c484390ff9054e5cf86b082770d542df84e4821f069c04f898701462d3427982ad01ee06944fe81a91286068c52a819906aa16fc11c84410276502c37f870102aa043c17982f7029e054c5778a99164e009c0d58a8282ab23bc0d18a55034a0c940bb8740821f05b422082390ffa0d140a8815502b61e5c01e8169021d05b611c816c827708e427982ad05f604ec0b6c17302e205b41a2815b0f2e0b1a09dc2fb0ac6110411c84f3055a1ff42d6816f02d6098c01e814d0275028e07b809f11de069c4c381a513fa06a44a181a314aa026c2e2835b03320d542df833d01460aa414f82a515062bfc57785df0c462d2c3a084410b160c5c38086bd0bc6502c33e8b310ac613c417c4317834e261c0d289fd034629540cc86530cde19b45a2940b0aba13b444a40f7813e23bc0d18a55013606941aa85bf0e5a1cbc5d1874128161b4c1df40a3813e0d0c19e80a3034e261c0d48943033203dc3df83171506009c0ea4317813e0d0c19e80a3062d0d0e47781a314aa0694192831d0e82188c57f433d834a027c4fe81a314aa0d542df82f305f62bbc360940a862f069c4c381a513fa06a44a18199068a08c42f18b3084631e5c0ad84f10b09028e0d48943046a08e454185df1695027e04d81a9034606640d28343013e048c17788d1125e028c2d185a90b4e13b427384f109e629ac5368a5f14ea08c41768741062e0cf45b88235047228ac2f08a72867b068c15485e314550c5e2e2835b034622bc450870f0cfa1af4329866b0d890bb62e285b706b60d3434882cb95421af2118c1a311a2069418983191486188c3a040a38346027c09181a9125e23441778343013606640d282311456009c11a82a905961d040518a730e66110417683131486188c53a8317014a1ddc3df865a862f0aa411a8027029a044c3ca87550cb50bb61548235004e0d14176815b062d028e0d481a3125e06642e4835f0c8a18842c38a69012228e421c88e9062a2e6c05142cb86860aa40d481a3024624bc11a802705de06642e4835f0e5a0c641768b71068a0534457815b014a1694220871114e6183432242318346027c09181a9125e23441a1809b033206941aa85bf04620b2c19e829f055a0a945218a75147e177c53984410c461d04349867d0d2a29b42c1870f115a1d6432a86c18cda1c02349c1a3034a048c46886230e8206a4497844105de17140cc8779056a195453b86dd0ca63654379889d113e21a43ac87091329188e2e285b7069a1a4c55082b48597027c09181a311a2026c0d282cb062a0c4c18c8a3914861d042c38a730c4629dc36186c10dcf0d6c1a6828e8d831c542fbc5f71b05188e1aa85bf0dfe16f60bb87008b0f17241af86230c890b2e04f8123046206a40d1892f013606640d283550b9216fc1af82cb045a08e451c8a730b7a19142f0860d0c4a188c52f8a690e8222ac21f85870dfe1c4432a88988597027c09182310352068c49782ef0686066407b83450596056c2c28a5f0d82178c53a46c58de629da360c09f0246068c1a181a9125e) (ReplayFast.packedGroup 6 0x1260ef81b68043068c0d281450042263201ec6b30bc900a635985e6804306a40d181a50136027c0108129024e246c01489bb04721104024803d0c1a028c3a0831901ed028e01e860d0092069404f8021025206a40d18127123600a44dd84410e6623040cc83550b7e038c4ca886d0eb2155c2a989bf136a1bfc38086d30ccd00f602481a5013e008409481a90346049c48d80291376110411c87331182069c4a8809b0b8a0d6c1aa85c90b7e00f438089bf0aae0bc405187410dba0c646c18d8b0bfa183c4d889b3014a139c27989b7137a1af4347815907d102960d181a7034a25442e281990ff21ff49c2829f055a1c3c4d589bd0cfa0ad2051c1a5013e008409481a3024e028c4d485bf06aa1c044df82f10aae01240d4891b005226ec22082390e66069c4a8809b0b6e06642e4834d0e521c9c071864d0dc21fec42285f327ae1d5c37a85fd0bfe26c40ab83ef009606ac05280271345028e01081a3013e04a409381a50b7e0d5438089bf05e2155c02481a9123600a44dd844104721ccc46081a712a216dc0cc834d054a028c394867d01c6210c3fe884b0626172c4d586231379038e0d281a31182069c4a884e709e626dc17689bc8147027c01081290346069409385bf06aa1c044df80291376026c36e85f6807b01240d2809f004204a40d481a3024e246c01489bb088208e439988c1034e254404d81990ca600f44df855705e21bcc44f875909da139c27989b5136e26f433782ed13521d0415285aa807b194c02481a5013e008409481a90346049c48d80291376110439981a712a2066401e866d0ce226f44da82ad09e6154c3e9403d8b7e0d5437f8049034a027c01081290352068c093891b005226ec11c8733034e254404d81990b920d7c1a689a905d60a94051874111560c642f9834516e2056c45787110c22269c1128075007a012c1f781ff136201440ab40a3834a068c2df83550dfe192446086d30ba5012604f8021025206940d18127118216dc1a685790afa146428b857b136e1d044d98153034a027c01081270252068c46083550b7e012417882eb137e26a41b087008093008404f8129024e068c0d2857d0e8215ec4d98629134e0c5430681a712a223042bc89b705da26f415681a9123600a44dd8441047206649a64029813e00840938129034606942e4835f0c8a00a42be857b0e8218844d94029813e0084094812701c6028c0d181a5118217241af8645027626fc17885570e5e06a448d81a712a2026c2e2835b03321d6444f87c30de6194c08789af005204e44de85df0d7a01245df87150db904e632981a3034a17142df8657093626d2087c1a3034a06a448d81a712a217742f089bd1346009c11a865a81c7068c0d381a512a213c427989af0bba26f2051c0210346027c0948127034a23042e4835f0c8a04ec4df82f10e5e18340d4891b034e254404d81990b4a10e421f89b3135e043c31285dd0e82269c4de8319045a0ab49c34021813e026c0d481a3033206941aa85c90b7e0d7c34c8021119626b4495816b01461ba415680e30b4a110421c8a57149e191408786250b6a18343a08a37046e0c8c11682fb270d038e04f869901461ba427982ad02d6068c0d28021135a15640d4892b013606642e4835f01c61d042be87590b5a22b41318799027219143068711067e16140aa8a4b004e17845144139813e1a6405186e909e606640d181a5004226b42ac816b01c61d042be875910da221415681a91256295c35885d516e9038e04f869901461ba40d181a5004226b42ac85b703320d3407181390e5219f4148413982d6027c34c80a30dd213cc0d181a5004226b42ac819901c616b413181a9125605cc527816d0b0e28dc116807b027202820b6c1a3004218340b5809f0d32028c37484f3034a26b42ac819901c61d64436816c82e718340b5809f0d32028c37484f30346069401089ad0ab20664071875910da043c0b6ca57110618f20aac79904c6146a0a9c7290e4e1a5c0a985f30ba5054e2db85c9084e131c6a840e38042068c04f857b149e043c441857914a61a6405186e909e60ab40d4892b034a26b446585b706aa17242df834d01c61ca4393867d0d2e1abc442823114960e349b885f310361c0437040e38042220c0d18a57013e1a6405186e909e60ab40d289ad0ab206a449588cb0136183409d8995046e21b443282fb02b64f5c0a9843d0cb217f42ff8a3b149a038c0ab410f8b920d7c3108644814705ac0d180211196027c0d2810f02aa028c2bc857d14a60bb43a0416b83460084465809b034a0d542df872d0e5e2e8c3a085bd14b505560d18021034a232c04f869909ce13c45298a4b05da1d0409c85dd1106068c52b810f035224ac1af834d0bc628a401380a502b621b431e860d0c22088451b4139834606a449581a5135a17242df804b009e0fcc526410f834606a44958441087e295c2ee8a4a8147027c0d181a5004226b42ac81a912561a640cc87590ff616b444f934f1032098c3cc80a314ae177c2ee8a29149608d415485848147027c0d181a5004226b42ac81a912561a6404d83550b9216fc11c80a30ca61c0411b843d0bfa17fc526815701c628ec3d2804b07e5038e0d181a91256038c02580a5004e06ac51440e38b9216fc1f940a3834606944d683550b7e1f2452d87010cd62944063848b0bae)) (q (ReplayFast.packedGroup 6 0xe344a1c9430d352b2e359803d0bd6092c9da4ac5903e209c96387e5158307141e78d10955f00543a54aa99fa202ec7df4aa18f1203b254cc5f307952a4e0f686c49507084454d4a819b9a02ec6e74a178e8e1d2c50b4a77895a172c41e4a758c8e29b2539c75b115d2946106874b0f721f345284697882e17c42ab83950ba60d341af85b70b8a263c10f84d70d2e18ca537c5f326f129b6359867694d70fd41d04a69965628264108a09104d297e12d80d894b3071452bc3cf04a9294e1068a5183ce1f140e14a4f8d661a6a526c20b2805292e16b89e29457077c1d58a2b0bed291629183b889cb1f7408384e494872e6451fc7cd0fc62a7211bc6b3037619dc11b8674947719dc33a86f9092528e61d1864494570b1c2f54a298846266a510c7f504d5287e16990da943b10644cd4a1b850a071250bd2f30f9a2cb2497c69f0d3624bc1ca4a1584d206ea2abc5f10aad282696d8a018fca2cb24ffd05304fa43624fbc6e513ed27f62f98aae93ef096c33c49f5a5b64fb24f9c2d104fa4b324f7c6e50ce9279e13e8ab683671d2c0d949e38e9a4b0a4edc9db017602f488e49dba0a202fc85849d3893a2c524e8c74d2675273e1608258939b09f46274253842e02120d9c7e30f9a1ee400182d10d8a094c0f681b30389271e130825493870e4c2f1869e937f12147f949bd820e03624ddc211101926e609982e7091e11aa4dbc4c7072926d655a8c6e884310842088132935f133421083948eaf1d5c12c49ab8a3e209c40b8b8f108126a628f83bb26c2291a4d3c14b01b5268e2a283c88ddb1d2c3764995861a1b6a4c6c4570159261e1088c0e92fb04c4072825892e71e74098496987562e224b1c2d125850ea625e83a9072507964c781e492bf09f4987495d85aa47324a8c20d15cd250e34f892f86661ea2495c3a7097a0e4a0f2c95d08320e440f28394924f147c6454925a0f602f48fd491f88fe117a48bd083017a487a474d07b017643ba465c0cf025d230e05f80bb211923067d980bd1fe522b67db80bd20291e3e3c78fb0915741b405e91b69153440405e904c8fb31f6410c48a785a607aa44fc0e50261227681880bd1f75226681880bf1f9922568ed80bd20e521b643680bf017a413a432d1db017e4392416c82d10ca02f47d7482d824202fc4324489905a1222445c47b27b9221640b93c8910707dc02d487b83ee07a2436d0af0176446a432cfb901763f2a425c59d032521161fa89ce90671c5437146e98dd21a8a40cd0f5017641fa3f9c62b25a225323e9c74b05a21bba3e4c01500263fb23dfc7bf002a004c7db47bf9d56005c74647ab8f560054009901e8f573c0400b8ea68eef11f43bb47a588fa11ec81b479588fa11ec751478f81763f0a3bece8d01763a3a3bcc47f12991dde23d8ff881034c24040475782621e7c3f145a984c216a2395c4af05021caa386c2b904d51c2635b86ae8deb100c108816915111bce2a283ca8ddf1f340f446ed8f9a320a375d1c122160b4490246e98e06186a373d2ff0fb91b8605380688d8b0b440f446c38a124c4a172ca7b05ca4f12360c2d303d11af640588270a211abe26082f08d5b3f3405d8fba8d53041406c46a7a5ba503234cc399070d1a4e1408aa88d23098406c468f8fca224a33fc74f1502209c22f4671895621ca334c4852545199e28f833e847308e402246618b5e16ec213465b8c4a010232cc23f01dd195e1068c0e8cab11ec23e90248c7b12ac999894c8c6f0cd40c9445b8e9e209c22d462b89560e22314c4a90715189608b811b0a0a0112311c4f5092518862d785b909a91846034806d0aea4ec22ffc58f0ed117f62648392816f01a405b80708bef000c1d580468bc306940d480688bbf13d424d444f889e0fa22eec49d0d3d172e988845c8b870cdc34e45bd864e03ba21cc3e5087116d620a84c3072916ae1cc83888b4718dc03642e98b460ba22d4c2d104ad169e1e58a850cfd16962d785b10935168e2dd85c10935168638a86d88b0f2bb451d80e112e516162c981908aff12dc1d383928aef1c0c34e45638a3e0b44990455d8a3e0ee22accb1901d5155e20b83cb114e0f1a2a8c2d72585153e1d384bf0725146e2b2856d0791146625d846e8a230e2c172846089e314fc17b86ad079513b6220825489cf0eac1c944e5a70603aa26ec51f25e1126640b83b8891713441c94455893216e424b444184da1a7a21fc2590da209b438186a2887b0b54290931288730f9c09943ef8a9600821dfc2d50a424c820f2c1e507950d86255933e8687052c0f68070867f4f0c22f41d1853a074204dc01b01350cf621a8a92863f008418f40b585f602d2190c00d172d0c5e2f79378862b158c3e4430b8bde18aa17cc0bd27fd0bde2f9866085e719349a842f18c9a19a2176c36b15a5019e1858066859f0ce453742cb867225f2126c45504990b1e15f85c2807f141401f42b58aee1df2148c50904c7127423942398576046a11bc30d0ade1bfa11ac403042e2812118c34b06b20a320ccc5510b5e153a0b9c4af071105b610b930f0c3605ae42e87b482b308ec10f4157833e0a949cb4155865e087a0a9c11105121fac3c7413b8b221c9a09cc5630ded049e416848a821f147c9e240f78346069c00180fc81c7193c2638472814b107452240a38e0a1a3204fc20d0f55026e0d481a70b41) (q (ReplayFast.packedGroup 6 0xe4c1e6839707012dae05a8b538bae464a5a4cb492149297e83980bb21c917de00185f716d62dbc23e8ac514bd295e3a392f314ae18ea562c4ad158a117252fc0b514be2d4a5b7cb6b0bee02d458f4ac584fa2b1258fc5d720722d0c58f4b6b8bee2d9605a85d70f1e11f48c98281095a117440f80f3270638545b0c10701d52d5e1ea8ece96a7175c0798e68969b449405d90b88bef17dc05a8a810bae4a4c0798b431ca92d2605d9118959b175c8524a818bae45ea2fbc5f708fa005c33380b50bae2bcc5408acd0176175c0798b431c052d161da8380959b175c0798aa9968637ca540c5d7150202ec8924a818bae42e2515d0e5041a448242bd073041a42d22fbc0b50bee40b47ee80f3168637622fbc5f70a3e2e24566878f04fe2d0c42b80f31ba5215e28f82d110ae2e34989478f8bae3f822fbcaa90f1e2d0c54080f39456139c0ef80f30bed2d0e13f800300222b063a587b90fc62b02566cacd00222c9a566c3ab1bc51cee2a48020816b2d2456680b501ba2d0c5a6800714de175c5a285d91456479471381070e752d1656680b501ba2d0c5a6800714de175c5a281070e7617648c892b715ee4aba5a2c0dd1456175c5a28e6515ee39aa5a6c0070d2d2d2e3238ae296872d0c5a4c5d7016a2b3400b80dd018204845a492a7230a219416981ac9693001c18b92a110ca2adc8c24a4385a6290a343c47d0a3a0b4c52393211042096c96d8686968f17648ea473b92562b3423e80170c8e1acc571892f04b6127406c873b08b92d162eb8a2b1c292d0e56680b51686005c06e8a5f1456175c7358b291ca92d0e05a8acd000e0c5c24bc0dd0bae297c24b8a2b1c4d125e52f801701ba175c5158496956f09f41068ab6892f000c70a8e6504fa125a52fc47d002e000c0838b43279607243c08a5f03712d0e9e5800126161d7c22e93f90f452d06008874a959b02d406e83ef15992cf60b48130959b2b3459cc5d71131157628f939b0ab92cde1688b3913c6385459b919496730b449598b371cc906b613e81ac966f14844be4b3585aa47a24bed3ed0e8e4f143cd92f312f92cc610881ea959b001c56685d30c8e2c6e2eb8b1a96531474593c74f164d2b3605a8acd00222c7a593d3c5102e2e3a58fc0dd0bae28ac6ee4af784fa2542566c0b50bae2bdc5664b1385a606b257bc0b50bae3f8413e8af70be240d47fa895185a6254257bc27d0bae2bda586c49d27892bde814851d0d7e17d458f8ff516ba12749e34acda076001c18b8fe1206a09f40018ff5092f083496c863a816b175c24b8017016a2272445c5d7207502d624b8011002e00542eb883111162b34245837f0bb202d41d58de4959b004400b80150bae0dfc2ec8acd016b0b542908b2b144a208439780b50f3604ba566ca2b1bf1222e24b80171062175c0038a6f062e2bdc44583a11fea0fd41688b0c9117175c7dd48318bae1ab2259c831096513b62ec92a2892f125c27683a11116175c5668b1308324a9c8ed89d11f2d2c4e2eb84ed07420fd424b8acd10da4a9c94592ef15ad2b3624b888b0bae001c0018317254229448ed449789da175c00384970ba619343238b130f4a2b349e18b2a964717647cf4b1381762c462eb8b109617176494e4acd8bb24ada24bc4ed09a2122c1d080bb1116175c00385cd16162c4c2f88419078201cc4a1850316322c7c23e8b2305aa14845a28acd092d2c8e00191e914a24aca58fd03b1fea27447994b19a24e43944e88f449627222c2768b0b0742134405d8b130bae2c6258dc5d9206d2c662e683f50bea189c21186a304da2c644d4929523a227447c94b19a052215c7fa4b138bae449c3569119161f14749e18a4696170e841fa80bb0bae001c5378317161e2c2c588c5d922452c3e2eb8b0f23a226a47fa4b0f8bae000c1688b0d135229449474b0da05240d428f820d26292c2e2e683a107ea134405d85d700061ab489090e5190e1acc1068e030d362fb438188630c3513b62eb90af07de13b24e8c2d313a12c262eb85d9216d28ee2ec90c289db13b451d4b038ae2124a57ac20d05a62a6a51dc5d7000e42ec63086ad08fa28ac6f98a3b214a155c2ec90b7159a0e5424e933e947711f428e845f13df2fb441344ed9116175c0038a6f062e429485a9073041a13b416881eb0ea226aa276c5d70c9a1ab423e892b0bb242dc3598747267e28ec979849d04b613b2445c5d715ee2bfc57a9185074202ec2eb8007111627bc2e98647159211f458183bf04c24642581d19f04c219fa564c5d91fc927be20b8419078244fc8ca918f1ea201cc11182d104221484564488b87ea001c4f785d30c8e222a4f7c3f50b9a222c7f0847d1352460c16a8521077e1acc512825b13dd2c062eb90d295ff175c83143ef82420302171c34d0b7e0d5417183ee95fb147c8c1488b911611f44d4918322fe09841df488b9fd23f747f2852107764d844454afb87aa3ac257bc5d7000e29bc57a918522f63f848318a6b13512bd62eb8af3a0c602ec8694af1a16a02ec8904aef88320e82576c5970e4d27fe14089fe95cb09f4140918a95c71acc53686750ade124a566cacd10352b7e83280bb21a9274e98b89d295bb40cc05f8fd295b33fcc05f8fc4954305a4550874695ab47bc32491ea95a7148416a897382d225cc3a346d38b9a1acc9c786d30ce92b362e68acb0d66) (ReplayFast.packedGroup 6 0x2dbc5e28c2698b7201c40592f3189b350c621cd110f4e4cc25e2c4a918864f8417283750d4e1f725c0c2d1145503e696e92c7070e03e40e14b6f8212001c2eb8a93a6f240e2343c6871525268e2f989a28de717cc3794a939116195c5ea85d716de306c23e865715252dbe0848657000e0c5c2eb91c724fe2adc8b74a9397364a0a53bc5d7238d222e61f84ab178a4cfa42bc2851aad1ab62eb928282a309f40a882d114ee096472987df03be4b6c54981b682a32b149bc91ca8213054408486ad0bae2e022e5c4a90b96117440f8827258e1f943d38d109033175c91546ad8d5a206400b847d06c12066084888a8d5b2dbc084c109002e1ab2343c0170cae175c1bf83770fe6408a084c15102121a1c3c9c5d710311a1e08486ad02a21e4c63282d30bae215c3438b48945708340ba48578be22bcc001817510ae02ec5154b1984061ff20cfc19d033d1e9e12d82511631067e0cf80d68d0f000c3434793989a319416986ad08fa05442eb85d90f2602ec3d380070006435c40d90d90952117440f882725ba1f942d5825704b606e40ef8dfa8f4f0b4c2e580072246206c89247938d5a042463282d3189a17642eb847d02a21e4c003800320ce206c83484a908ba207c41392dd0fca16ac12b87a71bcd1e4e16985cb000e42dc40d8b4c8b9712a42e5933082eb1e4c12d82570fba1f7c96392db02ea070a3c9c1b9037607240f687930385313663281090d5a054432b8003189a1a1c62d4c4d8cae054408486ad18ca0b4c00385d918ce02ec889881b222a43344e89331189a3d0a633c65705a6001c84f881b214241744e893311e7631363ee87e310b64c5c523850907960fd420e8c4d0e0a083430d47a784b61e9a632c10902a2175c52f4c638cae314a62dd09901764432629c5d7213602ec8874c4da13a02ec88841098d5a11f41b08c4d0d5a11f41b0810883ab13d434f41098212175c32b916e82131ab423e8003173609f40cd82d315ee096457387dd0fc61f7c101820927064b1c3c19317111a039c0e28a471876072428a81b904b6036406d8109020e07543de8755270a1cf438982fb0d95066e2eb8657238d039e0cd819f01cd313632b8bd495c74a0440d92828d5b05442eb86ad0bae401c60d8ae30fc6175c61382d304b209f47f04c3b8e5a1cbc3654a5984fa2962571c809262e18ac1b9894c807b1acc5368ae309fa170401e824b8bd6092c3224c1b8cae2f020a8c1510bae306c2eb8151245630ec622c003142d310e25485cb27c130fe1bf83770fe530ee0a88c318bae47a260dc017207530662eb919496df195c512c5d7250905465128b6f0bae401c2ec85d708fa05425e5c5f110352dbe5d18a25944a2dbc3c74a2598322f2c29082d5264a306c613847d077e289412d86e50bae479c49ec6471279309e2eb8ff49837303c60cc5210006282422f837f142d305e00a874e981f17642eb91e4980f17648a14bfb8bae46425f8c87103be507a4fbc47513ed2f9632386b30ce52f768e4909f170e45ca5eac5d724152f4632389f7a5e6223c4fb82569797195c5e58bc093ef27dc3674a078502281a5e5c47d0cae175c2ec8151238d2f262f88644978b0dcc3384bc18bae408a0a8c52116560b5c4108a250f364b6c993812f285207a40a8814f04521bdc9c481f88c4718843114bbd8a42147c93a465788ae195a5d4c5d717512eee3339210976b17648054ba98bb2489a5d2d22b0be6484259cc01114a126a62eb9006912b165c3914657816a2e8c05a89a90cae225244ec6470d6624ba32bc5d700064894803889d22a2005c23e93cb020e195c3c08a5d01b126a62eb80b5167226a25d1c5d723552ce605a85d70bb2401c2eb889d244e4f2c5c1930b24562b9628e8a468f9f1c143e74a5783da344a44ac0b5112a175c8a89007002e000c9128a512355225605a85d7112a26a667c8557242122562eb900708fa0ecc44a83f5072a127422e882717da22762eb80f31c6d2256908900720fe02ec4d490f4892f1a3c36843ef97161eca05ac89d016a125c44a8ae507de005c52b4895892e2ce42eb889497434fa49984b9fa7d24f8259cc89d167209fc1f78017092e175c0d9886c9673125c05a85d7254903e60e480f8913b175c24b918487df227406e83ef092e2ce25cec25b03924c0252bc00314ad227624b85d711392e6e256933e972f0b4c6a64b8985aa06b25c3c2d103590ef61bc83bc81db12b41408747278a1e2497980ed025220f25b7c47d16de2caa5c1c0070c3d2dd6108942896e718d430c4b65956a4c3a58fd37f264d2aa60b48217146917de13f930e892f17dc05a8007155203745b28697092e2c7a5b2cb6515512dbe4138b6b802e1d3a554c5f716d62dcc5ba8aa90bae2dbc0798b431c4d2dbe23e85d7277a4f843f187e5262e2dbc59585f10be64aca554c5d908fa005c5544b19a63e06e2554c5d7000e297c0798b83155202ec58c9123170b17cc9d14b8383ca10642f98395093a117441387e526620b4c5c0d127017642ea5bacb6b16e609fc41885d701e6377400881b31fe92dce5b585f7016a175c001903923ce35f400b855714a24ac25b5c5f716d61e3c00b85d7227e418c65280bb0aae434c8c782d116e62a0c7a84b73994a155c8c781e5083217cc1ca9195093a148466a4b6f88fa005c4138801148e1174284849d0792)))) (q (q (ReplayFast.packedGroup 6 0x216c3d948299052457c8b2847f1fb120a657488291fbd2ba6242847d2311135e26c84d709ee0e42425c08b1096023a571c57127611f6e3ed88ae95bf192c2384ad3820e003c06c44bf897e047c07d45a789ea169a2d0c5ef0b412b262eb913e958b0f541dc4a6f86560b82364c51d0d9129b61d194190bc9297e8dd8217226d27f61058211230d26fe23d89be937b082c10b91ac93734d5c59f497d8bae39aa01ec109007a002c0d948ff8bae3c1a445c5d71bb920862eb8e268fa3175c6d6469788321bca01ec88b0d2e17c42f9803d0bae2adc0d682d3256500f634b8a770bb200f44dc8c26807b17c413e845711fe00f412d82550fc6175c3c18e271fea11f44de403d8be217342eb91e5007a479a34bc5d90d2d06fe0df81ed039206d234bc7d10d2e0da42eb89fc8fa317643e8882113722f02410c5d70fa20da457147d18bb21f4441089b903ca279c55b820b1e6920861b481e513ce2adc105897c8fa31764410869706d21f4250eca850aea0fca34bc0dd08ae0da434b4821904228723e8c7d113723fba50ec3690bae17644fed28110364a0c4dc90229377175c93f482183ca0da42ec85d723c620847b1881b1eca26e479643cf8c760f3c4e649b988fa2e6a4becfa510363e9a4b4c651137105ee2c4817a80bb000c02e492786d227f23d1c00f0f4522a646188a889e317cc2784831803231e2399c7330e5a185a410c21713cd056e24e8397071d02860ad80a08fa3472c40d91c88f270b04388c16702911a3e1068fa48caf06ec5ce81b6882f175c7c543bf8f3e50121d5c36914dd0b9610593c0855b0bfc16f410f87e60f1206bc78101ad03b620b8394808f222c02380ed002e0dfc1be855d12d24082076c0ed021e249a0a8c66706f21372087c0ed008e175c0a8810f22f62e1c8e8410f821e037452f410f877e1acc32380471592043c1568e2f170e3872156c1df075617aa0a8c0ed008e03740a88a5f0d1e45aa0a8c793177a0ab493a40ed808e17640a880ed15d1054602385d902a20d9c17288310e210b9602385d90bae1f4494841518bb22082023c88b0bae011c00b89692045011e02385d9124e2872023c04706d217642eb815100220dfc73382e514de39aa0a8c04706d2175c0a88a6f103617c459b91e9077f14841564151808e0da42ec80dd17ba29bc32b852105aa2b4c4be8ade808f04242eb89bb0bb203740ef801b037206dc12d81ed14da005c1bf83bf02a2501c0239283158a3f6a0a8c01f06d22bcc2f98ab102a245ca536c25b0036077c06e89cd143a501c536804789ce0eac078804694db2bc489c828116ed28760768a6c924f28740768926943b03b457849bb86d217644dd800b06fe077c0dc8a6f036e096c0f683bf143a2bca274c45109d12bce8cf91f304fa2dda4ddc01f06d2077c00d81b914de06dc12d89cd13762876359881b005217ac2288247179126ee06e8bdd233e2b4c56f4969801604245584927924e451416889bb2302147c4be89691c3526ee1688caf143a142429091a10be607941e585571eaa0fd44dd9198943b25cc4be8f55143a386a493cb8715e6475c3a78817124e479a579cb8706ce2bcc5c291f495e72e1c13e852105aa10f44b9849d029e3d92578d175170e472a574d29b0cce11f48204adf95be2e1c70c8a1d1ea52b7e7158a1d1ec52b268c18b8723b129b68ce8b8723e1043e3598b41021e199c3f1849d08ea1a7c5f48a6c94bf1acc326810f0cce127423a938f0d3e29b438b82af051920c628f810f0e9e127440b84e7124e20c44be82d123c920c670c8b871c55208606e8bdc8fa3199c3e8847d20851f4628f82d5035a25f44b48e18855b0b9423a82ac8f27191c28f866708ea29b412d89cd22ee0ab616a82ac8e2345fc8ea89f3062e4a5a366c1df003606e2347c27d23860b445c3800b00222fc472746878d660bc232bd19f1cea47cc2bbc011170d0b96359864705aa148459583bf1042209c12d888d0fca24f412c86e504da15dc36642ad8c8e29b45f2825b0dca095c34786ce83670da4004414f88320e52084c687029e1e4c0d9847d05ca17642eb8657055a053c3438109000e000c5a684a908ba207c96e85cb258a2b7c30f919085cb175c172814f0d0e2d2232bc00702120c5c0a78687000620c400b85d715e6297c3a587b90f9a294c57840f996e603e2172c2e5029e1a1c3c94517904e2102250c27f1aad0b9615681b308fa053c34380030bae0b942e58af285cb001c08485f30d0e053c2eb937916990ab60a7868718c506ce0a786871061053e2eb814e80c70ebc031419b94a248320a7c14f0336401c00b847d1775066e0a790070cae482c00b81090be6001c17284a926f248a20a7c5d70366005c0018a17029e06cc23e80170cce47420a7c5d70366005c0018a17029e04242f981b308fa001c0019379227e172c8f3414f8212195c00385d7033629bc941916f036611f40018a0908ba1284523851705a2005c34381090d7e09fc9f093bd25da2d0c43887dd0fc608a410481ed14ce1e0c0dd825b15d2036c06c814f03f21f443eb93850f2e1c4408882ad0d1121062848a468d4f099c3fb4375820a04020d9c78f021206cc2f780030bae3fd45c0903483671e3c60d8b6f1592000c13f85cb06ea3fc41bf81b286eb12a4420810f103e0dd43534ac98212001c9d18ac91836) (ReplayFast.packedGroup 6 0x3940f6806f06f607ac10084630fc6224441e82570d9e2fd412d86e58dca24f2231c509018a06a40d1879f167a27521bdc7cd16a21d2a072c0c5004214240d3893910e21f343cf813101be03943a58981130a0dec2318982913f06a40d28ce31a1232d45eb8c7700de1b040f689f517591bd61aa834d05c2008428486f519c6342465a8c77002a0b5c99b8c2a8deb15340108509018a06a40d186f519763374639801505aa25cc602898f198202343a583f50e861f8c3cd8259113e29ea37ac9ad0dea26cc63d49c98e9622424d9c01514ae25b464446f5935a008428489b31a7a1bd40f689390f9a30bc3cf9326936726b40108509002a012c1aa835f03fe25b499b8c3c92db0f840fb8a968deb03140d181a71a3e07dc4388a2d01be25b2112cbbb06aa0d34170802108d202fc508864b06d60d7c2e985f1078207fc4e28395044a1bd422d8c05181a30246018c15002a07dc3e946f5818a2f5c5e68bd317de2f0c5ef82d10de926b616882d3192125060d481a51282013c4fc4979818a0d6c0d181a506aa0d7c1a681a719ba4da463982d5029a25544d680e113f51b0600c86c0818b031463085d718b125de1308a3c92cf2724016495b939200c249bc26d146524c655a81c2923b04246784913801e2942062c0c50042068c0d28355069a276416f47458e9a50a239dc00d0e9d116e0d481a3034a2474489845b151601344eb445b80ee01ec53040f797824cea062c0c501ee02ec39d845b19c51cee2a085450e6d116e06280f701760fae34a8ced17ae32d428481a3034a0504160894f19f103de28480c507d633c439d8ce30d8203dc24e8c2b001611f422d42958b8a17241c182948d831b042f0473b818a2f5c671801507d633c408485090346069c58680fc87d70d541a682df018a31dc65a873b17ae1d145098ced17ae068c0d285c90b7e338c1f583d510fe07dc67c4745818a31dc29f8d0905ae31dc284933918551cee0628ce30d2b1b0400e85e0852b0ec414a45b784fe271a24ac20b25d90b8e509806e818b069c0d180c5017a03f41a6835b12f203ea0bbd3c50e9614243f189cf00410316062838302ee02ec4b381a3034e05dc05d80fb01fa1a5424e826d018a0e0c1718c9f0e8a24c45db42e38346069c05d80fb01fa1274136849482ef0b8c062838302ee259c17183ab0e7505de0628383126e17142db835b03460d340d384d3051e0402062c5c50b7e03144ad800701760b8c4bb89b309a2124c5f286b302ee4e3a4d9c9771366256c05d80c502120b8c69b8c7b1932209469393bd197525de4ad89b30212343a4b3c5c50b6e068c0d38b9292b7282c6a285d71a1d1b0e16881f710e112560d181a50282050c16086c2818b4e644d981a3034e031405d849504c235244298bf301f603f4009826d093a2e5422e88270fca09641608021122b14249e24495817626cc0d181a7092a03ec07e826d093a09543f19317172a117224ac0bb0346069c07d891501f903161aa835b04d616fc2e28495136606940d380c5191a098423f89e112ee030c1aa834d17d1048e284833e818b16fc2e284951366068c1aa834d034e27944ad80c501a2259c09182df1305256e13085bf0b8a12540d28355069a069c5ca895b01922fa619f8bdd8a120b7c0104b9588fa34ba4f2c35506b609ac2df85c5092a279423e847f1a5d28f69f4825693cb068c0d289e1147a04940919320936726cc6a0473785c6068c0d28355069a1cda171c5b705c526ce50580b51a311d160d181a701f603f4136849d09a2327c6a0801b0352069c020804303920e5c3a2493787562e52498cd41003e17142e483b11a320e644f2874492471a7430e85e4923b06a40d18923126e2474029892900fa24c248ec1a90346069448e807d123524de0d181a500a201e402789a49247248c02789b2924706a40d2893700a6248a5e4c00f13912f166418bc1a592355a5ddc54d174e2eea4ecc0bb028526ce0d181a513b201dc4d94bbd872e06125cac0bd17292eee2db83550b7e0d34170854700411cee2db83550b7e0d3439d4ba7834606941aa834d017e219c39b4a1386aa0d7c50981fe972b16dc1aa85bf069a02ec39d4a11835206945084957972a079a2a6c5b70b7e15344ab473b85be1cea5cec40307152e3e25593c48b4319342d049f593ea24e2360c09b0d812e0600b86ec8d8307b40d181a506aa0d345c786c10042255c43382de92af00841aa834d05c11b060f68a130a7e15044ab8b81173a1d3436286c119212e7663b8d0917371d3449c4b8f971e2e044ab8b9b193e1bb46094b9b973614243a3874326164b6c523835b06aa0d7c1a68bfd190630825cdcd3100412e3e50981a903462e3c20e809104022e043a587cd03ce255a5c7c35f069a08844904b818022005c5d34b778a120b040104b43a62e351c5c78460927707645a146fd8dfa24ec24786fe8493092405c4679835619e25b9c33101fe06425b7c3b50aaa1fec41d852888130e142044b4d82fe0a325a4c01b036d19661978658968709140db4b3f999a175c65c448f891e2b7a59bc0130e7d16f615785bc85570b4415586c495fb08340e147ad801a1bb21a2c589068a1eb40bc45918aca16440994aab955610ba579d19b21aa148c8be4af195e24634868852322f12bc657885210a3a433a578cafd21b5169e28d85a695d3)) (q (ReplayFast.packedGroup 6 0x4ba334c7390e6e1e943344739a4a2497423f90168e6f405c3d29030880f10cc1da84068deb47f41ea92108d831a5477882d11d911a5616b82d31d7912262bc845909c2122442146838af610cc5b7465fa3a20f548dc465986a60d6413546318b1e0e522ffc16926b106a607e81030a0206a22f0c17f01f916f69df82f909920b9c2a7858f0b7a2a4429781328b931f7440f8bb88b7f19342f788328b7b11bc2ff84728b4f447c16990f28b2317cc0f2455787321fca2a6c3ff0d0513c6284846c88d333ac0e1445b888a114418540218042196221cc0210b4d1086010859087d700842de43bf80422aaa1bdc02112d10d7e010842086b700842784357804210e21aac0210aad0d3e0108960869b00844cb42b180420ac201ac02100690b9e010835685c700841a742df80420b9a119c021046504fe010813e84eb00849dc4133804204ca077c02101dd08961ff8184840b05fc54781f581fa06a6159811e834f041c4b341a58e96068e3f1883c82ef131c52441378be614fc1e5412b87fe0eda072c65108d503561008a9a818b14741dc409b88020eda026cd4727910086010804d0b9216fc34a83f280df041c9e5878101a9013603785bf0b92008402683f280df30bc007809b1761013e13e8656809b007465d85e103da013460686ed1931013662f8920804303140d481a501ca008402685f3134631ec0378c0d009e2f6c03583c700160fd44068cbb04163262027c02100de3034072804d1346013c63d406f8042013407280c5131e271431882f71a1e0fd428487391a31013e1bd806f009d0136509804c80df0534617404f818a1d1c3ce812a809b00840378bdb19c606a40d181a506aa0d3465d8137009a31ec16f82d1126621fa026c0211a2a01bc5ed804f19c603142a68d1f07b6013406f80e102ee2e9c68c4137804211a465d409180a604ba037c1a9034a0b8a010c021002a002c0d481a500d61bd2010c0c506aa0d7c037804b012200840b481ff009d0086072802113462592048c0e50042268c062835b06aa0d7c1a680911806263c4e282f718fa0fd451381f48123039401081a903460d7c1a682f70122304c4a98136812300840628047044a03140238091095633a2048c02101ca17cc48a83c880df0394010869506b60d541af834d0e9e209c31885090a7e08145238bc6804f009c03f4021804206a40d28a1300de2832010c65f077e039406281a903460084509804d009e038406f874f0e86205c96d81a718e632041db83f519121cdc04841a78346069443381a7021205dc1f58142834f27141fa83b71aa1013e360804e809b06940d3804d12b1008613a8a130e864b6c0008765004233146a981f703ce4ff403b804e8043284c3a788170bae333c1db83b907ea142422d802104020b0454d473783ee2dea13acc1104ea3012026c1a9034e25bc026891884eb1d3c40b83b90a12305401081f71a6104ae0b4812b16ee09d2360c1a90346069436089b1009a24b2360c1a903460694029805112350efe1df8a13034a251c3608c331aa605341f081f713951b0660b881702420d541a68bdd15890efe0d481a50e6e284c360806f17c21d0c96d81eb04021d3c40b81a9034a01bc0d1889f178602441fa83be913f04840628355069a2f744b94737858200843a788170a1206a40d28a1300de2f841dc83d317d5012600d80488deb005c5e346c1835206941718bd28cbf0f541f08d528b8b147497845878a464bc2248c52312e5013e0d481a3034a28bc4d2804f125111a60fb8d1e88cf0f546004463873206121dfc65f17d509d60b48274852b26e43a14225931e3022072c5c506b606941aa85bf06be0d341708225077e09ac24d846901ca0a542338cdd18e64da466b82d508c5119e0d281a7135a17646468c41029a27e44aa80cd13b9118e0a6848513f10a560d28d2f197631ec6178261135a05344ee40e588c611a411285c50b7e126c1aa835b04d60efc14a8737069a0b84072869508ce2fca072c1a9034a307c5e38c49184a01bc16981ed01c911a61aa8295069a0b840d181a50281119e5fb86f517a50efe11289ec852b08941aa834d05c200841ad800314220a5405f846908ce09ac24883bf1a02342465a8bd718ee30ac24282d712822cca1dfc587135a0efc60f8c49114a03922c3c97917a50efe0108509018a068c0d389ad0b0e09846468bf3077e4c9a248c35506b60a54135834d05c2008423480bf018a068c0d38ce31a5e32ec61789ad04c2161a14ac355069a0b842e2835b0b7e124414a826b113e34bc65d8d3d1a3230bc169847f0d81227e0848d691ade331c61b86f585a61214360c26115d508961aa834d05c20d6c1af82250e6e284414a86c1040a04245ed46c18b7e1714249854d0d8207b444f81091ade1bd4663489f997634f437ac2d31a251b060108509018a1b0465d8d3d1a320b4c503874717a234da360c1091ade331c169896d1ac10a5648e8ce2844b0d541a682e10346069411281410529153600a837b802630ba14ac22506aa0d3417080210a1203140d481a50a9a1bd444f837b197633745e98c730d820b540358bab052a002c6608973131e30121bdc9ad06f62f3434a8c7a86f70dec231ca0f17b50dee0108509018a06a40d2837b17ee1b040358bbf052a002c6a78973131e30721bdc0c506d6008428481a9034a) (q (ReplayFast.packedGroup 6 0x193c237847306d6206c527813b0d66123430e8421075a17925f8c49d151d2fbe0078beb895211fc99f4a4d84fe29325f4c0bf06b52f8625486bc8bff085c2ff895e97bf25b49d04bdd803206ca5edc36727511ebe15d87ae97af00e407d45898b1205e25e9cf6105a63dba5e8cfa3250a0ffc94a4bcd89ee1352498c20b1261220e1ed814d0026220a5e5c39707ea0e3a5e3c28516c12f0e2548c569783106c0994bbf85aa4ce225cc48d097211aa2e4c5c901d52eee16b8a589773001c5c2467f801e19fa5dbc3f50c352ec684a80bb22112eb6009874694bf16a41688a5f0fbd2eae28f891e8dd309b43744b6f84fa2dba5d3c2c1172b14242df4b31a7961e045694a5fa5b62cc2125c24b0bc9154e52f85531e95297e52f820b0422458a360c52b026504ee3598a4f0d3e0ccc09d44bf897e040a34ac6c10d2a3b5416a8ee0952f08ec11f86108e4b03ac9a181c688a31acc01485eb08a20ec2191c9590d45086619182188e030da4392451b8ad21c0214fc0bd0a35054e14f8152890b194c24249ff93fe2a5a506c0bf141902060068080840b02ec10249ff81ba27fa576c5b315d916f605e85bc97270da45e540878b3a021a527c647149d255632889548bc302ec2f04b7b800e174a173c0bd05cd2dde21183909307193c4c143098d66191c339830914e9165e34f85970d392dce10583ff19ea070a5b7c28122cd03a696e80e907111666351869d0c4227e42cc8b5189f204ca011c82700461d3a074d2c7270603ac01581c4804b04248a44023903e12ac011800f02123f62011c00f258e4e0c96e83890716009401183f5038a070c074827d0402059c03e80931e5d17161ed85c4967b0cd419780fa8e730b4439c81ea963f16542cb8632961b08347ce4aff85a22a6a57dc4470c652bb62e089f90516134a2a9c5531f01135e27c84fb0d3a03ec26b4aeba03208347f64553841a3d6a212c08d084a154a217c443085e15ee25e8132890b11ec23f848523f5101e2bd840685b71bec16d4ae9883a1bca40ec47d0aad15560fb8efe886b160421a4407880e155440e470f8e1e2ba48ba84ab23152ba625684af22d92aae10690be952f411c13f90528fd741ec31fc5d720fd10d62718385086a12ce25987f88aa7104c0994437886e18fa244c55309110a263f5831b05112486049808d047e2482545c507058e040c2c9813294e7131c1c74a618a3e29fa24bc4971079140e26384150a060e4a52ccb3104222ba43e34a578422229a51cc64f08e528ce2908b1f165528be0f68048945b0e641fe818494272bfc82d484b814e212a037c00f00dd28461238028941f1acc52793450e2e0a32506c54115a20f142e68415081611c4239819709ea15c40994a0b84fe071211ac4af050a08d24fec5d71dd118de0468637011d0c963a08319064a0c8c51b42db85b61b6a043c36706d2021c21449fb8e5a4eba3d2c72d270d1dde3d2877723b911ee802900b08f63ffa2b9c5730dfd27e62d985c109a927d64108e20878717cc1e140ed89a2193c0768612821f14d42d985af021d27b634f869d065a2bb2227c00300d2113c0384453888a114c04645838a26160c230441f881a0f1a076ca91277e02f42de82f901da053c2da852b077d059644d8b5906020592207c41f081d27962b6813293c312a422e430b8fea07fa120c5ef061618cc120815493bb175c2ec8e668e9305a43a449d986fa0dfc2ae49d78bae397a4eac3ff2659273e16984ee9397004400b888a938b130408f49bf9446211454749b984fe08d24d9c9b3002e00540088d9a936726cc6eb800d1d2d26ce009800f1b4d26c64d88e43001e40524d8c0170022376a4d6c5d9255d26967bf8f851ef626347be49978bae413a4c7cf9d0bae3e022afc5c10abd020604b80810e7d086e0b3849d020505760bf80bb043603bc119815c8437086c054808a930b09b4627498380062606263897988e6159623783951522163c2b2897502650fae17e83ea92e717ac51c85e68ceb1acc3238943071a2b2a27fc6b30c8e29d42b7867483ab13fc0ea496f92de000c8d58ff52372005c1e7913e86c71ee43f18a5882730d8c09c496fa0e602f48ed8109237125b61a38353043d068e5cc81a2907305240a18301107125a6200896787aa0eda48dc08b1236024a4b2c3d315f5065e0a18197028d25869b28f7c92b30e54548827492ab14fc2384947801a1d1a4a0c633072a1c0c9f741938672064a49ec7150bde18b21e4c5f307910a2614e81bd0511047601d811c881310d420447db8e5a0bac363938684331c4c3ed82189267163c21646959d761a54764472784fe313a358c4f702650bee00a833e857b0af4077413985f604e2153c2a70d611c963938bcb0e4924b692182d3236506562c98194857f0afc2839366832f0cac0cb41938b3e064a44dca7108c910262c08408824f049c44d49299e9e27f489e492185fa0ca4077491d850a12bc075491b8892092228dca8509920d5420c841508da146c1df46938d2620f2281c503088a04ca48cc17f01f5245616a82d11c5d227e2cc84d28e1f417483484a920c1162e164858b05a20b4c0bc8a730e1d21fe16882d3226520ce16a8a3c881f103c099480d888601b2298cb7303290f2629883c88fe7468c8e082d521bd1e964df91b708fe3fb23bbc77723791ce63e687378f3e) (ReplayFast.packedGroup 6 0x2fc247452f8bea339a247c52f091d156616b8490812302440f440c98f0e27c422e80c90ab1172640392dd0f121722628c4ad04fa273462880cd267d1aa6265861301fe11d43544be79e16175c77a4be397c62f9c9cb4e2d8a86226c2fd4e1988a600da331c6630e7d379e8d98a291c41374e6c291b49b5b48442eb91f889d312bc1428485820e1c92014c7b109d200a223dc47b090a11f490f4d8b9b16487266bc4c319ad226e44d857102c9365e18b8de2806f05fc01b4d958c3e47fa6c9c8512405364616092de852f0a5c02d435f84024ba201ac52d006a0d7a6a0c7150d6635026c5c47d2011361e25484ab21292846722898d1c9507860f08a109b0b175c8e84d8393523ffa6c0c4ab133135f60de81e6932b2ad425048518bde1c5442885be8a3717bc3268715132a146a6bcd0730bae41b26bbcf691ae3175c7b74d4f9a9e3dca0cac65105f2132429b846f0a6206a45518349032935be79c85d71e7935b62eb8f609ad747fc6b4c5d72449359e2eb91e29acb175c71b4afb8bde1c5457d893c8bff10042ff4d6186d60c5a6aec26d0205354e5ea91f69aa32e8c8d14d4f8baa3dba395c1690e5533a63168633163e33a2592c6b3149e2c9434e4d4985160bca28dc7150c9a17bc2df851b0db535162eb92a08d0f12743434d4185e2216e34e849d10b5086e136821a81f3100c10b80f89a7f0f6c26e4d3d8bae3c4269dc40314f534de9bc8e689a671194032889a9a6343f41aa91049a5f43841aa90e69a5743c41aa90f69a4f07dc98e4d23893a17823c9c20b15361e4c29d4d1fa6f2442268dd06d12be46ea3b6c28516c914ee105876c8a231d2c16887cd2675106e16889e287934c5c40484a90a210d5e2f983c9078e0f2c29d83568793106c3d483570791346680e83172031345e9bc8e4a9a2b378c40d8de08203059c0804d0fa6f249a2685d379203934269bc92029a0f4de48df4d05972246ea680ce291c5a17dc70f4cfd9ec617647ad4cfb94ee46ca67cc27f16c933d62008cf1842e1eca676c5d7221d33ae2eb8f4499d319042144ce78c961012671c281189d337e5a087e299bb2e448824cdb85022c4a40ac8150775335e09983a306bd2276263889c908b4b1c96e87150bde07140e1826d04020bcc422863299ab1acc3238cd719a9336638186c899af191c20283a109a2189c5274cd5874213444a14cd3a7864eea667c37f044922163a78884999b08341fe80f890b709b44f44421899602f4210847281f3216c07c463589520fc22f2c6350bc9332e3dc93068c6f1c1431b4cb5899232d255ccab90f690d7e1af83928acb132417c80bd0ac9331e2eb90f498b331640514cc5895216aa660cab515f932fe255827d13e132ee201821708d132c6145869e958309fc560470b8d6632c452746d7895e05cc3858b6088430dac210881b0dae293a4f4d2dd258e0e244f481c4996f0eb432085ec923b041c48e4cb3996643fa65ac64b017a15944ce435f86be0e42659c5d7223132c634f833328120a32657c64f130114b6296848e847308e402149e588862792656c4c9017a11b2654c3ff262932960c1809296a316345a846b18b1a1ac264fcdad1c8a0f5472a4c9d86960b8264cc5c10235325685c85d72129267e4cf814886bf12dc1af4bf797ee4572649c5d71669324659a85d70dd5323613e8c8a8e47166c3914c8b99d60712644c4470c59287e1688a1e8a6314c407e4c818c9e11c421c8a38966b32046438b3521c9321e16982d1224d32068d5922b05ae43d263fc1090bae02d490d4c7da6c24eea5c6c7b3171a028a568c4c9017a07d21aec35d15a112c605f8a6315a110ee21d84b098f70b5412b4bc1888a09d23d4c40d17811ca619987290f5131e663c8217042244ea63ccf4d041a3d720c5c0bd098a062c0d44a0d8a822b441e288a3141931de05e92ce98e7193c4ac41f583ea040a636c9a7028d319605e81a892bb0b7c072456d8ace15b423644978e0a125a380c701234a257487047018e02319416b920e8e0343c416991168cb31964182c30503fd167e2cf87008b4b11cc236864b0b49319e327850312851ca61d5872898cb0b5416891cc86bb173423841f18a6a04cc1e2835706ba02fc0f84c63803a06ca630c9a121f9317e57e820d259250a2506c4191419316643b878b16c115ee8ae93bd23691336266857a8c6f083412741f18c6e02e462e834b03e10936902870523fd092617291b4847f02e4124824d06b24d0201bc4651446023411f8036952b0b5c54a4c4985961662606ca91181a0e4a620c5d720e530f6798800f1b7d30de2eb90ba9867175c95c4c2f8bae4492615d1070baa440a54ac5211529309617290ee9843175c95b4c1f8bae3e8a5a7c015002e3a7252dc1b70fea18ba276c5d709d9280e2eb91848d8b175c90d46c183ee1b12092ca5b140604945a745358a6a1b02375c6eb183e0b5c16990ee983f4df486f42e585a60b92127c285260e093c3464c1d850a2a8260dd1b7182b175c8ed4c13a3463da410591489823387c6de820b1c1930361d381328c5f4e840ff82470c5d302610692cb26390af613480ee8487090c15e4c058016300e0db81b903da096c4e74bfd92a6029420e85671446024c0c5854a8fff12a43ff4bf7a2d214748af4bf5838e0fd45fa495992b21a6a5fac20114452fce199869a8843)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe960068ecc871f05a4103c2d50a461d5a04dc27f0cad01b61c783b30b7a026c0368d6e837f1ee43e68a5281cf193c263842d0726178c34d406d840e039c036809b0ca206fa1c7c09b05f30be47bf85d51f050be62eb8b2284a7175c74140e781ce01b404d81bf040f026c6bb41bf81ba09f431d89cd0392096c0dc8003003625e424e8ce681cf192c04d806d1a9e06b44e68cfd05a63cdc1308fac8137039c04d84c70ca201b47d280e7013606fc5c882e7216a175c3b541bf8136131c073865100da3e940738b911ad601b43a587b901ce2e4413e89e71aae359c2a9409b80da06fc17c82070e9e204c40b8253013642e41e99094840f0be40df806d0e961ee4409895f040e480a17cc1bf01ce194403684910bf21dd426480bd05f22924237852d0a1214dc0ca848d0dd204cc00d83a5071e0fd422483bb008a203c0e492c7141635aa3bac74b0f721fac2fb84a120e917e60df806d050a03743a58b651e6a1ee431d8ce31582215c0e4825b003600740da8edb03da346c79d8d008923124407382e704272c24109449180da0a140df84908a23175c87744918e961f8c5b28f350ab217e20dfcb9101cf0ecc2888f45037e039c28884910ed610043278565098e115c57090970a12148c4548a388ed7193c2b290908923039c24885108dd3085c3ba876b101e059c963894918ed094e3a1935716ca094c136816718ed17e6932926304fe271c80c45bd8c9616f2288c3b3037e1e1c07387eb0a2206fc073806d0e962184848909519ea425a288c1bf01ce01b461b85d7216a2ae485c41bf81ce06fc32785650fd606fc7a681bf01ce1244327856500da115c657906d0a2222a2248c64f0aca2c220dfc0e7037e124465a87ea892306fc207cba9143506fe073806d037e32d43a5840f0f724254250906c881f1d2c2eb87b92172128483942a3a02e175480d41bf80da039c0df874b0fc61ee410980bd277e0fd45708509195a25d4207857105460c8693485d524bd0a8e99884a10582051c3f94213a126175484741bf8bae176495b92b5149a4792073c1bf092201b41d980e71e8a193c263874b10c22ea48ff8401042e1ba45b241bf81ce01b44c183ce81cf01b424880e70e9e205c3a5886104260a1491792290802085c0df42139e6a01b2103c5d71e6a0a1491441bf813617e430c40e780da09f40d689cd0e861cfc5b2825b05d61d9c9c180e7135a194c0df863b13ce07241518207042606e40da801b003a07b46948e471df64e5c19083db109106fe2eb874b0f72273412d827d16ca06fc8f149ad80da09f45b289ad24c6175492d49ad84fa2d942acc5d71359124603684910ab2260c66891a31f5f1bb43e2893099a315640368491035a2604375455980da12442ac920323462ad442b4a1ba40217548fe45598e961ee413e85590c96273412d81bf10ca259e56091be90cb000c00d89791fda4fd471045598e961ee44e6825b04fa06fc7294491892221942eb922b235615644c090f490cb124403685d7035a260459a449180da12444c3874b0f72215c5d1449180da219409085110bae2cd424891e890cb01b43a587e30f72259c2eb886523ce0b9495c486584fa1cfc9c180e708ae338c41e8857260e286c12d82eb10ca3344103821303920a8c2ec939703724e0400d8e2704ca4fd44bc496780da1d2c3dc827d0c96259c6ab85d923e106fe10581bf0dd9259e4e6825b0b9a1d3c40b874b10ee1ee413e8857260e286c10081c9037200744a083f50bae259c76c4fa58e9e100410b8b6510c61ba2129c40104a53e7e8df8f538bae479a7a7c5f50ba53d361d98f45898e10b45274ab98802085c55c85f6885b193c26383670ba60e54548842c9e6b2d946b54ce799ce175c7998c551b8931ce28285309543217c1ed813d00f64ff24c3d2290bae480a409d2650bae4ac2313c281154110b62cd8627085910fe2918ad705aa204c979888f087d180600e83d689e311d4278406d8c0201b48a449698bb2465a300c5d722a201b66398b9100da3d2c8b091370aa6458c3a5874f130e100443088170c0101b65c88ac90e9e1d0c2eb881726ae3d448c78211130e100404d8969010607b41e68ecf012a00740364c7398e63d1479a905b196a50427a2c5d71e6b1d3c40b8c731e6a418c8ca90d31e874efc1fa8ad69e6b3d4407990631c2a4efc2a7885307ea2b447678167010131ce6398f350e8e1d0c97992db1e7a260c8b482d315393cf68b48b6f16253cd689b8c739592175c79a40f381e631ca79dc3d516f13cd68ca82d30e962c4c3e687e3050207a412b919303da096c4c181ba999f0f545224c7386ce006c0044b5396a6459a633c5d71e9515f61aa8c66880f10cc20342418e2a090218cc3190af908de3238236987b0dcc6674a97898e31ca394c59b0e510d4e1a98a96885f1654217429f853e4efa491c5cd1245108632784208b3f0ce42cf4b55939630f2318c58d0c6112c62a084b0941f0dac5aa44b98c9e12e2043c449010d135e2d884d68fb71924507457d8afa1f6a545cb51151528b60088a2c9e5b192c247897919af12dc66b485585aa215456b4bfb97f645924c0c64f017e2602788cac9226d3c1e8a48ee18bae454224bc523092d394e8de85d52371339e79c8f3118aa36fa4f8c5d9217924ce60c91688f0f132454893bf017a24cc2d2842c891f) (ReplayFast.packedGroup 6 0x293456c41a5834a005c8038fe1092a3fd20c8c38301ce0d540bb80dd032e03b414982230322092416790c90eda34aa167c07305020b3c1808c9315750c0610b820b1a5d0b3e86d8cdb218d0926008801508162f741808e091bfa0b946ff419182ee039c1aa8191034b1d2c3dc81a5049226f49834249a26a454c5e09158834b0a0454b81a505a215f48a3419182d209241c180e706aa05dc06e819701da0a4c1118073002200540c880f31c7a21246088e1f050a0b5c55d419181ba0a4c0cb807305020efc16781910b0a16921dfc0e717ba245452081910b0a105453183ca849305dc0738355112a03740cb8735093a0e0c07682930446318c1df824921f643246958285137a1c14561424981ba065c0738c6306aa05dc149838301da127439a83bf08160054124440b9d723af476482e51d750efe0b482cf002a2abc3138c1d0f9a44d48a98b7522b10b3e03986951d9629020cbc0e706aa150450680bf032e29942b6846d081610541df419781ce02fc5068541096e130c0cb85750266102c225839081db154c06e8293044601cc07686eb059e1cd45678abb0d0a2b1a124cc93034905de49380e681db088c2a9867d135a1ba486590df14e634c2073c06d093610b4124806d02ee039c0768d1a81cf01b407390aa82ef10b412487871b7205dc0368b0b0bb22d5483e8cb524292d566398a4d23a92c2e2168249161510b6124806d211632d46e342499b7201b4079817716aa0922073c4c70c9e260c7a2842d01ce1a6c0dc87f50d7209aa5aacb551b6e0b946c24b55a3b2397490c820b0022279a124cdb902ee01b41244b0b82ee01b48568cb516152d1e2ec85d725211e1e5aa806d02ee36e46b3878720fa32d46c4478780da36e40bb8b551ace2d1c6bb8a4d0f0e42ac44e85d9215135de036878721592d1e8378cb5168d359e8458d6701da49325aac06d01e605dc6dc82491b0a2d540088d7724261db490b889d1b13176490a4d7785ca2adc94c4b559cba0b94719417780da0b9c1d48db901e62e440368b55130605dc6598d891aee469c7198b39242535de13e8d770f722d0472b89f31c45371e92385d524952d560368b551b7b493468dc5d725252d566dc8b9101e601b41428d770f722d5468d8e331732400a68dc06d1a3636125aacb5523f136e60368a81950245726dbc5d7242136268fc924913e646d26bbd30f1aae474a639c653196a31cc526906e9acf47e49278a4d236909268fc8249249d353e00b80151d3534a600b876c9a3701b41058a7313ce005c8154b55a49246d4539c43f156d15f65b291ee8a5714ac2be8a730c0e2d52680c40b1b1133f62ec917e98e70d548568cb525392f0610887449777000c2648565152217f49df85cd082a0a7c2a08c730a692d561d18534959b190c5dd4a9785aa069236ed07b0dd6480c36e93be94b3175c9594a1985a22a0a4b5d3bf05a61b761fa8a588bff0b4c541449b9ef6175c7c9444fa492175c94743a9959a422a1c7c9cb089d0c8e2ea916085ff3f0c00b90ca85bf46ec00b8ff685633f8c00b9162832b28644cd406d80da0bfc4d98195098e0e3c328806d00160ecc1b383a907262a441ca831705be25744b58bc1152e126c191866f0cd60ac436e42ff832a0e3c03683b305fe22a41d9838f032a0bfc03689cb071e0654173817718ee2d546688b91164617fc227d019001e391a180d0cb002237ea17fc177098e19441b383a9195e0e4c5488395062e0b7c4ae896b17822a5c24d83230cd61b749b7830105fe113a67accf5001e004c6d24cf59baa003474a4ce79b8e36e46db89f31b75338e009901895533bfc009901c946b3f640098ecc832b03cc0ca49ada40643bc8ff9149050a2aa24c0cf851e823d6c2a992ed1e951fce1058174887f09fc21f46e996de05a451a4195871e01b44d98b5511521ba405e885303291ba64e58c7716de2c8c4e586e9087f002c4d68bc4871f0e3c26384e7071e193c263806d0fe622a44c08cd1087e0fd44db4cd1939638040078fc898ef272c6f6800f1f6d1ba63748e209647272c707800f1fb12ae643889ad83da195a1c7cb23157203cc1c7452d84160b4c0ba44919d4e3a945268e92871f01b41c784911366214c29686eb135a43bc60991a3240a190c9f249ad986e2a248df91c104fe26b261bd10b2212293486f45f98bf2003476b449180da002c1c7884909220e944298c770022432c61b913698ef37ec7058c37a80a351c7a143a593960e947074a8984160b445b4826d18ee059c3218a8896470e3c584c4c909cd0e3e079838f15732d54036497d9ed200446de438f80da0e3c4be80f31bd6003c7da497d81e625f24d6c52326622b9c3ab87e300fa351c56b497d871e01b44be89ad212a00446fb49ad801609fc32b81ed178a41b40088de892fb284c1c7c0f3071d25e690180151ddd252690180111c750e3e1c7806d1153272c718800f1ffd2126706801122910e3e079806d071e1fce3f9897d1c991fce0078011203d0e3e1c7806d05ca1dd64fa876b80221ba60078fec8bf3368c00a8e208b7b277472285d51c9114de29b8db10026378a29bc00d001e3a921c7c38f01e6124603689cb22d10e3e079806d071e12444e58e4a892301b4007801120390e3e140838f092201b44e58e0e8a5b272c036449180da004400784910c023f22248d37b00d9)) (q (ReplayFast.packedGroup 6 0xa4c03a8073032a075c82890c105a24f8497685d70bb22c143f187df04121c1c3cf888d0272148c85341398eae05f409781390d9d075e13f93bd20aa0b4c3828b04832f065c0d1c16f0425065e0c88197214e4ef46594197832a065c06990b4832f4ef44cb4195a1224ef482640ed9af200d6073827f01da00d41eb816f0016065455b8b13042e176495d403581da039c01a81a303ae03cc0cb85d9225215dc73641d7832200d429741a384fe1bac573820d03ad00d607680e7032200d465993bd089d00d613f8035032e15640eb4197956e002c08c4035807e00d4001811901e6065a08cc27f041a0702076c0e704fe064414980ed032a0afc0ca816f0afe068c07985d923d647cc7158ff902321c14083897e83470f5c005816f02e106560b781a3007d03b60ca80ed0a5e03cc2ec90e923e6043471540ed81da46ea0cac195181e00fc01a80030bae3fd400b8ac0832b194413f80f310ca1dd456040e796a6284c78880e7032a0f5c0058f3d07ae002c0b782810bb22c4c8cf41959e22039c15f828103220a4c50f8073160a0b3c0ca82c6859f45f43829182832b287c41e87e31a8e2d040ca870501e638720cac3b31c2e2bcc0ca42c7a2c61c148b440e7850200fc073816f034729242fd8249093a335c2b882c110ce20f40b386e681cf068c2eb80f301cd068e8658fd905a2068c0798e0e857f22543918394853f09f44f3874704021e2414ed42301250a1e1e98a4481cf434c70a80e71fc1092605f8a490a8617ec0a385710bbd085e589926683e307b45a441d7a20a0b445cf887103da002c32b40ed81da437a0d2c1d71691065e0699121206a039c73241918afe00fc20c81e5029e34044cd85cd098607c20bbc183029105c68de8abf1fd905be05f8f2d007d03de5628c17102d03b609086eb2382468c24b91b481cf0b440d1406d981e394a01fc06d01ce03dc05e84c901e6153c5dd8a910bfa16d429a8531195a2a9401f81b880db01b407380ed07560d5444e82f881db03b4036819719d63d02076c06d01ce0d540768f711e9205dc7bb80f312fa292c7ac40ed80da039c1aa80ed131d04962eb8f9c81db01b40768d6f01e601b4073835502422604673810d1eaa2bdc7b2410d85aa337c41e40ed80da039c07689271eae27cc7b340ed82ee3cfa071c7050d2501b603680ed01c6193c2b28197132e4132071c0ed00da05dc07380e3021a03dc66380e701ee02f46318355024a05c4617827f149a44b40b78ec882e343ac87381911d7505be00a8b64824b436486d90c712d64352086c19720a641548259049149a411a071c0ed00da05dc07380e301ee432c61b90ee81ef1504451829e81db039c1aa822300da05dc22b8383024201cc07681250cfa131c3278565031e043482c906b2102421c4de855105ae2b1c51b80f70f8e05c40b792c7096a31bc41b829d0fda0a1a086c64f0aca0484263818f0cfa039c1aa822308ae0e0c0d282d11426082c5b48aff158e28dc136826f002e00440b8869f096a20dc3cc810d12e203cc15f41a58cfa0d541c1905720ea41e410b82d515ce2b1c51b826d02e21a8c25a8703106a21a40d2874f136a218c2eb861b0c2e0fe43ea41a5802e004400a88c11bd22f74754412581da05dc0738355024a02f463181a5174609248ab923512f226f43a2424982ee03b409281a51746039c05e8c6306aa09244de82c7159a50a477587cd191e4022163c0e706aa06940bb812501da2e8c12480e7017a318c778801506aa48c45dd8a508493454c5669158834b049407380bd18c603b40bb8355034a092454491991da6084400a8afe8493125460c8acd01ce0d5465a8968834b049407681a50bb232d48f841a5824a039c05e8c6301da05dc1aa81a504922e8400b80150921092665a8c06834b048416a8695228e47bc0c8c01519f104960768177024201cc073835500da0a4c31f8223024a0b440c89069218a082c4e8800b02e9064624a8a12824b415c83b907520f209fc10b82d5157503b6090806d02ee039c1aa85530dd603b432789830aca416c836817520f503b609086eb01da04948ff91a30dba4812092c12503222a248b34191892a45a45669162824b44dc6a691be81db416c8369095092a41ea071c197209901b60bb80e701ba065c076806d024a331c092845701c6175c44c8b3521a6005c0d640e38c9e131c071852b08dd049686590df184a442a036c0dd032e03b4263864f031e039c1aa8177044605a40c880dd032e131c327818f0cfa01cc073835500da115c1b385d7125e0e542e98503058e0f0459a8a5508d624fc2b8856f0e521d0419285250249064611180730aa61bac51b418f928a063c19886a281db03740cb817701ce0d54076819121b244ac875913315ee43e20c8c17701da06440738355034a000c124922f235e455c806801714a10926167801704910b3e7f38ffb05ca41120d2c17701da06440738355034a48bc8d79157246a0b5c4f1897917ba25220d2c0e706aa0694124c74b0f7209245c4895f257909268cc8a19228906960b480dd0526065c03980e7002200540d2827d04921a546388ede8493039c5ee83bf122a1cd452041a59c362f747694191a37e459c90182e524d903b606e829301ce0d54111819702ee115c1c180ed0322175c0d28249219234ac6948fc684930b3c00b82ff15ba) (q (ReplayFast.packedGroup 6 0x1a422b2c523158a1e8499340d18a422dd410887cd0f961ce498b92f308be034463d45598b1e151a2a8c56b0a8d08fe11f8a22883f0dbc9e443e587ca107a0b1c36b02c50a464cc829115c114de0c587688a6b02fc2a08c80889f0ffc22782248a6330f444b452f873211f462b452b87fa2be2067c0cf165512c64058698858f1234228416b8bee05ac163435d86d60024258835c8a4b192c28cc48d0a31140e1b787c725ba4dda238c2d708e113d61e683f5078911c64e486d0821f1504238847309ea136c2ca810e89cf0dac44d847089930dac71644c78e220212261c1f325d510e621c847286bb0dac2a0817f1072226c1ae44b7841a3532258c36b0a8229c4699815f09620f1425d87a8896b12a425a421b843604c225ac45d276e207a24bc74f101612a4a068373267d12561d8824a864b09fc192449187fa11b60c2844f86de3002071c2d301c5112e0088462887f09b45f840918a3e00344a3898b09ba1e743e68090886f0ffc216c20b05290436257810c882b132c51c4411a6ba020a205c9ef0ef10fe6169870510290a56006829487df4b8c43d43c1829a1ce21dfc2d310f50ea60fb837b85a6262c377428785aa0a1a1afc6bb04950c9625480a2860309f431584ab0b910bfe4fb8b2a85cf1acc4f642cf895e18da163c40319e10afe2018628853b004c5f542878a424ce2140c00b0cc508fe62e8b5e842f1474562420785a605420f8c27d0381075e250843f1569068e5a18a3e832b24c437681c903e1064623e82d51465054613e8ab881731d4450040a994d642ba02ec9d902a100fe3f28c4c806b00d4264803f029e017405c80a9196501760ca805c8153065405c81a3015236248fc40a9807e00d405e8caf09922d7405c81950346064405485d925364a5c9de91d4832302e40d18cfd22b902e605c819503220ecc0d18ba8832300fc01a80bd195e06441d980b9032a068c0eb805d09922d742ec8207225244bc898827f12a243a2103c0b90bb20ecc0ca81a3032200d405e8caf06ce50041038537042e4afa103c1d704fe02e42ec803f006a06441d98195034601742648b5d047e059c10392bb277a47ca127c017002a3a3a05cc0b9032a0ecc0d18a1a847f00d405e84c906ce03f45688c65100a32b205cc1d7032a01740c8803f006a02f465784c916ba02e4884910b220a09fc4a890de8173065401a80bd06ce50040c88caf017249b429b82178a46190c57040b983ae065402e8191007e00d42648b5d277e0fd437593310fc6351c56b9267277a470202ec03f006a02f465784c906ce05fc23285e1151e0acc147834b065e0c9c049808b00ba104405c41d78766075c0ca81a3032200fc01a80bd195e13245ae85d9233e45548ce91970a9e4efc1fa82051566435a0fec2d325ed075e0ca8191007e00d405e8caf09922d748b4916322ce45242a793bf07ea081455990ca8347064401a80bd099200fc325899d08de18c43b4817f0351065e1368a8e832b2c2401a419185ce00d2054d24d0af64922038c7e116ad00d601f8035098e193c5ae8071029e0d9c7a74071806a131c01f89af181a15fc5488b5d130626dc327895d06f615c44f28191037201c432c81b680e306e40358071015207f4386897283230e4c4e181dd0bc60a3438b869a82fb2c8c454877518ee0e3c4f98cd082e300540098ffe82df053403741398a460b5c4a7410d850a3162076cdf30bae37b2039cc0b1df100d601a8987006a01cc3f540e796e221bc21b4073806a039c01f807314522d7424e80ed050a175c71b8c55200d03b61428e3118aa3ffa039c0e7006a01cc0c880ed021a04e490c9213041a176498392150f6a05bc96d8551196504e601a807301ce03b40868d6901da00fc01a807301ce0434142820d260e34943dc87b50f6e07b46a3885d10ea04e45c680e701da083498387b9006a01cc0868b411c7904e6273899b093a0fd405183b7079a0f545ad8ef0821b093490291ff041a4c1c12787b5093a21741f740ed806a3542073c0351e0d01ce7838d51172201cc07985d7244a38dc1068b41199501ce8ff820d01e64c1c71887b917323ffa01ac0e7192a00d4073807304fa2e447cf80ed07ae002c5898c3324d903b601f80351452039c039827d17223e7c07689cb162630ca076c6eb1c9606b4007901c81cf064407683a9007e00d403980ed172235e40d1827f021a04e42eb90bb01ce413a09cc2d305a24152086c6eb209a425c073c52301cd03b60398035172203b413f803f16ba1274211810d19220f5c005829e821b2d7424e8423107a2da43ee820127060a72076cb9104fe00fc514838301da0f5c0b7800b181e05c2076c0ed0bae47a4872810d1c4d03b66f386eb0ed606b2039cb5300e6284a073c42316d20d7c3ab4073807e00d45ae849d1452064414080731722039c8c18e13271a1f749c18b611fb9039e140803f14524f8c211857f01ce0f5c0b7800b1e7a180411f808f04022da41698c1881cf287c41e87e30fbe351c0738b411c3a37ec1438e1481cf432c8b491610a4618245224073807e28a489b8e0b1722451c08690c702de301a01ac035192a00d40738f9f10262adc039800b07ad01ce4f98ab7221203cc0088e06806b039c13f803501da065c039816f027208344f890908273500c51d909680e700fc073803501da065c15f819104fe) (ReplayFast.packedGroup 6 0x4d547da826904ce2544797425384b6272c1298969147a175c1698f2084a7096c4a2422f86e6272c129822f13fa0bf623e825b182e1d1c4138781148e036c284814b0d52051a117c37304a604844e58dd51d2a0e643388fb5045e3cbc5da826904ce2542117c3990ce230a4616820b045e10444058403198a1764804900d1726402a129c25b139600f44a2847d12d2094c17082c105a63adc2ec89a104d23ca2170c25b04ae4c843f185090f06036c0a5814702860bf40c182e084a7094c74585d9057e26547948f2517263caa129c9d104a525a623e8c170e8e28f4413878105821a4c5234945939625124a5c5d71d3d251651e85d705a640ea419ce7913a23a9a1b9c25b13960dcc4a288328ed711f4523876b196614748764833a3c246a441990e2928b25147f591b11c3e3b5486e847d16564c2c4a349459396175c4a2847d166a439476c8a3323d125167e288331ff90dce4a2897104b6252c134826712a225a44e58373139a41c21b9c37304aa09f47d990791d5241bc315c47d05f7147417d43738fba1f8c96e8973197e0dcc31549739bd2262c754497197462514607826904ce254460a896b807a31024a8c9a1193a25424a2c25b128925a67f591a91c3e2074835495181de06044cf83eb25c925164a285d71fea476c8d5907308fa32fa4a5c5d9127125164e589450fc6175c7fa91db2356389c76c8f6108fa09541cc802d18ad25164a289498bae3b624a2c5d7191e3fd249fc1b70fea1d7402045f98bf206b48364729a1d238ac8f98edd23aa0f5439d8728927b33343e345d386d6174a447c0352135223693585d524c11bde1ff84012479154619d814902821c7c2a846b78d46052435b8aa68c2b1f3c7c244e1a12e14b479c43bd8e8e1d0c16992f325b62a7217ac51d05a607a430a83bd0f99049e28e82d303d213bc30a87cd0f964c5c447845f07e21b3c2ad84e10c060bd409386f686f73bd48fc924f06f63902326c64d280a147c1bc8c6887c7176461043bb8a3a0b4c12b84ef0fc61f7c6a392db111a03141dd88a70d9e10cc10183e2927347cc8ee91d51dba24be1ea851d002a4bc244cd1f91132468a48ad269062e498a460c1bf07fa277a451d36f064e2d340a1404d809a06fa347c20b0d1d22768d191bb1eb626e48df4899837e20246a393da912f46d41fe91ba912b47e41aa91fe911309ec2764881a48a0d54929486f973e32ca434c27b1ce5219e28f8b43280921967238e4b277a380242ec5f91dae46e469f90de90931fb48364839869e06da41bd1f115aa33e47b14835932a3e3a250d25709423df240ad23b247a349c7794805821241c23f6d08f2122349c75547eb837206dc1828bdf048e24f23eac21d0312022a326ca0927b918be932924d2766497a080c5ef0c921c543598101149e1a741008b1f04822bec214451b8bde18bc319871b069d0c8617c81d7064109ce38a864d0bde09cc28d81ba883f0ff40df88091a8e107c1c347cf807e2f823dbc01514a11ed663a92508f430be43d0877916211e863bc8c2a8f33350c3a88a528f130be4109820b03e11e1e1688ab88ef30b443f94771a1ba06fc87b476da38e482c7c59285149a4a0a3b5d3dd165647623b1c201137d1cd60ba87f316191b261698a2a8d53050c17e8a6e8b8b00342e24065800601921afc5c106bd139e05d84e68277191c09d42e981760ba21aec0bb06b9186e01a8c7e816b00d405a4589817a1aa2298c6471649143e2f9827a89c710041058a83156e1d2c4ca853b10c2162c30d44c384fe4c0c688437d97da209c48f418f8e6a063a18ec9fb0d9108be04b820b0ec61dc46a187510062020c03f8d57190608bc0e6831d09861622112d35506fa08921bac3ff0a61040632487150d662c9434e83f5048100be1ff8294805b127413680010ebe1d0c9ab8097005a0e14018802f037a0414080807e805b09b400680010ebe025c14a8081037a059c1ba802c88770ffc11289990e9e2b842bc84e3102e143c21d812a88231a6404b84108ba7193c2e9409185a202423abc64f0dd11d062578881107918a613086288e7346dc98d91be8e53205c522472587fe217a391c6c523f51c4649c92308e1b02fc0d9429187fe0a4237ec6b30c9619cc18486fc8e0f0ffc57c413787ea04da377cd9524091ba61b486e78be2174a36ec5f1141d1b462018698857f1cfc984874f10c6202c201821115060afc513861b0b160212231c3ff08c5086e3ce92f304351a4e2848c6c8873192c21c8ade84374c2c16a8521162a086c12c42db8c920b6a33fc5d71ef1198e2eb927080cb268c2a280650c8717cc2a289a3143a051a1a2c097052a079c03f81ef068918de23a80e48c6338d40848e30898f1d0c9ab8a7f08021424263462988fe19fa313c3d327910d0e29183428bfb175c77145e3a00e38dc1cc888887134b141c48e29073246ea2efc5d71e4112ee0fb894a85d329242fd854302fe132426284bb05d1019603281468b9b175c95345c98a4629141e68342849b0934901434380060b5c49c8343025d16d625484ab1d6916961ea8a788ab319842ac41b1820e06c2034c069060e18422c2c0a70032196a2bfc0a7003201022bec10712f515ee1fa808e8aef0b5c1f745758a420b5c3e74135829204d40a1456f895a18da20ac0bd08290f0628f83c08adb0834392456b88fe)))) (q (q (ReplayFast.packedGroup 6 0x33401942b39d463a3c40d8b9f1d4904b62f88f1b08363b1202bc0bf0a8217642eb805705da14d421c83f51e523c9c34c82d31005015e2f88f211e36274457b8e8306ba3ac2028c9cb01da059402885d70732112c43983f5093a299480390f500ae2ea432584730a122cd499c4057829a1d0c3b387470f3a1d2c00181bf1f5e094c1e583c70a120f3499c812d00ae0b5c0b38095011a3dda129c5f1244901462eb8399182e1d2c39f88010fc61d8412982d10fa62e1c57f9405147a09640de8033050200c40288fba819b03341c0425388960fd41cc8873093a299460b88010bae05ec1179126835309fc960417b82423f4a0b2c949104203b44e58ba302ca02f400185d7155e0d8c83941658732175c3a5844b10e61f8c1fa85d9093a29940b28b35266105968f2864b08e6479c5c9813a81db03b408489d701da04240b2817b182905960768109035205944eb89cb02120e6417d84330d8905960b280ec835303b408489cb02ca1b140d482531bb506a6076810902ca1b144e581a91d3a094e1b0825b04a506a6084800313961d2c1e79405056620b20b2c109182903b60b289d702ca03b40d487d1111611f44e58c170bae4cfc4008e55193e0f720d4c9cb0bae125c2f983691a6d05960d480ed02ca05ee69e89cb073205ec17d8c170bae112c4398817100216041bc838106021b121bcc3d525150c063a5848109060de435f8d5f251613b46b18a2d07ee0ee46a287fb0c3e20ec00294050a4d0bee74e8c39186a409c60b83d508da21cc40b880107020fdc2ec8489077105ee36289cb0bae112c1fa86f30be60da488d8b9f26f24a920b2c9cb01da06a417d839902f60c0423e85d91786315c24e81651dca3bb47778a2d149e1c54775430187323a548018c170bae0f54439881710020f0c1c0417b8732272c220847d0bae05ec5f6844b104e20045238381076a3c2a0bdc39908fa315c24f83010d7e305c3a3844b104e20043c08a470702067c1da83df1aaa1a0c1688aff029a05ec0b0444192960e6460b85d7089621cc413881710020f0c22f8381076a40a21e1c45906f20ee481443738bae19c217dc2fb08fa1d3c1b942fb8bae125c2f98369152506a660a80ed104225241cc89cb0bae06a47fa847d17da25120d4c3991fea11f44a38c172616112c4008a4707ea0e0428483cd078503b607686c501da0bec4e581a913ae10ce1598d3c845f0b4c1178a3c86c3272c1b08e6305a627446e181ad153637c4100820d17fa39821b0c5d905663c6478a82d313a23a042198f17173e0d8476144339726191c789820d15ce1046136840794ea07545a54361873209fc99887410fba13d475742b38732305c12985d710024a9c117c74b0fc62cdc3b082d3271a2a6c68981bd0066256c028c0cd00a20e020d4c9cb1d3a376c81981218732305c2ec889302ad03b607689cb135211f409086a9182e209c0b28a471c7a147471941658bae11f41cc8c1710021bd41c041219396359428b89fc81db03b417d89cb0822048423e825f04ba05943a78747104e1e04523819f0352086c6698b2b1965086e704805d1cb906a699f84a5093e1d2c3e6874f112620041cc844b07020ed42198cb305660b444f18d5b2676101a0b2c121139600f40d4821b1b66367c0b28d9c8437175c70181911cd506a623e839918ae127c2eb85170d2a3b1457f874f13c61d1c2258801104e082c3c08381148e2cac0cf8bf9080d04864e581211115059610d874682430e6422040ed85f608bc07689cb0242059423e81a91b52334c6d941a988fa305c3a58361267e20043f1849d035239741ea83dd88da09961c2838083532744669938d1b82065c6f741659bb237944978d9a8243272c1cc816508fa17641808c570bae0484790849d1786272c16989d119a606a473f8f0f1d5a2d2c2f0850114e904861cc847d18ae129424f8121182e25a43a3844b104e2004449825f04ba1e045238381033e0f541ee82b31ab61a0a0b2c1651d363a9c669851d0e9e0de424c41658732305c2ec844b10e6205c400889302ae40bc6258c4707aa0fdc1dc84890701055e39f87610e961f8c169938d187628f454d8d1304ee09bc10181bd03e60994019938102ad03b617d822f13960594076888a85671d2c3f182d3271a143454d8c3b04ee2c62076c7d113ba00f41b48c170bae125c07688271cd639a452389d114ea142444d8dc482cb00f44e5839912a211f42ec8c57178612742eb851702c906a624e85b51d1205fc10285e1151e06a41598505051e0c9c597416586d23c8478f8f1d1d62274427f8b931d0604ec0b2451788fa305c1b9c51706e525461cc89cb0883176424b874b10e6175c81b90390fc6127481d86470d6611049c642fb85f6305227ad2dd258e2fd434c42fb9292309c23e84f512a238bc17d8e2292a3175c4e583990e9e2516400865f070113d661389cb08fa175c5d6930b148e142471383738e9e20041cc844b09ea0e02117c25b06e608bc208c9cb0822094c4a245a785a2169a4a2d2231dce38d487982d707de486a208c9cb08221d3c3a385d7104e1e044d4847d01b643d40a68b2b1de110464e585d7190e28f2117c373045e1b1412d89cb04a728f42eb82d3254d08be1b989cb045e094c208847d05fa1aa67728cd31de119c67d78f6e8823272c6ea8e9520060e641ea8671176a) (ReplayFast.packedGroup 6 0x892050c0010efe1d3c2eb88010e961f343dc80a1025611f499f849d16ba05e4029ca9b0386071c0f3825101b2036c0158053070105e61058fa28257175c01a92a681431d3c400803513a20284117839716ee3e5a073c9cb02562f541aa803507661d3c41385d7200e039c9118ba52462291c0f2820d0a1208c47bb40e78bae0d5401a8179037a33cc677921d01ce48820dec74f0bae209c1aa847d148e4cfc284849d029e094c10681bd1535094e1298f71041608c6150829482f317642eb8355006a05e41068a9b243606f63a788270e96218423e8a47267e12743638bb7072905e61b4922d04a6206a073c74b10c21f343dc820d15fa4c743828a9b0f66072c0e681f30c2e0b34073412b9396033409585d7166e4b1c1aa803502f208940de92ad03524aaa0dec5d706aa11f499f849d029e4ae413f8995037a071a112c74b0fc60b4c0508a9b26620834954417986aa00d40b292a70e9e2004413874b0f9a0d5401e847d148e4cfc24e814f217605e454d933b037b08347d4417985a20b2424e814f0af20ecc1d0848b07ea0e5c1c083df0a5220fc3ad81790a763e8a0b2c74f100200d4169822f014206b454d8397041a122c858412b86aa1d2c3dc812b026e0b4c81f81a9208904de3a587e315364cc4106903c8257175c1aa85d9207604863a5889105a6055c0d68a9b072e08342458fbc819b272c06681210bae4a143a587e305a64cc494141219396175c942874b0fc60b4c9c681ad04ae344c136825b03da06ec0da888f0006132c30980ff05762a8a066c5d724ee272c2eb90230bae4a14050c74f104e291c23e845d0af200043bf819f10021d2c44887e305a64e34117850d04ae344c61d827704de0e741cf825f03de1ff2040c9490066272c050808123623fac8d391a5006a2c3c8d4408180660334050803313961d2c3a787e310ee209c40b8121026e02048f091cf23be0f541db8ac504fe4cc41fa86c727e1020605a89cb0e9e200440b8827025611f43b5845d093a02040b293bb23ea314483c4165a0de31448eb40819396153c1c98395040a07d41cb83f502ce0e0404083d51eb904de3a788270242176449c81651fe6335409b907102f7127413e8c5482cb1d3c40b8827025611f422e849d026f191c3a587b919aa1acc527869f04da08c41998c4f038a0a3412d81c906a207fc0da412b9ffa085c7f84121a38a3fbc8e68ae5238503b61d38204814300cc05080cd806a29da050cba30bae476c4e585d7238e02d44b5854f1fea11f499f849d029e0e540fa83f502ce02047b0403381da272c01980a1019a368c6d281211b5211b41fe8b911b5d048629f8be91b3e2e1c5cf8d9d082a36c2066c0a1006603b4066812b024238cc5c88e39276638da090c9cb0e961f342eb816502421edc4b1800327ee32ca090c36b026e05ec1688b87173e4ce42848b91024105ee5c88e0482cb272c52480bf093a059455b93f71a7637bc2648dc082cb2e44732412b9aca272c2eb812a826f373c6ef8b9f1b2d04ae3a587cd17d214fc70182d1170e2e7c4b1933b024202946e240cd9042028601980ed139603344a480a102563b945c88a2d1dd504ae1cc88730bae1274524874b0f9a04ac5168b911e3504ae6598b9112c63c32066c03301da272c09581370bae02841cc80cd242104de05085d7073203343a588730fc612745248cb305a22e1c57f940504b2000c0de93cd0502142499c8fba825700cc07689cb073202846c280cd87aa1d3c43988171002127456283810a1218da050c137089500ce01980a10fa220846b289cb182e175c40b80cd1caa0f547358a451c05033660b8817101603341ea812b1cd61d2c3e682d31626229c0d6826d040237144df8df2824337d420a8e6e819b1d2c3f18e5d05a627449c681ad1536370413687631bdd028601980ed1396033409081650d2a27f41cc8be70bae3a7c23682250e96344c54d8a3d07ee1f8c114825f04b207e40de87d70142256a0b2c9fd017e0e644e585d90e9e21cc40b85d7093a2f9c1128f1d0c9611cc2378509091a0ee44e58f211d060b4c10281ad12c904864a480cd819a0e6401980ed1396175c0b281210bb2115c60b8873102e200424e921107aa2b1402b83810a1211d4235864f0c9648cc257891682430e640bd8c170e96048440087cd0fc6000c05e822f079e2cb482a417b8e9605ec090800328090596066803301da059405f83991396305c43988171002127402b8db682cb02fc4e581218bae0e6460b8873102e200424e8057024208bc94a4121824240ba066c03301da2e8c2eb8399139603343a7874b10e617647fa881710021274394864b02ca000c05e836320f241bc667904882cb015c23991d9196614245df40cd8bae0e644e580bf0e9e21cc40b8801093a474402bc3d5158a13c41c040518c9604ec239403381da272c0b2803300a236946d989d11b32015c6cf8b9f1b62175c09685d280af15041ae80a51b3a2bdc6d7405182ca00cc0768d6500ae0dac4e5874b0e8e175c2ec879d00a2380c1688b9f280a000c68a93270a1210e46408e7280af272c2a080bf0e96175c2ec87e300a214d421c8e751ce609fc9c640518be239ac57a8e648067059407689cb00a227f41cc836b00ae1a542ec85d7025a0acc7628aff0e9e1d2c39f844b147a20043f1876107ea09641e381bd079a)) (q (ReplayFast.packedGroup 6 0x3594029802b0066020441080a1075617cc4e581e504f6176443489951b91028644580a108fa175c05a89cb1caa327c4ee855d104a380c732820d09c62adc6e28df302fe153c0fa849d09a210c4734850904fe2ab45ac4053805635940158821006600ac0408053014200f42eb85d91cd60b4c73380a9019a08345b4827f1cd103361aa8e64815333546f94053806600ac0408035015236ac6cd8db31b52014c2eb8c9e815302844e585d9015237946ec8de105a627442d2851d035a36d424e8dcd072a2d7466a83f51bbe0fe46f140a98bae17644e580cd0152036472e8e5b05a606444e8827f18a22da46598dc11bde083409b8e5681b311f405a89cb07aa014c2ae8e771c1209fc0eb8c511b9637e40bf854f026e07d4738849d041a10c46c88b68819b39643158e748153335473582d3035a18ac6f740a1806a275a040c5d71ca1014e23e8c7d018900ae0158ba30056014c0198a77010217644e583ab06aa17cc35f81e5080a09ec41b40819292272c2eb803523a2476c7fa865f08fa1d3c99f8801019a2ffa03fc53f082900ae0298033139602045ea802b075617cc2ec80a90e961d3c39f87b90f9a209c98485d90bae02841aa85f3006a079413d92251ee61a3c23d8cff1a0648cc57e931d012e215c6ab933b00fe117c0e681f3062604a41a2402b810200ac4fe40a984f63bb2015c03300a602045ea89cb015200043bf874f10021d2c43087cd0f7217642eb8035244a08343998afd263a2a6c0e381c9039607340f681f3062606d412d812108f6485480580d907aa00ac1c041218e9e200440b85d701421afc13d8ba5200e33dc37a8ac50a1611f45b88c0107020cf499f40a98bae176441292268103014c4e5808101520eac09083550be6176455a816482430eac2ec85d7024200f439f93090e961f343dc83550be6079413d868f15fe2a6c0e181c705920b0c0e6827f1f5636346c78344824317cc01a81e504f604844ca8f988153272c054812c826f05fc1b38b7708463862096c74f0bae209c3a587cd025a176409b815a82cb09ec79381a91e45056e5f38e9f1e36291c10684e3156e258c28481eb1d063ac46618ec4826f0d9c41283170f2a3c9c22e8995093a2d74743412d806a34f2054c9cb015204b409b80010eca175c3a587e30f72056c13f872714164cc40e381cb039a078c10681a1251e1d3c40b874b10ee0f545628c0106320fd49f8415b8e9e200440b8827252640e46bf8d7b25620f54562847d156e30041c0850b086a117209bc5d70e961ee409b928f168e083455b81c7214a09b42689346826f00043bf874f0bae205c3a587cd0f7202d41ea8ac509ba300428485130a160fd41d08137041a2adc0f581c71f76413c1608251028e11f44d341378e9e175c40090351ae635d485a847d04fa06b44e6863b18aa128c1c082c9058609740e5839d0ff904b64e583670bde209418b85d90e9621dc3dc812d04fe26540e3820112820fd421184671f2904b63a78801253641041ea8c0108fa4cfc066c3f502b60e02054c03513961d2c3a787b9102e175c0668379006a02a4090827f038e08349504121806a4a92054c03525164a841db8ab7015103362f780351111020601988ff00a600cc4e580811396175c0668121025a0eac356412d8e961ee413f81c7041a49fa090c369062e272c3a788270c3e195422f8509014a176441a9288819b1d2c3dc85d9019a249c2f9836924f24de41068d5924f903361b48b910c3e49ea040c5d7204602042eb80cd24e21d3c4138a4708fa11742bc80010efe067c2eb88010e9621dc43087cd0f720f542858c0107020e741cf812d24fe04841068afd263a0cf40e381cb03e60742096c67d24fe083455b87330965033604085d724e218343a78827148e11f422e8579093a1424000877f033e0424400874b10ee1ee41ea850b18020e041fa839d073e0334090833d0ff24d2420486ed1262355c095c1f303de0742090c72d0e62352c073c27f0d1103362d082f10b7e0bcc181830f0d72228c12040818bae49dc5c892710e9e205c3a587b9158a1424040927f041a071c13f92828103105493f8ab72135014e019808100a627f44e588ff006a03341aa80e71d3a3a9c4198ea1007a0b4c20c820d1d1a0e846a68ea481cf00d40738f19007a3adc0958e8b0bb226547948cd51e55039e1aa80e7007a11f4090412b883200f40f283910746175c096823f1d6104864e882d30e961d3c54d933f0fc6209c106849d271a2cac7638e85032e3aca073c9d105a60d5401a8e811e2610641068af71d5e35341d08f16819b00d44e580cd1d3a3a9c5948e9a819b272c2ef803517ce0b4c5898a3d1a262a6c13b826f0bae097c11481f910562c3c5f14053810200cc4e580e700a62f5401a874f102e0334802900f042e400a066c74f0bae2004066847d267e127490883d518022f2c1c040cd8bae028601a921a80a3132c028405393960334029874f102e1d2c3e685d90142048481f902f041a2adc4b184e3158a2a6c7e08fd31b223cda090c2d3024204da050c5d90bae40ec3a5889113a2055c1cb8b771e65014e000877f0e9e20043a587cd0f7202d401a80a10256059423e933f093a014c106929907aa2e2c60041658e9e205c3a587cd251a4aac562820d156e258c2718509153642cc88f8f9b05822a32095c03502ca) (q (ReplayFast.packedGroup 6 0x28476b8081104a1d2c3dc813b0b22209476b80810e961ee409d87e30e9e46ec65e8fed006a46dc65c86bf236a01948df827f0e4e282c99881c705d609740e58215272e1fbc4d582d880cb46d43a788171dae0d9c40d91b910be01941fa849d09a204a2050c50f13661d2c3e687b9104a00d41b380a1018a08340e3827f24be155498e40c58256496c929898d24c902864d9874b0f9a20941b3881b018a154c4f380a10fd903163a587cd00021d943a7881706ce02844248ab70256496c0ab8efa81431344032c6b30da601949a2403780a200ac01b80a10056468a050c02b0ca6014401b8cf5240a3ffc6728ce11dc61d2c3e680a1112a083409e812081431d3c40b882719c2339401a91fb0b8a334c57c83f1018a11dc23c8581025900de050803682b702ec0d94037810200d48db8ed723823fb414390df237217148da83551dae1d2c3dc8037027746ec7ad8553052a17dc4af83f5237e0e84836403786ce10640a78391093a0e8c01b8128825b0f443ac884e814326cc05080cd86aa03347808efb05a627441068af71a9a39ec7558aef1dfd03363a68178814300d43a580a103223c02050c74b0f9a00043b2874f102e00d409680cd077e07dc92786ed02ae0282066d2611652491a050cf8716523dea048cec708ca3aca02dc0a100b50206007800d1d25019612d898480a3014435f89b3005601948fe8fff1dc6468c63583ef040208343a782c123fe1bbc40b8b9106d247ec8fc898d1b2501964d980651dae46e47f691b3010202448da8c8f00a62b041b191bf00fe41b2048ced707b622146824081936646dc040874f0be60da48db9379019902068dc8ed7136646d442e83db0e9e221440b91bb10be0ee42f7861f07ea14240028a5b28120764171406580ca0dac04085f317d204ec0ad898b03ee1f343e9931d19b902061b5874b0f721f34040809102ca3bd40ad93b30bde3bea0b2c74b0f7202843e680010eca1d3c42c88170d7e194c0fb83ef027a4c740d082c90586080c02d812a814309bc0e681c48123028477c408197222052032c08106d217cc048813b00ca056e3a587b90c3e4de477d81a91dfd019639d898b03ee0fbc3e687d3263a0b042f9836902b6494c88286bd00ca11949bc8d8682b70da430f413b86d23be44c587b90f9a0282048d23b1de640440fb8c6b0fa61bb410690fd1ef22ba491e40818e960204048813b1dea4ecc77d85ef0c3e0014a028faf079e2b0475f8e7b1d563bfc38a819705b60b044d0413b8e961f343dc80010eca1d3c42c881710161afc32981f707de04f40d087d30dda4c7416482c30402080c09d83cf0f4e313c136826f00b632cc84589bf1ef5016e1ed885f00b60fdc9a6860b0e5e328418a413b800a04ac0ab80ad1f0a04047c0412b8c3e4922048c74b0f9a1ee439f8ef924a2491c048910302560f3c56081bf211e497c92d87150bde211416d81c90fd62684160819682570014050cd211a3a194c2ed861f24b64c7457e812b258102063a587cd00021d943a7881724763bcc91b81f70f5a055c7bc4051805626cc02891fd1ffe47dc77191a3240a07dc2bb83ef18d643bc160820d0e9e00048ff88170eca02048fd80bf0dba47e41ed8297077102062e291f90be22e4c5f0920280a300ac0508081236600ac8dc864b13661d2c0288ac106c646fc83682370d66132c12d89850d3d01464d9874b0fc61d3c40b873f00563fb48e0864b000604ec8da86dd237601440b2815a80a31bac2fc933100a246fa0b2c54106ba11cc0bd906c8277000c76b829107b6217c5228f5b07720fd486f850908e6139c24e8129853e41b2040c12906d626cc329874b02ca020409d9405079e442c232909682cb26cc3a587e30e9e202c78082d313a24e3451e81ad15364cc473d826d04b63aac100820d1dfe26fc53a8efb082a2e4c29b413b8e961f3400087650e9e205c325865302f20204930813b0dba493a09dc00305220592040c74b0f9a1d3c44983bf1a3a405c04085da814300ac4d980a11dae46e48e08fed236e171414391b521be04ec1b4874b06c61194836415b81f23d6a09dced7236e47048dc85c5236a47048db91b313661d3c43c815b237604ec19291be8277191c359819f0b7217041af84f707e604ec4a183c4833f2d2c0d78450832f191c3a587e3147a096412d841082b717c45c980cc814300ac4d9812901423be47808e9717b2056c77b419185a61f8c9c68257266209b412d8eff0c8e101a0adc2d30e9e1d2c54d8d1311261f8c104820d0c0a020499886cf0d9622bc28a8712814300ac4d9898b0f9a05e4096874f0ca6056c050417982f24984693926682f30b4c1df8a9b041a496a0adc5f117c22e4c93683bf24bd02864c587cd025a22444d980a102b6491c0fb837a82b700043b2874f102e056c1df872502cb055c7c3415ba4c234746908cd315f2020423b847907f60fdc2d64157827a0f6c42f82010ef64ff2096d251077e4962094d23b1de624b41f741218e961f343dc820d263a2bf454d81f303de176c0e682cd16e103b635987e881b343142329132819b2f848df40a98e9e209c9dd8af908ee11e41fd83f7108502063a587e305a64e3454d8c3b01010286006874f1126209c80a9013203e0fc457c838502ad020651e827704de080c12f8b7080a7000c1ad403389a203b4245402b8056) (ReplayFast.packedGroup 6 0x205c2eb92f30f72310c002801b002a0ef43db83cf0d9a096c51e82d100e601fc95e929f0dba00ba03fc027256501ce1b5800500362b1428480d9004e1054860402b800a006c01580731e02019603283bc80e700ac0028073000a01fc00d83bd0e9e1d2c78c8ea7104e06fc23e89e11e4a009c795407f800a006c7828f091d32042416989d108fa39f453481b31d823c0c17088a505e900ae002802b00e71eac032c1df180900ae015800500361d2c1de87b90fc606fc621926724da009e013802e8057001400d87b7005500de97d86cc805700ac01b8053805e001201bc005006e006c1de8a5880a328f452e8d12806f0424002801b0d9a009c12d8ac1147a0b4c43f82fd208900ae002802b005f012432c86cc805700bc015802725560b4c0cb402f80362b02015d2ad05a628bc68940278036077c02486b30fea129c0ff4005804e00ac71880270056388401780270056001401a89b31b4e38fc01b800300a639049fb8b911c8d00160178027005626cc6d38e43000a0f3c6f680371c7e0d9c0288e4106aa0eac0ad886480a30f3c6f68dd708ca38041689405029a147c39b40379bae2cdc3a592c70f9a1f8c0df8c431c8e392c42281c9037206dc12d81ed1afa313a002cda71bae26cc00180371c7e001472083550756391c725820d156e26549de8ded1b7e019470040059366375c6d380371c7e001400180511c8e083455b84e31bda36fc03283c11c0101960bf80331c9609fc5b482c113420d1c1a8828f097d01466eb89b3104a0c5c7248e4b04c211fc4ca8c510ac636fc6f681371c0100de002874f006e39042f98be11a2d00de3a587cd166e4b1c3a7880b175e2ecc01b8e47110a4c7496292c107a20f640f981ef093e129413b826f0ff900de3a587e30e9e21e44138baf0d7e183418b8e4b04fe1c9c2548a0b26621a340e3825f04ba08ac16485830f4900be013802b1366369c7108e4d05a6344c0fb8e44804f04a40178027006e00ac7298355006a26cc02885530e961cfc4f387b90f9a4c240e181c7039a09fc13b80cd075601fc7c284a11dfe407469a8d390c521eb40f9834480a326cc1aa8035083201941d5869715321d3c3a58509104e1f343f1805108be4e4c5cf896324c901964d980cc805f009c01b802b005e020401a91b51fda46f43bb91b704c2000433389cd189e1c9c3bf90df20da09b48df8691017604143f8402f805e0d9c4d9874f00021d2c40b87650f9a01946e382f900e60c842718aa1062e496a03fcf83132a49a2032c9b3005e1d2c01a836700ca0f3c0df940500fe1194109407f9f9204b488340659b8e26cc001874b0fc61f34000877f0eca1d3c40b8827006a01cc151815724ba494433489c726d61a44136827d093a041407f821280a3495480a85b724ad00be4d98050804f009c67a8065006e00ac8fb8ee3240200bc8fc8fff0be60da459b93831a120a748fd835b123a2492017d1a323ee01fc609802f1ed101fe9008fff0e9e2cdc3a5882700fe47ec5c891ff037e000c9fb407f9ffe102c5d58bef26d641ec8779203093a3334102870923fd009e01b80650056009a02dc3171f3900b6a029129062e44ba013c9b3005a0da42f9807f0e961f8c0138fed237a271c13f8d06804f17cc1b48027012e03141308f31132a342a013cbe90de6151402d83f5004e3a5c2168f30804f1d2c3f189c704c209f451e82c1004e230c3c98f7c80ff26cc0418fed237a46cc76b82610242437c0a68bad139a1c9c3c0906d237e036c03f877682433fb48de826113662fa43bb91b7197e41b405d812081070da40418e972022262c3e6813b1f922e7c4b18d1882772fa457486f30a8a405457583f5144e2a6c6618fb6810717cc1b48083012e0984062ca3d0e4e0b4468f40979dfa441c4c582d1173e1f34961891481072fa4574854500b609843a589cd147a0b045ac9091211a025c0df405b97d217cc1b48efd247e495439d8be11a1d00b64d9805b0e961f8c04191b51fda46f48d98ed71eb609844e38999139a00b483640838e7e4c243a587e3010604ec13085a9138e273451e82c1027a009c12480c4828b3ebc17c413d99663afc82690fd1e8200b44cc413ba0263a5c80884371e61009e13087270e7e4c24000877f0e960df423f80970a121a4406d81bf029605140b3813b0416009c498413b9f0a16fc7c040c5a7a23df477b829512c2491204bc00300021dfc1be847f0d25020e77e8f83249648fc04b820b07fe020a02dc9b30d7e03143a587e31b8e0a8c039805b24ba09844e6813b0b52440a09dc74b0fc61d3c413813b05d2423a02dc74b0f7200043b2874f10b2205c63585d503ee0fbc1018209041a34b491f82c300b504ee91d925d24a2271c4f5936b04da2fc484740c5936646d47f691bd1dae262c13080010fc6273462787270efe41b413691bf0b121ddc8db866721be02ec062412d8e961f8c13085a9147a1c9c8809105058244245ca837c80cb0194094c037081d04868de8fed04c20d743bb91b7018a1f8c3c193170d2211740828d22818b05fc12a82571a2209b416091bf151e03ec4d084c106a2047a032c065006e00ac72940518e960142032c9b30e9600dc01580518fc61f341518051111a0efc0394051a4ba07f4930403780ca014401b882500563ffc050cee3234647fc1068c6b23f9019602880370056))))) (q (q (q (ReplayFast.packedGroup 6 0x502490291a3042e01240f691fd042a47ec9d9851d23fe08bc60981571ed108be024834f0352029c3ea4215a40a007402994090c0243bc3758523042a089603681a8842f48146728ce100a6194c454821723f61d3c3a18af919a602a428e852b102e224c1fd83f708ee11e442383b9278a182430184a9059a0c7210bc0531c6222a4902801d0e961d1c3e687810f3a01b483d8823240608dc12d826915a611d437e8be5017e15cc1a190ee842b468c6098ca91ed1084e3319236804f009c0158d52804f00ac013420987c23432102d28b040711f42e5419184ce0642013c0271b5907fe90e8d8b19a648c20fec3ff04162dcc3e286de805f150c1714027805600bc22b810503fa3ba401391aa83fb115c08285fd0bae009c8d1402f83fa001400d810503fe47f490d91ab0f6e489401783d724562cd42b290f483ff07f408287430ece001400d8b6d110a07fc90e91ad07ae220c28841ff96da07f408287430ece07fc28888830b0e46a45c891b083ff04140fe800500360f5c01391a883fb17f477441f983b6501a0fad03b062e40e20f5c5d72025079600d815a83c303cc0024163803a058c0e6d0910d92425a0a2c61b156101b61b5814480a7014c03641c380a22e9c19f4195a21621ac84b417997023e420b2ce3f1486490a0a2c0bd2801032e05a8ab080a7103c0e18053003a051422a81650d9a077c024825b0fea07b413582ab06920adc0bc857f05f21e240ac820b032a2cec46e80cb116d072e67690fc837b426c2eb908882e33d1c59d8f3e828b014c0e1840f003a05942de81bd001e2fb41de8051079e1d2c413814502e20b041688213037e05e44298b590a12247c523846124c648fc254827324d1071e7e48fb710a640420e1c40f03860dac029801d038e1e2459d87a0838f070c1b58053146202f436681df03520adc2bf404d817e115c10683fd009a29440df83710ede24947b48cab21dd070e0e18053003a103c0b285bd001e1d2c1e78145280a084c17481788387014c2078165003a16f400783bd02e106864e581a11c8106f627687b4835f005c0078e44835b007441c41a983be161407c41a193964db20cfc5ef063e15242c78632832307740da417b8f320e3a0bccb11185505c61f1888c82cb2c6c15140a58be202944a9841d043a159c31987210a95055e1ff8956827b2894921413b82ce246c0da413787321b5a096c32901dd04a600b8fae82433494106838e81df03bc1a781a4804f00ac6a980270056001400d874f0e9620040df8723024200be3a587cd0036077c02486cd0fea07b40f38201005e099c28d875d07ea2ef40224121a3fe484c6c583d508da099499f40278056009c082c1711d2a005c7714027800a00ac013812100561c8c002801b0e9606fc3a7802b025204148ff92030be22f82094c0050056036c2074121803647dc9048105821206ca013c02b004e3bc474a8ee71dca334c23e8ee2804f00ac01381050e9e209c3918121240a47e431a92028243125c91a92170c564032013c02b000a006c3a581bf024204a401391fe8253009c6c5923119a6484a090c027243904168fb920f200248243159206812f006c0ef830b009100ae01580970f923b5c00b8e9281f3006c0ef80490d9a1fd449f875d056e1892073c1df0052012206dc1df0092009c01440d988fa1572066c80520d9025e0158005003601b402486cd060a078404b40c59582479a04bcac11f3d0246045817f0cb5020e6928871041a4f9a015c00501e600aa03fcbb103664932016c27d09560322015c02b005a001400d81df00921b343fa81ed04b601fc04180911df608342618eff07563bd449e931c81230aac27782c1012209f41e78c0919c5024604880130f7e3f2480c89a1263a3cc407c87c681233ebc3a581bf220a3e044d09090810701fc002801b03be1fd43668049005600b42f78027060a1d749d08a5b048e129c022862d07ea1a941cb8703070e06144038aa910ea039a03fc0050d9a096c02481ed0036077c3fa802d1de6404400983cf21123ebc27782ab1ef20b04630407385a228f2016c02d00e600ac002801b00921b340f6825b055601fc041836b0122005c1278ea117d2107c74d4091879e1d2c0df8090810701240f686cd04b60aac00d8083002e2d3c61f877d1d42107c0d98d4e810701240f686cd04b6006c0ef87f51f5e0aac1e7874b09de175c0df82c122423a144d08eb280ff001400d81df0fea1b3402485ef172200bc01394090c3e0da4182893f0eba4e8452d834b048e129c28380450cb60fd4147862d072e0eb438c87bb070e10a4547880b049e1d3a02dc10913b500b6039802b002a1d1c97980050d9a096c12a826d04ae0b4402481ed00361d2c3dc8c430e864b6c60b85d710160f3c3db8faf03ce1764100807f06d62e4485a802d00b63e9a016cb9106d6006c4df802d084244aa03fc201000a1b3412d801b002a0f3c03f91211f3a00544df90b11f7a04244b4407f8d9a096c00a802f004e2e0c952912512d240e2039c8ff000a1b3412d801b03be1fd400a83cf0f6e28f439385d705820b440399111213a26840ca8f8c80e7009c941402b800a00ac03f80730bbe0014040c01b00c901ce015800500e601fe00d81df0d9a096c60187ab203e0f3c3a38c4f0e4e425c3c0826d0b1249b2039c0050036005460b87470e96) (ReplayFast.packedGroup 6 0xa601481b682431c5c527408380a6009c0ae8101003a50240268083024201240ef86cd01ce07b412d813d0dda05ec0d480a710620624046808b0cc20aac197813f151e072a0bdc67f042d04f600b923d2482083413f8d248243020c0138101003a085400b874b037e26ea041c053004e0574080801d2812013405481210092077c36680e703da096c041872702f5020e00e80170c5e09fc0e080830402154c05380908243048409e815502f71d2c0df8812827b014c32486b3027a1c5c39f885b271d057600e9409069e06b40dd81d90579048613f8ac1013607b40904155801e005c725413d80a61acc1c7817b07fa230410688630c320e5c2f2410182aa33ec0298027015205545c8801d2812013409e822f0202057400b85d7018905768db8f5b237e316c3ff413d80a6009c05481551722013400e8c1b02ba175c23e8e270b960e642ab91e7027a41ca0aec775003a1cfc5608165237d055602980a90c9217bc5c88027003a5024026815502ba01240ef86cd045e07b40fd834f04b61c6c15584ef05820c7c36d86f90cda17ac65b83af0d6204cc178853d03fe02b488a415d82aa02a4013804d172200740ae80170bae49dc23e81c3034905760298b910c920074a04923b1c7e02b400792411f5e1d2c1e786b30e2a3de4a0281bd0d3a072c145815c82ab014c054861f000e19242f78b91004e0074a04804d035e01240ef86cd045e07b40fd834f04b6040438d82ab09de0b0418f86db0df219b42f58cb7075e1ac4099853d0b26067c10081551a4a040c4ff41af803a086c0d78faf0e961cfc56083cf280a059492f90b9224a39a411f8fa08437014c5c8801d281202b42eb821b1f5e1d2c39f83cf00a21ee43f1940502ca425416087a72212269412a817f02ba09b438d821d0675086e029864917220074a04800f136200b47258ded0d661c5434e826d05160d3c32b4217a47604a47c542159c7e244c91e41ff9f16075c94141a5a50639440078ac082f34a1c85089f3222905c61a781a5044101366a9804d1aa104f635986490d5e1c5417884510d3a12740e4941c809b009c00e804d027a005c0abc74b037e35a209ed1ff276647f2026c0270152013409e801d00a650241178101048205c48fd404d827a077c00e805328122e44118804d002e3ebc5288f70827b0074454874f0e961cfc40581bf027a35ac0b2880b02ae1c8c0b885d7198a48a20b8d1fd131a480a0b2c0530c9235020abcd651c6104f600e805328121afc1b58b910dde38e42d5806d093a42043ed8823245d01368ff88c1009a2262054c1650152055c09e80490d9a07b412d8171248605e48e64171939e33ea0b2c0270152055c00e8053281204f402481df014e07fc366822f03da0d3c2c2825b031202340458cfb0ab20ca41558b59039504f60548157004e007409e8cfb02ca0b4c00b80508153055c013801d00a602a40fc821502e2089459f804903be0d3c10b8c31002e086c1ba8d6c842f014c7ad91c1236e0ffc2a682170a3a1ce424e906d0c8e1acc6584225842a014c013801d015207e40ab804903be0d3c6018225002e11b42eb8bd0844b014c7c3926107fe075c10589d524da14c438e926682e308540548157004e05c412482252381092600b844f1ad908960ef836b003a014c7ad83ff042e41b42108b3b237e437c13f8854842f0ffc029836310124ddc58b83970f6246fa0b8c0490d9a096c0f681df06d6007460182ab042e005c1e78faf02e1085e00e8f8704161fcc0f886eb1676138210ac053004e007405481f9014e07fc02481df045e0d3c2c288310312022c1d6808d065219842ac83e916b218e2054c157004e00741128215001e02a410b8b3f04923d9c23191c08493003c10d8707161e3d6a10dccc91ebe2b041e7843a842f003c00e83bd1f5e2fb47cd88271002085c1cc8249089502a60138157044a0854007821b0152175c60d847d19a647a2054c225004e055c10a821b238208940138157042a086c59f801d236e147465e800f00a6194c5f68ac101524f1440b8893237e211c24e83b9149e180c66c421b801e00741de8bed104e200410d839908961734124c47d168a291a10dc00f0e7e4b1c00e805315820ef4a0483cf00a21e9c627826d24da425c3758a8f0176271448c4215803a086c10a8e2f1b7638941ba8e20842b085400b83bd1f5e372a10dc9f5003a092400b83bd079e01443a78e631bf20b04413821b10822d62124c01d0096014c7268e4305a614741dd932504b608dc725422582ae009c112801700da092400e85d7079e41ca124c06d002e00741de85d7079e42ea112c06d003a081c0078225079e41b2112c053077a2b0439f874b212e49b40df827d0c761acc2e9926713d207242f3849d0c3a293a10bc3bd1f5e3e1a10acdbf1c9a14b471042079c9a37b41038e2083ff00740fc822482af354c0138157042e09245d18017003a08540ef801d00a650241178831072e23040ff424997460074029940903be08c4120c01706e508c60368584842f055c10b8230847f4b7427a843f0b5508c600b85d724362c3c915421782ae2e8c0ab802700da005c3a3879d0e961f343a78817042e02fc2eb922b0b9243d210bc0170e9e202c029864b0bae38dc83f85ab1046178c24e922903920b1c2374215802e3ebc7b68b0f1eed055e013801d00a6)) (q (ReplayFast.packedGroup 6 0x34c8fb8005003a009c1b48053021e1afc2f986ef23f6480c3cc8be0821f00140138369021e47ec8ff920524060934254856f152a23a4a00410f800a00740138053281205742f8822f043a3ffc8fd8e3124062ff45f084a920f61e345e340d380a6009c5c98005003a00a40e480e723fe22a46604085804e001400e805308ae1b748fb91ff041a034c901810f1ed208d420181bf20f62494404876f06b60e2c042824d093a059c6ae816c821f00140298fff003a502403681a920f613a471840d380a6009c36e8005003a00a401581c90e1a034a082cfa317a61cd2080c01d03f20d3c50a80ee8153001400e903b0a5a3cca015c02b015103e605e8bdc81b747f4084921a81a748148ff8c5f21dd033e3d483c4815317cc3238be90a7e0bdc0678a8515320f9c217895d04ea1b8c05486d8819f14fc25c40cb9c9a37b47238af71c4102a637d866b26de1a82015c53f09720d5a002c02b000a26a4002802b1ffd028616a852126160bfa041c5210f3e4c5c067812e800b00ac0f08004809b191c35a848d0ce5001604180a117aa020c0508ba301060014050805301b6006c02689fd182e1edc413921d245e362c4f04083804e0da43738005003601240ef86cd012e091c3fa8664809b009c029800500921b3404b834b009a17cc5f4853f01f20ab405e884d12a9013602980270dba001402481ed01b6006c32581050142013402e8ed52356082486e405d8e861d2c96d81bf0e221dc2026c15b017e043a013c027009a07ac814404d804e014c0268083003a02a480b805d06ce00d40798ddd13962b0481c81971fea0b4c59c81f52069017680b90231fea00740299409083e40d402e8049045e07b47998c830a0607f202ec01d1bba272c1e78fbb00da40c402e844f0e7e3f3411f8f328153020c0268027015204ac2eb8035202a0e0c00e804b00a6032c80f882515d607c40ba82d1038d02a601380a901060134013812702560074029815d0096175c9d98053202a032c80c901f0c921c6c069901d0d660402093c083009a009c093812b8bae3fb2093d3b30bae0dac02990190c3e0dac22b801d203e0b4c0a888ad2801040609e869d02ca0c9c40788508197014c32983bb14ba049a054c5d72021020e015804d9b06009e041801d004e00d402680f306ce014c08080a90342374c065812b10a621ba095ce41248a09fc845817b020e12b42b6812a82f74914720924f21164e3425684e48203009c0268083003a040490b80cb249904060268dd3004e014c05486b30c8e020c0ae801d006a040441281210e2e00a425e869d169609b40d586568203009c02680f30342014c1b3881b010600747d780a902ba191c359813d0bea08dc38e8a4f0d3a09b4198865703561ec41c68093093502a66d6804d80a6020c00e80a9004e03cc0808825009a003c5f6874b0f721f341e7817b019600740cf88531356441452990de833f4244529906c82f71d2c3e687b9003a00d4065925314a646da026c01d006a05ec0cf80170099067e02988251c8e3884722820d0f8207c41fa8ded074228420bdc0350196390a080c083003a02a401380f301960402026c3cf0bae01344358df282030074029817b001e1d2c56083cf02022ca40ca9405238105ee01a801d1c42390c103885310ce3802080c03524ae335484640a98106009c07988a9003a0d9c3a580a90d7e051402991a3037e1bba054c01d028a00d48fd8b292409020e0f08026809b389c72f8e030c9a3912013c04d0426014c013815d003a50240268083015204040bd819f04fe026c3c381ed19662f140de92451ef600fc2e58183104e21e423a81af0952202c230868b017611941c585090d4a17441fa8149124219da0d7c4d9052606a408b81ae837b067c0548101009a009c00e85d7040906be9228d87211615f472041a5923a1e2c1b1419f810601346de417b809a009c00e91cf23ae172c23e91b4820301346e980a9004e0134041801d1b7a09fc3c383d7196502a60268dac8107013405491c3009a02a4029808301ce393c0079273004e007452840a980a6009c0ae801d010600a40e4810102f6014c35986470e2e0484054869d072e2bb4125417b809a020c02980e7004e007401481011b5a0684323815d0d6604f41a582370bea096c0d580c516f6195c136869f0d3a127419c8551196601cc8da8e230a5e473a080c0530106039c02681a1004e174c08085f4827b0cbc2e1410180a6007401481c902ba1acc3238717126e1a72062c64707d60b9a054c6b30c8e1c5c09094250d39020e0298647009a009c00e808328120574359834b0e3a1a7434d826d064e0a2c24e9099015249d45c8831f246e49bc2848017278902a6013801d00a65024026920723864e3417287dd1f124e0c1178b611c9d020e02980270c8e0074a04815d0d660d2c38e869d0d3609b4193828b065e12744f480830bde2e4418f8afb0c66188435883f50f62072464540838fba014c013826d003a013411b825b04aa36b2026c08319f6009c00e80a900a604040ae8083027a01340bd81df0d9a096c062801705be225c8df827f04aa1f7496e92c7070e17dc1cb88311eb505ee013801d0152014c080815d010604f40268775018b1d3c56080c5102e46fc31391ec827b014c32486b301ce1c5c090869d093a09b401481c9038a1ee4404838919f5) (q (ReplayFast.packedGroup 6 0x6ac027865704da1a7c34e8c630b3e049c066404d805a354201ec02d00a600140ae834b003a5024013864b0dba01b40d4803d009a016c03183570a7e0bdc2dc86bb091a2a64072844d0cee04fc2f681ab01363d4a031c02d00ba175c713907323d2478c7fa810d238d01760168f5280b701340168005003a3fb48d9906d1c4206948df404d805a3fac8d191a520d6387c1cc91af050a1b5a01ec01d281201b40d486dd02ba0d2c014802b046e03140d5804c805b017402d803d00e600b401380630be6019c03f841680cf175c002801d1f5e075c00b903880c701cc02e805b007a00b40338005003a009c04f807f0be2018a04fc005003a175c09480a880ff009c002801d0bae3e5c3e78fa080bb016c039802d00fe01744c3407f807a00b4002801d200204a47b5405d8bae486c8038017092d016e029802706d22e1402d8073007a00b402e80678bae1db202ec027000a007402e80f913963ebc013800500a61b7400e80638bae041202ec053004e1b743258005003a017403181bf015620242a080bf04c62e72031c005003a018c3648f3e80c72bdc60f405d824a175c9598a4d2561016e029802706d22e14039803d005a2f5402980270dba35a4002801d00b603e46b881bf0bae20243688e3680b701fc002801d201a04a47ba403d800a007402e802706d2019c01e805306ae187c039802d00b60294031809e814b00b4039805d004e0da4029803d0c3e019c02d8005003a50240d4809f9396294202dc005004e0da4067805b2801019e0168bd5000a007402e802706d200f402983570c3e01cc0168d6900ce50040318b390c61019e1068005003a009c1b4805302ba0d2c30f85f307ca19140169409052613640d480670c7e0a142578abd140a2c7419b860f164100f602e8073005a014c002815d004e0da405280cb01a6027c01e80dd2802042462993bd24f900f60168027000a014c0ae805d014a032c03980d3013e083400e817505a600f485140d3800a0074013836900a6057405280d301ba5004232810900b6169c515405b8212001400e805b058a4aa2069c005003a009c029815d014a50240d489cb14a2034a01ec027007a1732069c005003a033c85f8fbd040642c2067c027007a3512065c05d005a009c0028369019628c42eb80da8197001400e802700a6057405289cb02ad01fe31f82cf1031019e910900d1c762074842405d80e6014c002815d06960074a0480270c961b7403681a900ce01741ab853f05ee16e435d848d15321134072867707ea04fc24e85ed039206ac03f809b02f211a46468aaa80ff00b44e58005003a29ec0cd405d800a01b40298027005a01cc033801d281206a44e586dd00ba01fc0bc8b9f19d901fe055807e80cf0074a04806d03521b74325815d0a8202fc0338adf08e606ec246866f09b616cc24a40ab800a00746498a2a80ff014c0138005003a502403681a90dba057403f804f0bae42d203fc9cb03da019c3e989ff225641447e781371c090176039802d17aa014c002801d281201b40d489cb00ba06dc0e485d71c6e48a44e0907e80bb014c0138005003a1b740ae81ed00ba019e2478541030602fc0a18adf00ce1234067407380a600140ae834b068e009c00e83691726206c07380290be608dc0d58073016e0ad45f2857115c61c3424984fd06bd01ce039807e809f001400e804e813f0014013836924f20216084940080e7001400e8053004e00b45c980e706d2206c2f98237005206ac12d89cb00e6195c13e8c630212175c436407f80a6009c002801d02ba00b45c980e706d2206c2f9834b046e031401481ab009a001401383690bae036ca00404d86d2206c2f986b317260d1c03f86110156092c1d885b90dfe013203fc541017e05da016c085004e0da402980d30232027c065861f005a49040eb8f78805b00142a9801d0506001400e80270766495c932901d1f0a0afc3bc802d00fd032e08c808501a6027c0659241248629347bc40cb804e001400e812b0aa6082c9e885f10c29027e029802706d22e14069811900a6009c002808502ba029404f9241247a24b425b409f804e001400e8369013e11943758a2b190a499204fc005003a014ca0481a90196043c04f81ed0135027e0749097013e4242074c27f000a00741b184af0f1603a45b087dd271a407a087c10f2129029620e821d194a029208cc0d300a6009c5c98005003a00a41b4881b0be608dc0d580e70c8e02140ae834b025e02dc15a811917ca0a2c0a8c1d5160504be02980271726001400e802906d2206c2f98237035605743598647027a039c042865704da1a7c34e859f0232049e2608093159610341d8411980a6009c5c98005003a00a41b4881b0be608dc0d5865704fa0732069c085000a007401380530dba034c0939241023248f2093c0d300a6009c36e808506d2049c2a98b850257001400e817505a649b40eb8f86824f014c01386dd000a0074a04806d0352049c5f4853f06ae05f454c848d07ea29f4072412780a6009c002801d281201b40d486dd0196058c1b1878b021e247480c82cf203d043e9368af724c9034e02980270dba0014042801d005200ac11b81ab00a6009c36e8005003a195c13e8162810b0214069810f23ee009c002801d23f63da49018faf095222a402481ed19061f1c3a892dd17c22e742f891fe821f) (ReplayFast.packedGroup 6 0x10c002836b0052021c02e85cf000e17441b38369003200840818bd701f6135c0db803b09a6018402f85af0b1a050c2498077021a18cc06580cd11e223dc1b6890080ef0dac00385d10b9e0da437180e511de243447e88f506da1baa010c36900ba0d1c06e83670b9e008419386330196033405580f911b6233448488eb01a6014c2c5914480db010c0598029010e0d2c2e7800506d6001c2e8836706d2157c4c98429020603f42d7858f0b360c9c01d849300da1b8c07288f511de24341f486eb06da23f2021c00506d600a4043805d000e17441b385cf06d2010c081832f06660c9c06082270c5a111c214858f01ca23844688077116903061b385cf06d218cc089404380520064060811509ee010a060c993000a0dac02e80070ba20d9c2e783690f76134c2c680c101ca043458f8113819a236c458807711990396371814915e1030648288d100f222d2043c007014e06240578103018213ec07d40298052029c04387d5016b00641a780ef016a06ea043c029009a036c1b483670052013433080a7000e00640438171015e040c09f81df106100a61b383690052089c111800500ba033446d867d01ba007c0ef81ad11a60a2c11581d311c60a243de402980520394087c1df035903962e883670b9e0da4145871d19d21a8a062c019069e1f9c0774029805200141b580070ba20da44b6810d01de0cdc19a813d05161a8c26780e502922bc435980c481cb0dac00383690332151c0af8140805317442e780290e2a043c08680e50dc5043e014871506ce173c1b480e915f618cc2df85a108520c0c58f8d4901dd00a600c86cd03be00a4510410d92da04b2082c369000a01741b3822704460412072c50906d2001402e836701ca03a411381058196033446d80cf15c2005c7ea82111fc503e61b38369226a45348a583ff22a6084446d40e986ce173c1b4871515f618cc2c7842881cb173c00385d10032088c4b6871501de1b6c09e828b167a15a454580b308b619ea04ec333013a040c08a87ba813b0ce419980fa80d70d9c1b48019085216ec22484430b4601aa036c36b000e17441b3813502061a8c509811b0e1e01b2044c36b06ce136438788b311ce08b404e831b0fb21dca043c36706d20cd404380890b3a0564406842881b70d9c1b48227014e198400c808b0b3a109c2e08443088a18e45e78238809b006405392e7011a0cd4110835316be0132069c42b22e1033e63c917c819b03348b5840122e1033620183ff22f9032e111836706d2089c02e915d0aa61bdc46d406786d60d9c03340c586d620a422a890c81830dac0038367011a040c2ca84d2816f0dac2e88367014e212c04580af03261662058c223003202dc10f80b1047a196a05bc36b000e17441b3832f0e3a0cd435b813c816b0c1c37040af865e0cc404540ab86d60d9c1b482271252236a052cfd5227644e489b9141014a4512054c2a90ea6044c1a08790814b11f425a40a3800a0172006c00d0779027e89e809b821244da03fc07f048a2f3a042c2b7057606e203fca23126a2f3a039d1870212458a033c45500cd01b647388bd01be233a033c4d910521c3c4854063817a149202ecc671ea1016e02d8b8f20bd016e5c78ae107fa4192029c49706ee0dfc5e1404f802a005c7484047a18e415c0239136809b0d6411e8584807f505c8c7403d823e171c260869e8057123c32584e702fe14e428c8133015e1092013c613099610540c58c6502fe1da2002c02b004e001401e804d00a6009c002802b01e600fc00e8775007a00b44b3403f807a00ac0138005007e013605a8c62807f014c0138005005600fc01e850f005a0d542a9812a807f00f40138005005600740a28591029e127401f827f009a08349de8b97000a00ac079801d203e06542428e4c809b013401e803f04fe00ac013814f093a001400e80530b2205141aa84190706057493382d3087a05d46988201194901360158005003a009c01e8591028a00d41d988810d92496201fc02b004e001400e814500a600b40798355203a49940aa8a50807b35440138005005603cc00e83b3028a22a45288894805b03cc1aa803502ba0d2c00e86470d6600a409e83ab0cea08dc66a81ab005a02dc15a8be50ae2181c249402d806a2ac40498183018100ae016803f14ee0014015802d009a00fc00e8063007a017401f403d809a014c0138005005600f40ae834b003a0da43238b931036039c01485f3046e06ac05b8657056a09b40a88be4807f0134015803f009a00b40298027000a00f400e83690c8e2e4c40d86b3005217cc0e482370356195c8d98f5b237609b42ee8cba805700f4013802d009e00ac1ad85d712dd00ae01e804f005a29dc0298027005a00f4027804d0dba00ac2eb8f6123d205ac8f1402b807a013c0298027000a00ac02e404f80a6009c002802b009a1b7422b802d236646fc44e8f5b237608d40b5849d11561e148e0402b8dba05741a58347003a039c014802b0e1a08dc0d580b7056a2b8c5f2403d805a009c0028369007a0134027803f00b602148e2405b809a016c01e804f000a00fc016801d00c7175c8ed82031fe9016e01e804d009e017401fc027000a00b400e91b7236646fc13f87cf095200fc2f985f110f2470405191ba809f00b40298027000a057400e83690c8e2e4c40d80e70d6600a409e85f3046e)))) (q (q (ReplayFast.packedGroup 6 0x432a01dcf0700d6018401d40778bae3b3a030c07700c202fc5804061801e0184034c1ed0fa62b22030c3990086000c0db80558392018201dc00f1e0e010c03580bf0006432c64d8c9700763b3402a81bb00d206dc04a81c9034d01a605f800300d101560f687d3226d00ee0078f07008601ac03b800302de05343a1825b04c2097412f803b0ece06ec0dc8bfb08ea07b40e4864b0cf2343402a80610cee0c342ad80990736090c243831116e220ba03bc035229600d47ed8077017e00d486682d1000650149ce8b9903be384203bc035227101be323804301ba000c385406b800a01aa02fc4cd12b1010e002806d017a010c035405985a2000c00f4043800a042489b810900da02f40218fd90176432c03b806f00be0d5402c405f80de016408491630212001c02f805d01a2297c8b48b8517f5017e2c8805f22c101de002809b00f201dc002810900da02ec865807b000a01f408485f3000650141d583c922cd01f600281091fb201ec002810922d2000ca0282d101061d2a03dc00500da02f40214079800a01b405e8043000a2a0403680bb0212432c002810900060b4428f940514121e7c3a58fd91196117a03bc109000a456a037c003017101b60028a1280c32f243d1405fa2d24524290806115020d542ea916317f6017c16a879b0f3e1f7c4488c7b15b61b3c12d86e522cd017e29082d50262059c89b806d13a6017a036c5d517f60d548b1913700da459c32380a1029e1f2c52b805c80db44dc1aa91630aea08042a98419012501868a48521168644dc02fc7cd0d82501402dc01d1d9901664d58a80809b0014707915b006a457c4298fd91646416c08393cb0f024c2c2b58bfb009a11d422e849d02420572026c00522b644dc8b0805914ea01348b34059800a456c324825b00b2459c0798b23189e09b4076815c80b300148ad9137009b00842878a80808700948a74013802600547ec404187ea01640f3809500f60804047805c8077041c06b93ca80732fec2ec832280530b040a381490296059c03782510361008601a80ac803f077c9ce401994620064025801f06d20d9c1b5800500420d2414c81db010a20440fc87f70afe01040f6805f00c2115441482af0572056402e88c511ba239445d88f911aa243c0ce8561063608ac39884f3039e02a43e1875501861e5c39e811105de344c01d4021800a0dac1b385cf06d20084014804309b21c3c026805d00720b2c19a805b044e1674043405b86ce173c1b489030c66033201cc00506d6013402e83670042010c38784d90052284c0038019119e05a402d890300fa01e446f88b3021a0cbc47380df117a047401c88f3037206dc275805f00c2242c0a088fb06da432a02dc04d06ce0da400c805b08522644059867a80b70d9c1b4804d0abe0dac010804309b2001438788cf0052284c00385d10b9e163c2cd891101ca0c9c47380df023622f2026c36700420dac00280430e1e136401480070ba2173c1b4805b043a0cdc19a8329009a01b42c780e5122101b61b3802106d60014021870f09b2284c0538029015e239c02d8335119e037c45e821d009a0da464c842680b7029c01480af00ea0d9c010836b000a010c38784d90096007c97388df0112183406d40438052008402180a700b6022c0c180b680b7010c0538029015e17441b38369043a0cdc02686a303be198409f8830808700a41b580050042284c2e780070ba20d9c1b4805d0086043419b8335027a0cbc05886a313f2188427c8b5117b61b8c072859511de2344482870102d20ffc6594043800a0174014802114260d9c1b4804300b601dc38e822700d901de02e83670b9e0da403b8227010f3224214407786ce173c1b4863300db033446d405b86d6001c2e883670b9e0da42d8871f023622dc02d806d0662232407088df154e0394470406d86d617441b38c490675016e19583271192037c46c404386d20d9c1b580050b9e0084509805d007600a42e8821100860c9c196869d0d4613e426a8b1f019a02ac06780d305623602021c0050042284c01483470ba201b402180770b621c7c08d805b030e063a02dc5af000a01741b4836706d600ec10880070ba2173c02d93b1010e14240724087800a01741b58369013a021c0cc409d91a2231c45f8169018e3f0a02dc05d000e0d9c2e78369029214242c7863300b5021e074810480ef0014010836b00520d9c03680431052006435980770c4203c40ef834c80b7033405580d30562016a036c36b08aa01b435980778ba22fcc34f406d86d60d9c311404386d600140108a130052010c035ca0322bd010e02e836906ce0dac01d82110b9e010c8ad855309561c74319862d1216157c2ca84470c4204ca021c3670086019e2eb916e808701741b583670b9e0da4255890b13f218841f488f9008645f438e8633163e10a2021c44f07a6005c7f0403ba27a44e489d91371faa005c6c04029804200141b580070ba20d9c00c8101069e03bc06280b5037625b4183806708aa20a414688dd11da235c62481e3028244d4023913c8043043c01485cf000a0d9c1b4801f0622021c02e80210302063419a8331067200ec0358633019a02ac46d890911c6240c05286850422466201dc05d01ba0dac1b385cf06d2264c07a889f0c66137c27c80cd120e242447188b90d02054a010c02906d6001c1b3809d00da) (ReplayFast.packedGroup 6 0x37440a687d315fe28f40b081ed0402096c09d40159a7617fc24e80148047385c024806903ca07b402787d321a9007e007800915020dac00f849d008e013c3a1849110e61d9c70b8ed1072e006c02481df07aa01140f693d8803f2a04004836b008e013c004806b09222fec768864b010603da007c00906d600441cc874f102e2004439849d001e2a042488057008e3b4200ac03d1831003e00480110e9e202c007805d0da2021a007c3b300120044000875f0e961f341cc805505a628f40f48a9b04b607b410081b5039200c404a857b030900261b5800f00360022007c005226e00141b59163192e326c707800f12660b4c0238ecd074a262c1d48a9b147a344c3f1805b0452083c0f9938d0bb60a6c5b8400f800a458c32886bf000a0dac0238055074a0212006c0051e2200fc014806d001e00d4169808f001a00ac00f87cc801b0b4c35f80150e96344c3f1889103da07bc0f981f7271a20f461d8ca3232609b413c82710c9e2dc42ec8051110e2fec00d8fe1001a1aac0c886b30132008c0838988803f1d2c005801f074900fe01f8059001d00fe014800f00da00fc4998be91ac245847668b6f0d86432a01fc029001e01b43ab91611d9a2dbc25d402ba2c221ec7664029809a003e0028089000a00e4540800f0c9600a401f802b1c1e006451a400f800e003c01480051846192c01fc085007d003e0028bfb26e6001c0028bfb0baa018c035800f00eb00147f0406b8baa001402d893300d6463a031c00517f617545c8893300b6003c7f0405b85a6176400289771fb101662ec807c80ab2a0401ac9271265009e1b5861f000a24cc0139161229244dc16980811c1e2c8c1f7802f80b60ef2013c005004e00ae00b8058804f0dac30f80051266001c02a802700ba175c0028035227e45bc8a8808107fe1d3c2588e14804f123c01480630c9600bc099864106d6187c023802b02fe104c0138453011a024c2f487af043a0774147807a80ab001c002836b008e0154770800516020b542b2807680ab3f0c7ea8e9102723f8201bd149226e3f6476691612196220c5bf86c0805f131429c803680530014783802900c200141b5805500ea2c8c51a86a702020d2c0178081126501d6002874325b6458430f8933077a0efc02d40558052018404d800500ea24cc04e801705a6001404085d71a2628f48318e1503da096c1cc805503690276002878e80eb0014325803506d629242a185ef062e17ec24684db0e32165437182c105ba01d400989cb002e040474840758bde0354319406f800a4522030c0051e2100a60028a81000a3c44002806106d601bc30f800512660b5c29180290032007459183bd229101be04d806d00de01d4002860d06d6175c30f89330a463f8400b8b6b0b0e11b45cd874508e2202c1b783fb045205cc10c406f80de026e01a8067800a019a037c0051e22001404d80a315020ffc002806105a201bc509872b0e9224cc6b08fe7002e459a04dc0051502001402e91491fae005c037c64b00dd026670a80e72325023e03b8ecc8117463c53090d2811300d4033c06722b502161fe8ae1010a29ea043c5d7231d021624e80838a1200da03ec6dd17f500a676693391fb1000e00180288057000c015407b8006246202bc00300ad01e6001864280e7000c263406f80060a42035c00327ed01a60018bdc809b000c631404780065002021c003036500660018018807b000c3c2403b800603fa01bc00308e500260018008805b000c0a440258006051a011c03d022d003632382e6800f00145404003807604240038003008612ac002845700e6027c011915d07fa003431e8a7b22ce20a40738b228047001401d8457013e000c0038043095601cc0128109005a45a407182d322ce011c4a6882700461f9401b8e0e808f000c1c180050076115c02180dd08ea20a41848be500de188437f402d800a2ee401c400d800a00ec0848043000612ac22b800700e600940719169015a4582001c0050076042422b915b008e45a4006915d17ee027c01d802500060b4c0d1400d800a00ec22b809f021201348b3915b008e45a4012800301e6383c0068ecd005a01a2026c00500760424023916908ae001c0398025008612b4071809e808f001401d8109008e2ee40344047800a00ec084915b004a010c06e800301e64574707806b00f201340238867219501e6021800500760094084916716de12b45038461103e209c9c18a670fca2d84075868b04aa0a94085865d054e0bac9d3887c80d7001401d810922ba456c22b851f2196458402691670042027a026c005007604248ad915d004a45840798b231fb2383c22b809f17321d3c3a1804d0f9a205c3b38ecd0fc207dc020885e800f001401d810908ae010c003807922b60d5403d8bf7062e01ac256916680f7001401d810900f2456c0798b2306aa2c9c8ae4079807604240028fd9004a115c0218003095601ac8b4809f00f203241de407980f20e0c01d8457004a042402180dd000e09b45b7881b0c8e1acc0378597179a248a03cc005007101ae01d8109000a3f640128043000e0c5c30f8b6f16fa2fea034d41322c1009601d8005004900ee002803b00b31e3c7ec403b9e0e01ac01d80591c1601645918c4500f1016603c8069002e016489b406980f2000c0348a17226d01a603c8069009101e605f80619602)) (q (ReplayFast.packedGroup 4 0x9ec1b38fe108fa064402383ed00e23b3c06c90d3002207cc0f78017000614249b18a468007002400291511946329c8c28b630a16007c5998b590006418a00fc00517f60b7411986d503b22d9c5f28a870de20a3c45081d1160d005e00483671fc246144ba8b03092614cc012889b0582418c9f98197232500460048005230a3f8423e8a9f002225d458182c1092614cc0124015800a005c033801b1c2a01d400c8014803700248c28a2d0732463c02988730d0e464a00bc00506ce011c7f08015801200148c281ed00e203648698011002a006c35381df01e6025c033893b0476113c048805c802b00240308ecf230a11f40f68e1516f201743a587cd03ce080403f90630246000a008cd1300c1003e0048005230a3f843158ecf003a45441de8060801b175c00b80748017018400285d700220054005800d00ca003a00ac061001200142eb91850bb22fec8a882d31fc211f451e874b1a26065c99f825b0fc607b48c9849d095a09640c884a9142609b4033854f06ca00ea008c0050bb22fec60c8369170900360088e1480130014004800d00710026002809b00123c1a007c00522a1003632586e9004d002600280091592002400f800d009e01a44e5400d86d60034004800f003e008c1d9801500ba011c02a804306ba0b4c00d8da11bf6) (q (ReplayFast.packedGroup 3 0x348b4400f801201840ae801d000a457c1de874b0e9e01448b49405104e0b048658183005a1424230800d893a12a40909166800300140308ecd03ee1f843a5800118021f343b28040801700148b0800b0012018400283b322d22fdc169894f005d002e030800501e6383c1b391610c9220948b19353004201748b386b31256011c536805f0df213fc5f28fd9006e096c23a80331662416a001c00900c200142eb85d917f6002c540800d230a003c60c9151002a012470a801b00ce20948c7800300ba022c5418211058201ca001c00900c200142ec8bfb0bae002c540800d001e30648c29151002a012470a801b00ce) (ReplayFast.packedGroup 2 0x600148b08001000e01347668061000a012c0fb914900121f4c68990cb05820b4c03c9168801300140094001800601bc0018005000228d4002801916450006002800300720024002915f22c2002c033800102ba003c02e87071332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35896 : (runProg 6 (evenMask 217) (s35896,get4 s35896 0) p35896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [15] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [63] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h69 h74 h82 h83 h85 h89 h98 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s35896 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3641,(R (R Z7239 u74 74) u89 89),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1148,Z5145,(R (R Z7694 u89 89) u98 98),Z1148⟩,⟨Z1993,Z6108,Z1993,Z1993⟩,⟨Z2750,(R Z6783 u98 98),Z2750,Z2750⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3861,(R Z7349 u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨Z1376,Z5362,(R Z7788 u118 118),Z1376⟩,⟨Z2151,Z6318,Z2151,Z2151⟩,⟨Z3006,Z6894,Z3006,Z3006⟩⟩,⟨⟨(R Z563 u67 67),Z4624,(R Z7446 u98 98),(R Z563 u67 67)⟩,⟨(R u96 Z1548 96),Z5659,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),(R Z6522 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3210 u118 118),(R Z7000 u98 98),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z762,Z5003,(R Z7610 u83 83),Z762⟩,⟨(R Z1734 u33 33),Z5845,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2406 48),(R Z6684 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3417,(R Z7133 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z152,Z3701,(R Z7257 u74 74),Z152⟩,⟨(R (R Z1196 u83 83) u85 85),Z5185,(R Z7716 u89 89),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2021,(R (R Z6182 u74 74) u83 83),Z2021,Z2021⟩,⟨Z2821,(R (R Z6819 u85 85) u98 98),Z2821,Z2821⟩⟩,⟨⟨Z377,Z3879,Z7368,Z377⟩,⟨(R u32 Z1420 32),Z5475,(R Z7823 u118 118),(R u32 Z1420 32)⟩,⟨Z2192,(R Z6424 u83 83),Z2192,Z2192⟩,⟨(R Z3050 u115 115),(R Z6913 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z618,Z4758,(R Z7479 u118 118),Z618⟩,⟨(R u32 Z1580 32),Z5697,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,(R (R Z6551 u98 98) u118 118),Z2314,Z2314⟩,⟨Z3257,(R Z7030 u118 118),Z3257,Z3257⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5056,(R Z7632 u83 83),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1844 u52 52),Z5946,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2456 48),(R Z6718 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3449,(R Z7165 u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3756,(R Z7290 u74 74),(R Z188 u67 67)⟩,⟨(R u96 Z1236 96),Z5247,(R Z7739 u98 98),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6222 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z2872 116),(R Z6840 u98 98),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4124,Z7394,(R (R Z455 u74 74) u89 89)⟩,⟨Z1466,Z5529,Z1466,Z1466⟩,⟨Z2225,(R Z6458 u85 85),Z2225,Z2225⟩,⟨Z3108,Z6937,Z3108,Z3108⟩⟩,⟨⟨(R Z665 u69 69),Z4852,(R (R Z7574 u83 83) u85 85),(R Z665 u69 69)⟩,⟨(R u32 Z1633 32),Z5730,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2339,Z6574,Z2339,Z2339⟩,⟨Z3320,(R Z7072 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5072,(R (R Z7651 u85 85) u98 98),(R (R Z958 u17 17) u51 51)⟩,⟨Z1911,Z6028,Z1911,Z1911⟩,⟨(R u112 Z2481 112),Z6740,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3512,(R Z7187 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z289,Z3824,(R Z7325 u83 83),Z289⟩,⟨Z1317,Z5277,(R (R Z7762 u98 98) u118 118),Z1317⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6274 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2964 50),Z6865,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z519,Z4404,(R Z7425 u85 85),Z519⟩,⟨(R (R Z1514 u85 85) u89 89),Z5586,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z6493 u89 89) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3156,(R Z6981 u85 85),Z3156,Z3156⟩⟩,⟨⟨(R Z720 u74 74),Z4919,(R (R (R Z7592 u83 83) u98 98) u118 118),(R Z720 u74 74)⟩,⟨(R u96 Z1656 96),Z5796,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2363 48),(R Z6634 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3352,(R (R Z7113 u85 85) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u116 Z1034 116),Z5120,(R Z7672 u85 85),(R u116 Z1034 116)⟩,⟨Z1943,Z6070,Z1943,Z1943⟩,⟨(R u116 Z2673 116),(R Z6761 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3559,(R (R (R Z7222 u74 74) u83 83) u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3649,(R (R Z7244 u74 74) u89 89),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1159,Z5152,(R Z7698 u89 89),Z1159⟩,⟨Z2002,(R Z6126 u89 89),Z2002,Z2002⟩,⟨Z2754,Z6792,Z2754,Z2754⟩⟩,⟨⟨Z346,Z3866,(R Z7353 u98 98),Z346⟩,⟨Z1385,Z5417,Z7794,Z1385⟩,⟨Z2159,(R Z6330 u118 118),Z2159,Z2159⟩,⟨(R (R Z3021 u51 51) u57 57),Z6899,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z568,Z4648,(R Z7451 u98 98),Z568⟩,⟨(R u96 Z1558 96),Z5674,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,(R Z6530 u89 89),Z2295,Z2295⟩,⟨Z3228,Z7008,Z3228,Z3228⟩⟩,⟨⟨Z767,Z5009,(R Z7615 u83 83),Z767⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5857,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2410 48),Z6696,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3427,Z7137,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z159,Z3707,(R (R Z7267 u74 74) u118 118),Z159⟩,⟨(R u32 Z1203 32),Z5197,(R (R Z7725 u89 89) u118 118),(R u32 Z1203 32)⟩,⟨Z2025,(R (R Z6189 u74 74) u89 89),Z2025,Z2025⟩,⟨Z2833,(R Z6825 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z382,Z3883,Z7374,Z382⟩,⟨(R u32 Z1430 32),Z5480,Z7828,(R u32 Z1430 32)⟩,⟨Z2203,(R (R Z6432 u83 83) u118 118),Z2203,Z2203⟩,⟨Z3056,(R Z6920 u85 85),Z3056,Z3056⟩⟩,⟨⟨Z634,Z4769,Z7483,Z634⟩,⟨(R u96 Z1600 96),Z5705,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2319,(R Z6555 u98 98),Z2319,Z2319⟩,⟨Z3262,Z7035,Z3262,Z3262⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5060,(R (R Z7636 u85 85) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1853,(R Z5964 u74 74),Z1853,Z1853⟩,⟨(R u48 Z2466 48),Z6723,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3456,Z7169,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3761,(R Z7295 u85 85),(R Z192 u67 67)⟩,⟨(R u96 Z1244 96),Z5257,(R Z7744 u98 98),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R Z6230 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2924 113),(R Z6845 u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z473,Z4200,(R (R Z7412 u83 83) u89 89),Z473⟩,⟨Z1477,Z5537,Z1477,Z1477⟩,⟨Z2230,(R Z6467 u85 85),Z2230,Z2230⟩,⟨(R (R Z3126 u53 53) u57 57),Z6945,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4868,(R (R (R Z7578 u83 83) u89 89) u98 98),(R Z670 u69 69)⟩,⟨(R u96 Z1644 96),Z5742,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2343,Z6590,Z2343,Z2343⟩,⟨Z3324,(R (R Z7096 u83 83) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z989,Z5091,(R Z7657 u85 85),Z989⟩,⟨(R Z1922 u69 69),(R Z6036 u74 74),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u112 Z2485 112),Z6745,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3521,(R (R Z7192 u74 74) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3829,(R Z7330 u83 83),(R Z294 u69 69)⟩,⟨(R u82 Z1351 82),Z5287,(R Z7766 u98 98),(R u82 Z1351 82)⟩,⟨Z2122,Z6284,Z2122,Z2122⟩,⟨Z2979,(R Z6876 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4512,(R Z7431 u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5596,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),(R Z6498 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3166,(R (R Z6987 u89 89) u118 118),Z3166,Z3166⟩⟩,⟨⟨Z735,Z4932,(R (R Z7596 u83 83) u98 98),Z735⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5807,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2377 112),Z6642,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,(R (R Z7118 u89 89) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5128,(R (R Z7681 u85 85) u118 118),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6076,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6767 u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3566,(R (R Z7226 u74 74) u83 83),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3665,(R (R Z7248 u74 74) u98 98),(R u1 Z39 1)⟩,⟨Z1164,Z5163,(R (R Z7707 u89 89) u118 118),Z1164⟩,⟨Z2010,Z6138,Z2010,Z2010⟩,⟨Z2796,(R Z6809 u83 83),Z2796,Z2796⟩⟩,⟨⟨(R Z351 u67 67),Z3871,(R Z7358 u98 98),(R Z351 u67 67)⟩,⟨(R Z1409 u89 89),Z5430,(R Z7809 u118 118),(R Z1409 u89 89)⟩,⟨(R Z2183 u98 98),Z6346,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3031,(R (R Z6904 u74 74) u83 83),Z3031,Z3031⟩⟩,⟨⟨Z590,Z4676,Z7457,Z590⟩,⟨Z1572,Z5679,Z1572,Z1572⟩,⟨Z2305,(R Z6535 u98 98),Z2305,Z2305⟩,⟨Z3235,(R Z7017 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z772,Z5022,(R (R Z7624 u83 83) u118 118),Z772⟩,⟨(R (R Z1814 u67 67) u115 115),Z5865,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2430 112),Z6704,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,Z7144,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3716,(R (R Z7273 u74 74) u118 118),(R Z164 u3 3)⟩,⟨(R u32 Z1215 32),Z5217,(R Z7729 u89 89),(R u32 Z1215 32)⟩,⟨Z2029,(R (R Z6196 u74 74) u98 98),Z2029,Z2029⟩,⟨(R Z2838 u115 115),(R (R Z6829 u89 89) u98 98),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z391,Z4020,Z7379,Z391⟩,⟨(R u96 Z1444 96),Z5499,(R Z7844 u118 118),(R u96 Z1444 96)⟩,⟨Z2212,(R Z6444 u83 83),Z2212,Z2212⟩,⟨(R Z3078 u52 52),(R Z6927 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4799,Z7487,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z5712,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2329,(R Z6559 u98 98),Z2329,Z2329⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7043 u74 74) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u82 Z926 82),Z5064,(R (R Z7642 u85 85) u89 89),(R u82 Z926 82)⟩,⟨(R Z1866 u98 98),(R Z5990 u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2473 112),Z6729,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3498,(R (R Z7175 u74 74) u83 83),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z263,Z3776,Z7303,Z263⟩,⟨Z1255,Z5261,(R (R Z7749 u98 98) u118 118),Z1255⟩,⟨(R u112 Z2073 112),(R Z6244 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R Z6851 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z478,Z4236,(R Z7416 u83 83),Z478⟩,⟨Z1483,Z5562,Z1483,Z1483⟩,⟨Z2235,(R (R Z6475 u85 85) u118 118),Z2235,Z2235⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6967 u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z678,Z4904,(R (R (R Z7583 u83 83) u89 89) u118 118),Z678⟩,⟨(R u96 Z1648 96),Z5746,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2347,Z6602,Z2347,Z2347⟩,⟨Z3328,(R (R Z7102 u83 83) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z5103,(R (R Z7662 u85 85) u118 118),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1928,(R Z6050 u83 83),Z1928,Z1928⟩,⟨(R u113 Z2518 113),(R (R Z6751 u74 74) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3527,(R Z7200 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3852,(R Z7336 u85 85),(R Z298 u69 69)⟩,⟨Z1363,Z5301,(R Z7771 u118 118),Z1363⟩,⟨Z2134,(R Z6298 u83 83),Z2134,Z2134⟩,⟨Z2991,Z6880,Z2991,Z2991⟩⟩,⟨⟨Z541,Z4560,(R Z7435 u89 89),Z541⟩,⟨(R u32 Z1523 32),Z5605,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),(R Z6506 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3179,(R Z6991 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z739,Z4968,(R Z7601 u83 83),Z739⟩,⟨Z1725,Z5813,Z1725,Z1725⟩,⟨(R u112 Z2387 112),Z6652,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3390,(R Z7124 u89 89),Z3390,Z3390⟩⟩,⟨⟨Z1099,Z5137,(R Z7685 u85 85),Z1099⟩,⟨(R (R Z1975 u98 98) u118 118),Z6088,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2719 113),Z6772,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3613,(R (R Z7230 u74 74) u85 85),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3677,(R (R Z7253 u74 74) u98 98),(R u65 Z62 65)⟩,⟨Z1173,Z5177,(R Z7711 u89 89),Z1173⟩,⟨Z2016,Z6158,Z2016,Z2016⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6815 u83 83),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z365,Z3875,Z7362,Z365⟩,⟨Z1413,Z5459,Z7814,Z1413⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z6410 u83 83) u98 98),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3044,(R Z6908 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z613 u74 74),Z4742,(R Z7463 u118 118),(R Z613 u74 74)⟩,⟨(R u32 Z1576 32),Z5690,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2310,(R Z6542 u98 98),Z2310,Z2310⟩,⟨Z3251,Z7021,Z3251,Z3251⟩⟩,⟨⟨Z777,Z5045,(R Z7628 u83 83),Z777⟩,⟨Z1822,Z5872,Z1822,Z1822⟩,⟨(R u112 Z2434 112),Z6713,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,Z7155,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z184,Z3733,(R (R Z7285 u74 74) u118 118),Z184⟩,⟨(R u32 Z1221 32),Z5230,(R Z7734 u98 98),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z6207 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2844,(R Z6835 u89 89),Z2844,Z2844⟩⟩,⟨⟨Z405,Z4092,(R Z7390 u118 118),Z405⟩,⟨(R u96 Z1452 96),Z5508,(R Z7848 u118 118),(R u96 Z1452 96)⟩,⟨Z2218,(R (R Z6453 u85 85) u98 98),Z2218,Z2218⟩,⟨(R u116 Z3087 116),(R Z6933 u83 83),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z650,Z4812,(R (R Z7569 u83 83) u85 85),Z650⟩,⟨(R u96 Z1608 96),Z5723,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2334,(R Z6563 u98 98),Z2334,Z2334⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7058 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z5068,(R (R (R Z7647 u85 85) u98 98) u118 118),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6004,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R Z6735 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3505,(R Z7181 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3817,(R (R Z7321 u83 83) u89 89),(R Z270 u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5265,(R Z7753 u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2084,(R Z6254 u98 98),Z2084,Z2084⟩,⟨Z2959,Z6860,Z2959,Z2959⟩⟩,⟨⟨(R Z483 u9 9),Z4376,(R Z7421 u83 83),(R Z483 u9 9)⟩,⟨Z1490,Z5579,Z1490,Z1490⟩,⟨Z2239,(R Z6484 u85 85),Z2239,Z2239⟩,⟨Z3152,(R (R Z6977 u85 85) u118 118),Z3152,Z3152⟩⟩,⟨⟨Z695,Z4912,(R (R Z7587 u83 83) u89 89),Z695⟩,⟨(R u96 Z1652 96),Z5752,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2352 48),Z6624,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,(R (R Z7107 u85 85) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),Z5107,(R Z7666 u85 85),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z1933,(R Z6061 u98 98),Z1933,Z1933⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6756 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3536,(R (R (R Z7217 u74 74) u83 83) u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z309,Z3857,(R Z7342 u85 85),Z309⟩,⟨Z1372,Z5306,Z7778,Z1372⟩,⟨Z2143,(R Z6308 u89 89),Z2143,Z2143⟩,⟨(R Z2997 u114 114),(R Z6884 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z551,Z4596,(R Z7442 u89 89),Z551⟩,⟨(R u32 Z1534 32),Z5624,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),(R (R Z6514 u89 89) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3190,(R (R Z6996 u98 98) u118 118),Z3190,Z3190⟩⟩,⟨⟨Z747,Z4992,(R Z7605 u83 83),Z747⟩,⟨(R u50 Z1729 50),Z5825,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u48 Z2402 48),(R Z6680 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,(R Z7128 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R Z1121 u18 18),Z5141,(R (R Z7689 u89 89) u98 98),(R Z1121 u18 18)⟩,⟨Z1987,Z6099,Z1987,Z1987⟩,⟨(R u50 Z2746 50),Z6778,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3617,(R (R Z7235 u74 74) u85 85),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R (R Z7240 u74 74) u89 89),(R u65 Z21 65)⟩,⟨Z1149,Z5146,(R (R Z7695 u89 89) u98 98),Z1149⟩,⟨Z1996,Z6110,Z1996,Z1996⟩,⟨(R u50 Z2751 50),(R Z6788 u118 118),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3862,(R Z7350 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨Z1378,Z5368,(R Z7789 u118 118),Z1378⟩,⟨Z2154,Z6320,Z2154,Z2154⟩,⟨Z3009,(R Z6896 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z564 u67 67),Z4628,(R (R Z7448 u98 98) u118 118),(R Z564 u67 67)⟩,⟨(R u96 Z1549 96),Z5661,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),(R Z6523 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,Z7001,Z3211,Z3211⟩⟩,⟨⟨Z764,Z5005,(R Z7611 u83 83),Z764⟩,⟨Z1765,Z5846,Z1765,Z1765⟩,⟨(R u48 Z2407 48),(R Z6686 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3418,(R Z7134 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z156,Z3703,(R (R Z7260 u74 74) u118 118),Z156⟩,⟨(R (R Z1197 u83 83) u85 85),Z5186,(R Z7717 u89 89),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2022,(R (R Z6184 u74 74) u83 83),Z2022,Z2022⟩,⟨Z2822,(R Z6821 u85 85),Z2822,Z2822⟩⟩,⟨⟨Z378,Z3880,Z7369,Z378⟩,⟨(R u32 Z1424 32),Z5476,(R Z7824 u118 118),(R u32 Z1424 32)⟩,⟨Z2193,(R (R Z6429 u83 83) u118 118),Z2193,Z2193⟩,⟨(R Z3051 u115 115),(R Z6914 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z621,Z4760,(R Z7480 u118 118),Z621⟩,⟨(R u32 Z1581 32),Z5699,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,(R (R Z6552 u98 98) u118 118),Z2315,Z2315⟩,⟨Z3258,Z7031,Z3258,Z3258⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5057,(R (R (R Z7633 u85 85) u89 89) u98 98),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1850 116),Z5951,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2457 48),(R Z6719 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3451,(R Z7166 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3758,(R Z7291 u74 74),(R Z189 u67 67)⟩,⟨(R u96 Z1238 96),Z5253,(R Z7740 u98 98),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R Z6224 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z2873 116),(R Z6841 u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z470,Z4148,Z7396,Z470⟩,⟨Z1471,Z5531,Z1471,Z1471⟩,⟨Z2226,(R Z6460 u85 85),Z2226,Z2226⟩,⟨Z3109,Z6939,Z3109,Z3109⟩⟩,⟨⟨(R Z666 u69 69),Z4854,(R (R Z7575 u83 83) u85 85),(R Z666 u69 69)⟩,⟨(R u32 Z1636 32),Z5731,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2340,Z6576,Z2340,Z2340⟩,⟨Z3321,Z7073,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5077,(R Z7652 u85 85),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1918,Z6030,Z1918,Z1918⟩,⟨(R u112 Z2482 112),Z6741,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3514,(R (R Z7189 u74 74) u83 83),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z290,Z3825,(R (R Z7327 u83 83) u118 118),Z290⟩,⟨(R Z1329 u18 18),Z5278,(R Z7763 u98 98),(R Z1329 u18 18)⟩,⟨Z2110,(R Z6276 u118 118),Z2110,Z2110⟩,⟨Z2965,Z6868,Z2965,Z2965⟩⟩,⟨⟨Z522,Z4484,(R Z7427 u85 85),Z522⟩,⟨(R Z1515 u89 89),Z5589,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6494 u89 89) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3157,(R (R Z6982 u89 89) u98 98),Z3157,Z3157⟩⟩,⟨⟨Z721,Z4926,(R (R Z7593 u83 83) u98 98),Z721⟩,⟨(R u96 Z1657 96),Z5797,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2364 48),(R Z6635 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3359,(R Z7115 u85 85),Z3359,Z3359⟩⟩,⟨⟨Z1044,Z5122,(R (R Z7678 u85 85) u118 118),Z1044⟩,⟨Z1950,Z6073,Z1950,Z1950⟩,⟨(R u116 Z2674 116),(R Z6762 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3560,(R (R Z7223 u74 74) u83 83),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,(R (R Z7245 u74 74) u89 89),Z35⟩,⟨Z1160,Z5158,(R (R Z7700 u89 89) u118 118),Z1160⟩,⟨Z2004,(R Z6129 u98 98),Z2004,Z2004⟩,⟨(R Z2758 u53 53),(R (R Z6806 u83 83) u85 85),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3868,(R Z7354 u98 98),(R (R Z347 u67 67) u69 69)⟩,⟨Z1405,Z5422,(R Z7798 u118 118),Z1405⟩,⟨Z2162,(R Z6332 u118 118),Z2162,Z2162⟩,⟨(R (R Z3023 u51 51) u57 57),Z6900,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z574,Z4652,(R Z7452 u98 98),Z574⟩,⟨(R u96 Z1559 96),Z5676,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2300,(R Z6532 u89 89),Z2300,Z2300⟩,⟨Z3232,(R Z7011 u118 118),Z3232,Z3232⟩⟩,⟨⟨Z768,Z5011,(R Z7616 u83 83),Z768⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5859,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2411 48),Z6698,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3428,(R Z7140 u118 118),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z161,Z3708,(R Z7268 u74 74),Z161⟩,⟨(R u32 Z1206 32),Z5203,(R (R Z7726 u89 89) u118 118),(R u32 Z1206 32)⟩,⟨Z2026,(R (R Z6190 u74 74) u89 89),Z2026,Z2026⟩,⟨(R Z2834 u115 115),(R Z6826 u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z383,Z3884,Z7375,Z383⟩,⟨(R u32 Z1431 32),Z5484,Z7829,(R u32 Z1431 32)⟩,⟨Z2204,(R Z6436 u83 83),Z2204,Z2204⟩,⟨(R Z3074 u52 52),(R Z6922 u98 98),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4773,Z7484,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z5706,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,(R Z6556 u98 98),Z2326,Z2326⟩,⟨Z3264,Z7036,Z3264,Z3264⟩⟩,⟨⟨(R u82 Z920 82),Z5061,(R (R (R Z7638 u85 85) u89 89) u118 118),(R u82 Z920 82)⟩,⟨(R u116 Z1854 116),(R Z5982 u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2467 48),Z6724,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3460,Z7170,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z247,Z3762,(R Z7296 u89 89),Z247⟩,⟨(R u96 Z1245 96),Z5258,(R Z7745 u98 98),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R Z6231 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2927 113),(R Z6846 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z474,Z4212,(R (R Z7413 u83 83) u98 98),Z474⟩,⟨Z1479,Z5538,Z1479,Z1479⟩,⟨Z2231,(R Z6468 u85 85),Z2231,Z2231⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6960 u83 83) u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z4870,(R (R Z7579 u83 83) u89 89),Z671⟩,⟨(R u96 Z1645 96),Z5743,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2344,Z6595,Z2344,Z2344⟩,⟨Z3325,(R (R Z7097 u83 83) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z995,Z5093,(R Z7658 u85 85),Z995⟩,⟨(R Z1923 u69 69),Z6038,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u112 Z2487 112),Z6747,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3522,(R Z7195 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3830,(R (R Z7332 u85 85) u89 89),(R Z295 u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5293,(R Z7767 u98 98),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2130,Z6288,Z2130,Z2130⟩,⟨Z2984,(R Z6877 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4524,(R Z7432 u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5601,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),(R Z6500 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,(R Z6988 u89 89),Z3167,Z3167⟩⟩,⟨⟨Z736,Z4935,(R Z7597 u83 83),Z736⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5809,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2378 112),Z6644,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3384,(R Z7119 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5129,(R Z7682 u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1972 u98 98),(R Z6082 u118 118),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6768 u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3572,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3666,(R (R Z7249 u74 74) u98 98),(R u1 Z40 1)⟩,⟨Z1165,Z5164,(R Z7708 u89 89),Z1165⟩,⟨Z2013,Z6142,Z2013,Z2013⟩,⟨Z2797,(R Z6810 u83 83),Z2797,Z2797⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3872,(R Z7359 u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5445,(R Z7810 u118 118),(R (R Z1410 u83 83) u89 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6348,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3032,(R (R Z6905 u74 74) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z591,Z4720,Z7458,Z591⟩,⟨(R u32 Z1573 32),Z5681,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2306,(R Z6536 u98 98),Z2306,Z2306⟩,⟨Z3236,Z7018,Z3236,Z3236⟩⟩,⟨⟨Z773,Z5025,(R (R Z7625 u83 83) u118 118),Z773⟩,⟨(R (R Z1815 u67 67) u115 115),Z5868,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2431 112),Z6708,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,(R Z7147 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3719,(R Z7277 u74 74),(R Z165 u3 3)⟩,⟨(R u32 Z1216 32),Z5221,(R Z7730 u89 89),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R Z6202 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2839 u115 115),(R Z6831 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z392,Z4028,Z7382,Z392⟩,⟨(R u96 Z1445 96),Z5501,(R Z7845 u118 118),(R u96 Z1445 96)⟩,⟨Z2214,(R Z6446 u83 83),Z2214,Z2214⟩,⟨(R u116 Z3080 116),Z6928,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z645,Z4802,Z7488,Z645⟩,⟨(R u96 Z1605 96),Z5718,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2331,(R Z6560 u98 98),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7048 u74 74) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5065,(R (R Z7643 u85 85) u98 98),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1871,(R Z5991 u98 98),Z1871,Z1871⟩,⟨(R u112 Z2474 112),Z6730,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,(R (R Z7176 u74 74) u85 85),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z267,Z3778,Z7305,Z267⟩,⟨(R (R Z1275 u9 9) u17 17),Z5262,(R Z7750 u98 98),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2074 112),(R Z6246 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,Z6854,Z2946,Z2946⟩⟩,⟨⟨Z479,Z4284,(R (R Z7418 u83 83) u118 118),Z479⟩,⟨Z1484,Z5564,Z1484,Z1484⟩,⟨Z2236,(R (R Z6476 u85 85) u118 118),Z2236,Z2236⟩,⟨Z3133,(R Z6969 u83 83),Z3133,Z3133⟩⟩,⟨⟨Z679,Z4909,(R (R Z7584 u83 83) u89 89),Z679⟩,⟨(R u96 Z1649 96),Z5748,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2349 48),(R Z6610 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,(R Z7104 u83 83),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1012 u18 18) u52 52),Z5104,(R Z7663 u85 85),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1930,(R Z6054 u85 85),Z1930,Z1930⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R Z6752 u74 74) u85 85),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3528,(R Z7201 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z299,Z3854,(R (R Z7338 u85 85) u118 118),Z299⟩,⟨Z1364,Z5303,Z7772,Z1364⟩,⟨Z2135,(R Z6302 u85 85),Z2135,Z2135⟩,⟨(R Z2993 u114 114),Z6881,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z542,Z4568,(R Z7437 u89 89),Z542⟩,⟨(R u32 Z1531 32),Z5610,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),(R Z6507 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,(R Z6992 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z740,Z4980,(R Z7602 u83 83),Z740⟩,⟨(R u50 Z1726 50),Z5814,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2388 112),(R Z6673 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3392,(R Z7125 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z1103,Z5138,(R Z7686 u85 85),Z1103⟩,⟨(R (R Z1976 u98 98) u118 118),Z6090,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2724 113),(R Z6774 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3614,(R (R Z7231 u74 74) u85 85),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3680,(R (R Z7254 u74 74) u98 98),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1184,Z5178,(R (R Z7713 u89 89) u118 118),Z1184⟩,⟨Z2018,Z6162,Z2018,Z2018⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6816 u83 83),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z372,Z3876,(R Z7365 u118 118),Z372⟩,⟨(R u32 Z1414 32),Z5463,Z7815,(R u32 Z1414 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z6411 u83 83) u98 98),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3046 u115 115),(R Z6909 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z614 u74 74),Z4751,(R Z7469 u118 118),(R Z614 u74 74)⟩,⟨(R u32 Z1577 32),Z5692,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,(R Z6544 u98 98),Z2311,Z2311⟩,⟨Z3252,(R Z7027 u118 118),Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5051,(R Z7629 u83 83),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1827,Z5883,Z1827,Z1827⟩,⟨(R u112 Z2435 112),(R Z6714 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3445,Z7157,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z185,Z3735,(R (R Z7286 u74 74) u118 118),Z185⟩,⟨(R u96 Z1229 96),Z5236,(R (R Z7736 u98 98) u118 118),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),(R Z6208 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2862 u52 52),(R Z6837 u89 89),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R u65 Z443 65),Z4096,(R Z7391 u118 118),(R u65 Z443 65)⟩,⟨(R u96 Z1456 96),Z5521,Z7850,(R u96 Z1456 96)⟩,⟨Z2219,(R (R Z6454 u85 85) u98 98),Z2219,Z2219⟩,⟨(R u116 Z3092 116),(R Z6934 u85 85),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z651,Z4817,(R (R Z7570 u83 83) u85 85),Z651⟩,⟨Z1624,Z5724,Z1624,Z1624⟩,⟨Z2335,(R Z6564 u98 98),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7059,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z5069,(R (R Z7648 u85 85) u98 98),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6012 u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2478 112),(R Z6736 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3506,(R (R Z7183 u74 74) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3820,(R (R Z7322 u83 83) u98 98),(R Z272 u5 5)⟩,⟨Z1307,Z5266,(R (R Z7759 u98 98) u118 118),Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6256 u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u50 Z2960 50),Z6861,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R Z484 u9 9),Z4392,(R Z7422 u83 83),(R Z484 u9 9)⟩,⟨Z1502,Z5582,Z1502,Z1502⟩,⟨Z2240,(R Z6488 u85 85),Z2240,Z2240⟩,⟨Z3153,(R Z6978 u85 85),Z3153,Z3153⟩⟩,⟨⟨Z697,Z4914,(R (R Z7588 u83 83) u98 98),Z697⟩,⟨(R u96 Z1653 96),Z5788,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2359 48),Z6627,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,(R (R Z7108 u85 85) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u82 Z1029 82),Z5110,(R (R Z7668 u85 85) u118 118),(R u82 Z1029 82)⟩,⟨Z1934,(R Z6062 u98 98),Z1934,Z1934⟩,⟨(R (R u50 (R Z2548 u18 18) 50) u52 52),(R Z6757 u74 74),(R (R u50 (R Z2548 u18 18) 50) u52 52),(R (R u50 (R Z2548 u18 18) 50) u52 52)⟩,⟨Z3543,(R (R Z7218 u74 74) u83 83),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z310,Z3858,(R (R Z7343 u89 89) u98 98),Z310⟩,⟨Z1373,Z5309,Z7779,Z1373⟩,⟨Z2144,(R Z6310 u98 98),Z2144,Z2144⟩,⟨(R Z2998 u114 114),(R Z6891 u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z559 u67 67),Z4600,(R Z7443 u89 89),(R Z559 u67 67)⟩,⟨(R u32 Z1535 32),Z5649,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3191,(R Z6997 u98 98),Z3191,Z3191⟩⟩,⟨⟨Z748,Z4996,(R (R Z7607 u83 83) u118 118),Z748⟩,⟨Z1730,Z5827,Z1730,Z1730⟩,⟨(R u48 Z2403 48),(R Z6681 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,(R Z7129 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u82 Z1133 82),Z5142,(R (R Z7690 u89 89) u98 98),(R u82 Z1133 82)⟩,⟨Z1988,Z6100,Z1988,Z1988⟩,⟨(R u50 Z2747 50),(R Z6780 u83 83),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3618,(R (R Z7236 u74 74) u85 85),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R Z7241 u74 74) u89 89),(R u65 Z23 65)⟩,⟨Z1151,Z5147,(R (R Z7696 u89 89) u98 98),Z1151⟩,⟨Z1999,(R Z6122 u85 85),Z1999,Z1999⟩,⟨(R u50 Z2752 50),Z6789,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3863,(R Z7351 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨Z1380,Z5375,(R Z7790 u118 118),Z1380⟩,⟨Z2156,Z6322,Z2156,Z2156⟩,⟨Z3018,Z6897,Z3018,Z3018⟩⟩,⟨⟨Z565,Z4632,(R Z7449 u98 98),Z565⟩,⟨(R u96 Z1556 96),Z5662,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),(R Z6524 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,Z7002,Z3222,Z3222⟩⟩,⟨⟨Z765,Z5006,(R (R Z7613 u83 83) u118 118),Z765⟩,⟨Z1770,Z5849,Z1770,Z1770⟩,⟨(R u48 Z2408 48),(R Z6688 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3420,(R Z7135 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z157,Z3704,(R Z7262 u74 74),Z157⟩,⟨(R Z1198 u85 85),Z5189,(R (R Z7723 u89 89) u118 118),(R Z1198 u85 85)⟩,⟨Z2023,(R (R Z6186 u74 74) u85 85),Z2023,Z2023⟩,⟨Z2823,(R Z6822 u85 85),Z2823,Z2823⟩⟩,⟨⟨Z379,Z3881,(R Z7372 u118 118),Z379⟩,⟨(R u32 Z1425 32),Z5477,(R Z7825 u118 118),(R u32 Z1425 32)⟩,⟨Z2200,(R (R Z6430 u83 83) u118 118),Z2200,Z2200⟩,⟨Z3052,(R Z6915 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z622,Z4763,(R Z7481 u118 118),Z622⟩,⟨(R u32 Z1582 32),Z5700,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2316,(R Z6553 u98 98),Z2316,Z2316⟩,⟨Z3260,Z7033,Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5058,(R (R Z7634 u85 85) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1851,Z5954,Z1851,Z1851⟩,⟨(R u48 Z2458 48),(R Z6720 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3452,Z7167,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3759,(R Z7292 u74 74),(R Z190 u67 67)⟩,⟨(R u96 Z1241 96),Z5254,(R Z7741 u98 98),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R Z6228 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u118 118),(R (R Z6843 u98 98) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z471,Z4164,Z7397,Z471⟩,⟨Z1474,Z5534,Z1474,Z1474⟩,⟨Z2228,(R Z6462 u85 85),Z2228,Z2228⟩,⟨Z3115,(R Z6941 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z668 u69 69),Z4858,(R (R Z7576 u83 83) u85 85),(R Z668 u69 69)⟩,⟨(R u32 Z1642 32),Z5733,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2341,(R Z6582 u118 118),Z2341,Z2341⟩,⟨Z3322,(R Z7077 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5078,(R Z7653 u85 85),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1919 u69 69),Z6032,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u112 Z2483 112),(R Z6743 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,(R (R Z7190 u74 74) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z291,Z3827,(R Z7328 u83 83),Z291⟩,⟨(R Z1333 u18 18),Z5280,(R Z7764 u98 98),(R Z1333 u18 18)⟩,⟨Z2113,Z6280,Z2113,Z2113⟩,⟨Z2976,(R Z6874 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z531,Z4488,(R (R Z7429 u85 85) u118 118),Z531⟩,⟨(R Z1516 u85 85),Z5592,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2248 48),(R (R Z6495 u89 89) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R Z6984 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z723 u74 74),Z4927,(R (R Z7594 u83 83) u98 98),(R Z723 u74 74)⟩,⟨(R u96 Z1658 96),Z5798,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2375 112),(R Z6636 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3372,(R Z7116 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5126,(R (R Z7679 u85 85) u118 118),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1954,Z6074,Z1954,Z1954⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6763 u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3561,(R (R Z7224 u74 74) u83 83),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3660,(R (R Z7246 u74 74) u89 89),(R u1 Z36 1)⟩,⟨Z1161,Z5159,(R Z7701 u89 89),Z1161⟩,⟨Z2007,(R Z6130 u98 98),Z2007,Z2007⟩,⟨Z2787,(R (R Z6807 u83 83) u89 89),Z2787,Z2787⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3869,(R Z7355 u98 98),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5423,Z7802,(R (R Z1407 u83 83) u89 89)⟩,⟨Z2165,Z6338,Z2165,Z2165⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6901 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z586,Z4656,Z7453,Z586⟩,⟨(R u96 Z1560 96),Z5677,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2301,(R Z6533 u98 98),Z2301,Z2301⟩,⟨Z3233,Z7012,Z3233,Z3233⟩⟩,⟨⟨Z769,Z5014,(R Z7617 u83 83),Z769⟩,⟨Z1796,Z5862,Z1796,Z1796⟩,⟨(R u112 Z2428 112),Z6701,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3430,Z7141,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3710,(R Z7270 u74 74),(R Z162 u3 3)⟩,⟨(R u32 Z1209 32),Z5211,(R Z7727 u89 89),(R u32 Z1209 32)⟩,⟨Z2027,(R (R Z6191 u74 74) u89 89),Z2027,Z2027⟩,⟨(R Z2835 u115 115),(R Z6827 u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z385,Z3885,Z7376,Z385⟩,⟨(R u32 Z1432 32),Z5487,Z7832,(R u32 Z1432 32)⟩,⟨Z2205,(R Z6440 u83 83),Z2205,Z2205⟩,⟨Z3075,Z6924,Z3075,Z3075⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4775,Z7485,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z5707,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,(R Z6557 u98 98),Z2327,Z2327⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7041 u74 74) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u82 Z921 82),Z5062,(R (R Z7639 u85 85) u89 89),(R u82 Z921 82)⟩,⟨(R u116 Z1863 116),(R Z5986 u89 89),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2471 48),(R Z6726 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3465,Z7171,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3763,(R Z7297 u98 98),Z261⟩,⟨(R u96 Z1247 96),Z5259,(R Z7746 u98 98),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),(R Z6232 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),(R Z6847 u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z475,Z4224,(R Z7414 u83 83),Z475⟩,⟨Z1481,Z5540,Z1481,Z1481⟩,⟨Z2232,(R (R Z6473 u85 85) u118 118),Z2232,Z2232⟩,⟨(R Z3128 u57 57),(R (R Z6961 u83 83) u98 98),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z676,Z4875,(R (R Z7580 u83 83) u89 89),Z676⟩,⟨(R u96 Z1646 96),Z5744,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2345,Z6596,Z2345,Z2345⟩,⟨Z3326,(R Z7099 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z997,Z5097,(R Z7659 u85 85),Z997⟩,⟨Z1924,Z6042,Z1924,Z1924⟩,⟨(R u113 Z2515 113),(R Z6748 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3524,(R (R Z7197 u74 74) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3831,(R (R Z7333 u85 85) u98 98),(R Z296 u69 69)⟩,⟨Z1360,Z5298,(R Z7768 u98 98),Z1360⟩,⟨Z2131,Z6290,Z2131,Z2131⟩,⟨Z2985,Z6878,Z2985,Z2985⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4528,(R Z7433 u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5602,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),(R Z6502 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3175,(R Z6989 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z737,Z4955,(R Z7598 u83 83),Z737⟩,⟨Z1723,Z5810,Z1723,Z1723⟩,⟨(R u112 Z2385 112),Z6648,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3385,(R Z7121 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z1095,Z5132,(R Z7683 u85 85),Z1095⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6084 u118 118),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6769 u98 98),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3579,(R (R (R Z7228 u74 74) u85 85) u98 98),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3668,(R (R Z7250 u74 74) u98 98),(R u1 Z42 1)⟩,⟨Z1166,Z5167,(R Z7709 u89 89),Z1166⟩,⟨Z2014,(R Z6150 u118 118),Z2014,Z2014⟩,⟨Z2807,(R (R Z6813 u83 83) u118 118),Z2807,Z2807⟩⟩,⟨⟨Z353,Z3873,(R Z7360 u98 98),Z353⟩,⟨(R Z1411 u83 83),Z5453,(R Z7811 u118 118),(R Z1411 u83 83)⟩,⟨(R Z2185 u74 74),(R (R Z6408 u83 83) u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3035,(R (R Z6906 u74 74) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z600,Z4732,Z7459,Z600⟩,⟨(R u32 Z1574 32),Z5684,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2307,(R Z6538 u98 98),Z2307,Z2307⟩,⟨Z3248,Z7019,Z3248,Z3248⟩⟩,⟨⟨Z774,Z5027,(R (R Z7626 u83 83) u118 118),Z774⟩,⟨(R (R Z1817 u67 67) u115 115),Z5870,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z6710,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3436,Z7149,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z178,Z3721,(R (R Z7283 u74 74) u118 118),Z178⟩,⟨(R u32 Z1218 32),Z5223,(R Z7732 u89 89),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R Z6205 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,(R Z6832 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z403,Z4032,(R Z7388 u118 118),Z403⟩,⟨(R u96 Z1446 96),Z5502,(R Z7846 u118 118),(R u96 Z1446 96)⟩,⟨Z2215,(R (R Z6450 u85 85) u89 89),Z2215,Z2215⟩,⟨Z3081,Z6930,Z3081,Z3081⟩⟩,⟨⟨Z647,Z4804,(R (R (R Z7567 u83 83) u85 85) u89 89),Z647⟩,⟨(R u96 Z1606 96),Z5720,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2332,(R Z6561 u98 98),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7049 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5066,(R (R Z7644 u85 85) u98 98),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1873,(R Z5992 u98 98),Z1873,Z1873⟩,⟨(R u112 Z2475 112),(R Z6731 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3501,(R (R Z7177 u74 74) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3782,Z7306,(R Z268 u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5263,(R Z7751 u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),(R Z6248 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u50 Z2957 50),(R Z6858 u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R Z480 u9 9),Z4288,(R Z7419 u83 83),(R Z480 u9 9)⟩,⟨Z1485,Z5574,Z1485,Z1485⟩,⟨Z2237,(R Z6480 u85 85),Z2237,Z2237⟩,⟨Z3140,(R (R Z6971 u85 85) u89 89),Z3140,Z3140⟩⟩,⟨⟨Z680,Z4910,(R (R Z7585 u83 83) u89 89),Z680⟩,⟨(R u96 Z1650 96),Z5749,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2350 48),(R Z6611 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,(R Z7105 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5105,(R Z7664 u85 85),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1931,(R Z6056 u85 85),Z1931,Z1931⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z6753 u74 74) u89 89),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3531,(R (R (R Z7215 u74 74) u83 83) u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z300,Z3855,(R Z7339 u85 85),Z300⟩,⟨Z1369,Z5304,Z7775,Z1369⟩,⟨Z2136,(R Z6304 u85 85),Z2136,Z2136⟩,⟨(R Z2994 u114 114),Z6882,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z545,Z4572,(R (R Z7439 u89 89) u118 118),Z545⟩,⟨(R u32 Z1532 32),Z5618,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),(R Z6508 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3182,(R Z6993 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z741,Z4982,(R Z7603 u83 83),Z741⟩,⟨Z1727,Z5815,Z1727,Z1727⟩,⟨(R u112 Z2389 112),(R Z6675 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,(R Z7126 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z1104,Z5139,(R Z7687 u85 85),Z1104⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R (R Z2731 u85 85) u118 118),Z6775,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3615,(R (R (R Z7233 u74 74) u85 85) u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3684,(R (R Z7255 u74 74) u98 98),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1194,Z5183,(R Z7714 u89 89),Z1194⟩,⟨Z2019,Z6166,Z2019,Z2019⟩,⟨Z2815,(R Z6817 u83 83),Z2815,Z2815⟩⟩,⟨⟨Z374,Z3877,Z7366,Z374⟩,⟨(R u32 Z1418 32),Z5473,Z7816,(R u32 Z1418 32)⟩,⟨Z2189,(R (R Z6412 u83 83) u98 98),Z2189,Z2189⟩,⟨(R Z3047 u115 115),(R Z6910 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z616,Z4754,Z7470,Z616⟩,⟨(R u32 Z1578 32),Z5694,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,(R (R Z6549 u98 98) u118 118),Z2312,Z2312⟩,⟨Z3255,(R Z7028 u118 118),Z3255,Z3255⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5053,(R Z7630 u83 83),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1831,(R Z5887 u74 74),Z1831,Z1831⟩,⟨(R u112 Z2436 112),Z6715,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3446,(R Z7163 u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z186,Z3739,(R Z7288 u74 74),Z186⟩,⟨(R u96 Z1232 96),Z5240,(R Z7737 u98 98),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2865 u52 52),(R Z6838 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z4100,Z7392,(R u65 Z447 65)⟩,⟨(R u96 Z1457 96),Z5526,Z7851,(R u96 Z1457 96)⟩,⟨Z2223,(R (R Z6455 u85 85) u98 98),Z2223,Z2223⟩,⟨Z3101,(R Z6935 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z656,Z4839,(R (R Z7571 u83 83) u85 85),Z656⟩,⟨(R u32 Z1628 32),Z5727,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2337,(R Z6566 u98 98),Z2337,Z2337⟩,⟨Z3317,(R Z7063 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z941,Z5070,(R (R Z7649 u85 85) u98 98),Z941⟩,⟨Z1899,Z6020,Z1899,Z1899⟩,⟨(R u112 Z2479 112),(R Z6737 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3508,(R Z7184 u74 74),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z284,Z3821,(R Z7323 u83 83),Z284⟩,⟨Z1310,Z5267,(R (R Z7760 u98 98) u118 118),Z1310⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6260,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2961 50),Z6862,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z512,Z4396,(R (R Z7423 u85 85) u89 89),Z512⟩,⟨Z1508,Z5583,Z1508,Z1508⟩,⟨Z2241,(R Z6490 u85 85),Z2241,Z2241⟩,⟨Z3154,(R Z6979 u85 85),Z3154,Z3154⟩⟩,⟨⟨Z705,Z4915,(R (R Z7589 u83 83) u98 98),Z705⟩,⟨(R u96 Z1654 96),Z5792,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2361 48),Z6628,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,(R Z7110 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),Z5116,(R Z7670 u85 85),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z1937,(R Z6064 u98 98),Z1937,Z1937⟩,⟨(R u116 Z2671 116),(R (R Z6759 u74 74) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3555,(R (R Z7219 u74 74) u83 83),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z320,Z3859,(R Z7345 u89 89),Z320⟩,⟨Z1374,Z5312,Z7780,Z1374⟩,⟨Z2145,Z6314,Z2145,Z2145⟩,⟨Z2999,Z6892,Z2999,Z2999⟩⟩,⟨⟨(R Z560 u67 67),Z4604,(R Z7444 u98 98),(R Z560 u67 67)⟩,⟨(R u96 Z1546 96),Z5652,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),(R Z6520 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3206 u118 118),(R Z6998 u98 98),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z749,Z5000,(R Z7608 u83 83),Z749⟩,⟨(R u50 Z1731 50),Z5836,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u48 Z2404 48),(R Z6682 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3399,(R Z7130 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u82 Z1138 82),Z5143,(R (R (R Z7692 u89 89) u98 98) u118 118),(R u82 Z1138 82)⟩,⟨Z1989,(R Z6102 u74 74),Z1989,Z1989⟩,⟨Z2748,(R Z6781 u85 85),Z2748,Z2748⟩,⟨Z3619,(R (R Z7237 u74 74) u85 85),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3647,(R (R (R Z7243 u74 74) u89 89) u118 118),(R u65 Z32 65)⟩,⟨Z1154,Z5150,(R Z7697 u89 89),Z1154⟩,⟨Z2001,(R Z6124 u85 85),Z2001,Z2001⟩,⟨(R u50 Z2753 50),Z6791,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z335,Z3864,(R Z7352 u89 89),Z335⟩,⟨Z1383,Z5383,Z7792,Z1383⟩,⟨Z2157,Z6324,Z2157,Z2157⟩,⟨(R (R Z3020 u51 51) u57 57),Z6898,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4640,(R Z7450 u98 98),Z567⟩,⟨(R u96 Z1557 96),Z5673,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),(R Z6528 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3223,(R Z7004 u118 118),Z3223,Z3223⟩⟩,⟨⟨Z766,Z5007,(R Z7614 u83 83),Z766⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5852,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2409 48),Z6692,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3424,(R Z7136 u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z158,Z3706,(R Z7265 u74 74),Z158⟩,⟨(R (R Z1200 u83 83) u85 85),Z5192,(R (R Z7724 u89 89) u118 118),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2024,(R (R Z6188 u74 74) u85 85),Z2024,Z2024⟩,⟨Z2827,(R (R Z6824 u85 85) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z380,Z3882,Z7373,Z380⟩,⟨(R u32 Z1426 32),Z5479,(R Z7826 u118 118),(R u32 Z1426 32)⟩,⟨Z2201,(R (R Z6431 u83 83) u118 118),Z2201,Z2201⟩,⟨Z3055,(R Z6916 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z628,Z4767,(R Z7482 u118 118),Z628⟩,⟨(R u96 Z1599 96),Z5704,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2318,(R Z6554 u98 98),Z2318,Z2318⟩,⟨Z3261,Z7034,Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5059,(R (R Z7635 u85 85) u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1852 116),(R Z5962 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2461 48),(R Z6721 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3454,Z7168,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3760,(R Z7294 u83 83),(R Z191 u67 67)⟩,⟨(R u96 Z1242 96),Z5256,(R (R Z7743 u98 98) u118 118),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R Z6229 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2921 113),(R Z6844 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z472,Z4172,(R (R Z7411 u83 83) u85 85),Z472⟩,⟨Z1476,Z5536,Z1476,Z1476⟩,⟨Z2229,(R Z6466 u85 85),Z2229,Z2229⟩,⟨Z3121,Z6942,Z3121,Z3121⟩⟩,⟨⟨(R Z669 u69 69),Z4861,(R (R Z7577 u83 83) u85 85),(R Z669 u69 69)⟩,⟨(R u96 Z1643 96),Z5738,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2342,(R Z6584 u118 118),Z2342,Z2342⟩,⟨Z3323,Z7081,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5083,(R (R Z7655 u85 85) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1920 u69 69),(R Z6034 u74 74),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u112 Z2484 112),Z6744,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3519,(R (R Z7191 u74 74) u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z293,Z3828,(R Z7329 u83 83),Z293⟩,⟨(R u82 Z1348 82),Z5284,(R Z7765 u98 98),(R u82 Z1348 82)⟩,⟨Z2116,Z6282,Z2116,Z2116⟩,⟨Z2978,(R Z6875 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4492,(R Z7430 u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5594,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z6496 u89 89) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,(R Z6985 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z724,Z4930,(R (R Z7595 u83 83) u98 98),Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5800,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2376 112),Z6640,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,(R Z7117 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5127,(R (R Z7680 u85 85) u118 118),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1959,Z6075,Z1959,Z1959⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6766 u83 83),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3564,(R (R Z7225 u74 74) u83 83),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3663,(R (R Z7247 u74 74) u89 89),(R u1 Z37 1)⟩,⟨Z1163,Z5160,(R Z7704 u89 89),Z1163⟩,⟨Z2009,(R Z6131 u98 98),Z2009,Z2009⟩,⟨Z2795,(R (R Z6808 u83 83) u98 98),Z2795,Z2795⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3870,(R (R Z7357 u98 98) u118 118),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5427,(R Z7808 u118 118),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2168,Z6344,Z2168,Z2168⟩,⟨Z3028,(R Z6902 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z588,Z4664,(R Z7456 u118 118),Z588⟩,⟨(R u96 Z1561 96),Z5678,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2303,(R Z6534 u98 98),Z2303,Z2303⟩,⟨Z3234,Z7013,Z3234,Z3234⟩⟩,⟨⟨Z771,Z5016,(R (R Z7623 u83 83) u118 118),Z771⟩,⟨(R Z1812 u115 115),Z5864,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2429 112),Z6703,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,Z7142,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3715,(R Z7271 u74 74),(R Z163 u3 3)⟩,⟨(R u32 Z1212 32),Z5213,(R Z7728 u89 89),(R u32 Z1212 32)⟩,⟨Z2028,(R (R Z6194 u74 74) u98 98),Z2028,Z2028⟩,⟨(R Z2836 u115 115),(R Z6828 u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z386,Z3886,(R Z7378 u118 118),Z386⟩,⟨(R u96 Z1440 96),Z5493,(R Z7843 u118 118),(R u96 Z1440 96)⟩,⟨Z2209,(R Z6442 u83 83),Z2209,Z2209⟩,⟨(R Z3077 u52 52),Z6925,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4779,Z7486,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z5710,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2328,(R Z6558 u98 98),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7042 u74 74) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u82 Z923 82),Z5063,(R (R Z7641 u85 85) u89 89),(R u82 Z923 82)⟩,⟨(R u116 Z1864 116),(R Z5989 u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2472 112),Z6727,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3467,(R Z7173 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z262,Z3764,(R Z7302 u118 118),Z262⟩,⟨Z1250,Z5260,(R Z7747 u98 98),Z1250⟩,⟨(R u112 Z2071 112),Z6236,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),Z6848,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z477,Z4232,(R Z7415 u83 83),Z477⟩,⟨Z1482,Z5541,Z1482,Z1482⟩,⟨Z2234,(R (R Z6474 u85 85) u118 118),Z2234,Z2234⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6966 u83 83) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z677,Z4903,(R (R Z7581 u83 83) u89 89),Z677⟩,⟨(R u96 Z1647 96),Z5745,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2346,Z6598,Z2346,Z2346⟩,⟨Z3327,(R Z7100 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R Z1010 u18 18),Z5101,(R Z7660 u85 85),(R Z1010 u18 18)⟩,⟨Z1927,Z6044,Z1927,Z1927⟩,⟨(R u113 Z2516 113),(R Z6749 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3525,(R Z7198 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3832,(R Z7335 u85 85),(R Z297 u69 69)⟩,⟨Z1362,Z5299,Z7769,Z1362⟩,⟨Z2133,Z6292,Z2133,Z2133⟩,⟨Z2988,Z6879,Z2988,Z2988⟩⟩,⟨⟨Z539,Z4536,(R (R Z7434 u89 89) u98 98),Z539⟩,⟨(R u32 Z1522 32),Z5603,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R Z6505 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3176,(R Z6990 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z738,Z4957,(R (R Z7600 u83 83) u118 118),Z738⟩,⟨(R u50 Z1724 50),Z5811,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2386 112),Z6650,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3388,(R (R Z7123 u89 89) u118 118),Z3388,Z3388⟩⟩,⟨⟨Z1098,Z5133,(R Z7684 u85 85),Z1098⟩,⟨(R Z1974 u118 118),Z6086,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2718 113),Z6771,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3591,(R (R Z7229 u74 74) u85 85),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3670,(R (R (R Z7252 u74 74) u98 98) u118 118),(R u1 Z44 1)⟩,⟨Z1167,Z5173,(R Z7710 u89 89),Z1167⟩,⟨Z2015,Z6156,Z2015,Z2015⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6814 u83 83),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z354,Z3874,(R Z7361 u98 98),Z354⟩,⟨(R (R Z1412 u83 83) u89 89),Z5455,Z7812,(R (R Z1412 u83 83) u89 89)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z6409 u83 83) u98 98),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3037,(R (R Z6907 u74 74) u98 98),Z3037,Z3037⟩⟩,⟨⟨(R Z612 u74 74),Z4741,Z7460,(R Z612 u74 74)⟩,⟨(R u32 Z1575 32),Z5686,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2308,(R Z6540 u98 98),Z2308,Z2308⟩,⟨Z3250,Z7020,Z3250,Z3250⟩⟩,⟨⟨Z775,Z5028,(R Z7627 u83 83),Z775⟩,⟨Z1818,Z5871,Z1818,Z1818⟩,⟨(R u112 Z2433 112),Z6712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,(R Z7153 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z180,Z3724,(R (R Z7284 u74 74) u118 118),Z180⟩,⟨(R u32 Z1219 32),Z5224,(R Z7733 u98 98),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z6206 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2843,(R (R Z6834 u89 89) u118 118),Z2843,Z2843⟩⟩,⟨⟨Z404,Z4068,(R Z7389 u118 118),Z404⟩,⟨(R u96 Z1451 96),Z5505,(R Z7847 u118 118),(R u96 Z1451 96)⟩,⟨Z2217,(R (R Z6452 u85 85) u89 89),Z2217,Z2217⟩,⟨(R u116 Z3086 116),Z6931,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z648,Z4805,(R (R (R Z7568 u83 83) u85 85) u98 98),Z648⟩,⟨(R u96 Z1607 96),Z5721,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2333,(R Z6562 u98 98),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7052 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z5067,(R (R Z7645 u85 85) u98 98),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6002,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2476 112),Z6733,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3503,(R (R Z7178 u74 74) u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3783,(R (R Z7320 u83 83) u85 85),(R Z269 u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5264,(R Z7752 u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2083,(R Z6252 u89 89),Z2083,Z2083⟩,⟨Z2958,Z6859,Z2958,Z2958⟩⟩,⟨⟨(R Z481 u9 9),Z4344,(R Z7420 u83 83),(R Z481 u9 9)⟩,⟨Z1486,Z5576,Z1486,Z1486⟩,⟨Z2238,(R Z6482 u85 85),Z2238,Z2238⟩,⟨Z3145,(R (R Z6972 u85 85) u98 98),Z3145,Z3145⟩⟩,⟨⟨Z694,Z4911,(R (R Z7586 u83 83) u89 89),Z694⟩,⟨(R u96 Z1651 96),Z5751,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2351 48),(R Z6612 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,(R Z7106 u83 83),Z3335,Z3335⟩⟩,⟨⟨(R u82 Z1027 82),Z5106,(R Z7665 u85 85),(R u82 Z1027 82)⟩,⟨Z1932,(R Z6058 u89 89),Z1932,Z1932⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z6754 u74 74) u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3533,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z308,Z3856,(R Z7341 u85 85),Z308⟩,⟨Z1371,Z5305,(R Z7777 u118 118),Z1371⟩,⟨Z2140,(R Z6306 u89 89),Z2140,Z2140⟩,⟨(R Z2996 u114 114),Z6883,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z550,Z4592,(R Z7440 u89 89),Z550⟩,⟨(R u32 Z1533 32),Z5623,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),(R (R Z6513 u89 89) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3184,(R Z6994 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z746,Z4984,(R Z7604 u83 83),Z746⟩,⟨(R u50 Z1728 50),Z5816,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2390 112),(R Z6676 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,(R Z7127 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1105,Z5140,(R (R Z7688 u89 89) u98 98),Z1105⟩,⟨Z1978,Z6098,Z1978,Z1978⟩,⟨(R u50 Z2745 50),Z6777,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3616,(R (R Z7234 u74 74) u85 85),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3699,(R (R Z7256 u74 74) u98 98),Z141⟩,⟨(R (R Z1195 u83 83) u85 85),Z5184,(R Z7715 u89 89),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2020,(R Z6174 u74 74),Z2020,Z2020⟩,⟨Z2817,(R (R Z6818 u85 85) u89 89),Z2817,Z2817⟩⟩,⟨⟨Z375,Z3878,Z7367,Z375⟩,⟨(R u32 Z1419 32),Z5474,Z7817,(R u32 Z1419 32)⟩,⟨Z2191,(R Z6422 u83 83),Z2191,Z2191⟩,⟨(R Z3049 u115 115),(R (R Z6912 u74 74) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z617 u74 74),Z4757,Z7473,(R Z617 u74 74)⟩,⟨(R u32 Z1579 32),Z5696,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,(R (R Z6550 u98 98) u118 118),Z2313,Z2313⟩,⟨Z3256,(R Z7029 u118 118),Z3256,Z3256⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5054,(R Z7631 u83 83),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1833,(R Z5934 u118 118),Z1833,Z1833⟩,⟨(R u112 Z2437 112),Z6716,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3447,(R Z7164 u118 118),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z187,Z3741,(R Z7289 u74 74),Z187⟩,⟨(R u96 Z1235 96),Z5242,(R Z7738 u98 98),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2866 u52 52),(R Z6839 u98 98),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u65 Z450 65),Z4104,Z7393,(R u65 Z450 65)⟩,⟨(R u96 Z1458 96),Z5528,Z7852,(R u96 Z1458 96)⟩,⟨Z2224,(R (R Z6456 u85 85) u98 98),Z2224,Z2224⟩,⟨Z3105,(R Z6936 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z657,Z4848,(R (R (R Z7573 u83 83) u85 85) u118 118),Z657⟩,⟨(R u32 Z1629 32),Z5728,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2338,(R Z6568 u98 98),Z2338,Z2338⟩,⟨Z3319,Z7067,Z3319,Z3319⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5071,(R (R Z7650 u85 85) u98 98),(R (R Z957 u3 3) u17 17)⟩,⟨Z1900,Z6026,Z1900,Z1900⟩,⟨(R u112 Z2480 112),(R Z6738 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,(R Z7186 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z287,Z3823,(R Z7324 u83 83),Z287⟩,⟨Z1313,Z5272,(R (R Z7761 u98 98) u118 118),Z1313⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6264,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2962,(R Z6864 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z518,Z4400,(R (R Z7424 u85 85) u98 98),Z518⟩,⟨(R (R Z1513 u85 85) u89 89),Z5585,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2242,(R Z6492 u85 85),Z2242,Z2242⟩,⟨Z3155,(R Z6980 u85 85),Z3155,Z3155⟩⟩,⟨⟨Z706,Z4916,(R (R Z7590 u83 83) u98 98),Z706⟩,⟨(R u96 Z1655 96),Z5794,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2362 48),(R Z6633 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3351,(R Z7111 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u116 (R u82 Z1031 82) 116),Z5117,(R Z7671 u85 85),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z1942,Z6066,Z1942,Z1942⟩,⟨(R u116 Z2672 116),(R Z6760 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3557,(R (R Z7220 u74 74) u83 83),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3860,(R (R Z7348 u89 89) u118 118),(R (R Z321 u3 3) u5 5)⟩,⟨Z1375,Z5353,(R Z7787 u118 118),Z1375⟩,⟨Z2146,Z6316,Z2146,Z2146⟩,⟨Z3005,Z6893,Z3005,Z3005⟩⟩,⟨⟨(R Z562 u67 67),Z4620,(R Z7445 u98 98),(R Z562 u67 67)⟩,⟨(R u96 Z1547 96),Z5658,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),(R Z6521 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3208 u118 118),(R Z6999 u98 98),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z761,Z5001,(R Z7609 u83 83),Z761⟩,⟨(R u50 Z1732 50),Z5837,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u48 Z2405 48),(R Z6683 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3412,(R (R Z7132 u98 98) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5144,(R (R Z7693 u89 89) u98 98),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1990,(R Z6104 u74 74),Z1990,Z1990⟩,⟨Z2749,(R Z6782 u89 89),Z2749,Z2749⟩,⟨Z3620,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35896 ok35896)
