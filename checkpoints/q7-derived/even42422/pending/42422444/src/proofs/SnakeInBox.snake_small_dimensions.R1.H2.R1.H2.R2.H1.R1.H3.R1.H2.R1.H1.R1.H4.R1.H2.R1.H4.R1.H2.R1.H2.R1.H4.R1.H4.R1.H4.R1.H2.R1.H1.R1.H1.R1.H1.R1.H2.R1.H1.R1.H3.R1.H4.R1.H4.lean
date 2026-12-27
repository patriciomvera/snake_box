import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s20671 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 7379517370382741323804) (lf 548875) (lf 548875)) (node (lf 1450157) (lf 107762945015876) (lf 1450157) (lf 1450157)) (node (lf 14564368581) (lf 882795691616272420) (lf 14564368581) (lf 14564368581)) (lf 3457325)) (node (node (lf 918828891648401540) (lf 7600959370658021179432) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416524441) (lf 1125974681821446152) (lf 12416524441) (lf 12416524441)) (lf 14832738461) (lf 3211625)) (node (node (lf 100615985504407) (lf 9372026969911710318676) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450145) (lf 675618016410648590) (lf 1450145) (lf 1450145)) (lf 17114456239) (lf 837755297094647836)) (node (node (lf 52231030431771) (lf 88520752545812) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027432139) (lf 7919419412) (lf 14027432139) (lf 14027432139)) (lf 3187075) (lf 8043618164838932889616))) (node (node (node (lf 1122313) (lf 8855419025868775440412) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 137449758998632) (lf 7583703085) (lf 7583703085)) (node (lf 8120901705) (lf 107759119400998) (lf 8120901705) (lf 8120901705)) (lf 3522881)) (node (node (lf 96216999387271) (lf 8855337970971087274030) (lf 96216999387271) (lf 96216999387271)) (node (lf 8389107771) (lf 675616912469835788) (lf 8389107771) (lf 8389107771)) (lf 14967038111) (lf 3408249)) (node (node (lf 84628054252200188107194376) (lf 725164211529007112) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 116561924391109) (lf 1125977980355788814) (lf 116561924391109) (lf 116561924391109)) (lf 66528440148023) (lf 981871586225709086)) (node (node (lf 270353) (lf 88520752676886) (lf 270353) (lf 270353)) (node (lf 100948774286038799349235726) (lf 738672806958759958) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3178761) (lf 8043483061248158040088))) (node (node (node (lf 92919001391241) (lf 9150404802561591132190) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825639461) (lf 639585921796259848) (lf 3825639461) (lf 3825639461)) (node (lf 67626206978075) (lf 111057654333510) (lf 67626206978075) (lf 67626206978075)) (lf 3293515)) (node (node (lf 82209907429036952849072140) (lf 9150548930943806783542) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341791) (lf 738667312621846540) (lf 4228341791) (lf 4228341791)) (lf 1777873) (lf 3506557)) (node (node (lf 50031738740763) (lf 725164211797442572) (lf 50031738740763) (lf 50031738740763)) (node (lf 99135754527527676485877828) (lf 882787994900283412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 69827243630683) (lf 963883575726948419)) (node (node (lf 30239724216359) (lf 141297579507738) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965261) (lf 1125982378402955286) (lf 7583965261) (lf 7583965261)) (lf 3178773) (lf 9371765728147973521432))) (node (node (node (lf 42334217674763) (lf 9298140884738121613342) (lf 42334217674763) (lf 42334217674763)) (node (lf 104465954168982) (lf 7231862342004387381256) (lf 104465954168982) (lf 104465954168982)) (lf 6241869901) (lf 3359067)) (node (node (lf 46732801155093) (lf 9371927876426256826426) (lf 46732801155093) (lf 46732801155093)) (node (lf 499769) (lf 909804098462236684) (lf 499769) (lf 499769)) (lf 16174915757) (lf 963849490866397200)) (node (node (lf 51129237069837) (lf 1157509776159227918) (lf 51129237069837) (lf 51129237069837)) (node (lf 58829174300683) (lf 909817289648668692) (lf 58829174300683) (lf 58829174300683)) (lf 2072827) (lf 6346391609265000529936)) (node (node (lf 96768365985928) (lf 107762944606246) (lf 96768365985928) (lf 96768365985928)) (node (lf 14430150803) (lf 882790196339834906) (lf 14430150803) (lf 14430150803)) (lf 3391773) (lf 7895918118056491204636)))) (node (node (node (node (lf 1204359) (lf 7379535384781250838556) (lf 1204359) (lf 1204359)) (node (lf 12684992653) (lf 111061479538758) (lf 12684992653) (lf 12684992653)) (node (lf 65426780905495) (lf 9224254832549881741348) (lf 65426780905495) (lf 65426780905495)) (lf 3195187)) (node (node (lf 17043571204107) (lf 8855364989270316662824) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094124059) (lf 639588115450806284) (lf 4094124059) (lf 4094124059)) (lf 6376087583) (lf 3375473)) (node (node (lf 118209782161559) (lf 9372081016405773746266) (lf 118209782161559) (lf 118209782161559)) (node (lf 565315) (lf 693632412638461966) (lf 565315) (lf 565315)) (lf 13577380161131920359472) (lf 954848888547205148)) (node (node (lf 87421577519247) (lf 10804838420) (lf 87421577519247) (lf 87421577519247)) (node (lf 14832738507) (lf 1126010965704917012) (lf 14832738507) (lf 14832738507)) (lf 3252619) (lf 8043681215233716191248))) (node (node (node (lf 40134926082057) (lf 9372026939125384740892) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 141304022384758) (lf 11879702701) (lf 11879702701)) (node (lf 14564384981) (lf 6979895334) (lf 14564384981) (lf 14564384981)) (lf 3293509)) (node (node (lf 113811198828687) (lf 8043618184630142189620) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 675616916899020812) (lf 4094009373) (lf 4094009373)) (lf 778329) (lf 3539321)) (node (node (lf 972865490711134344) (lf 882794046778015752) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 47834058006599) (lf 882783600209592334) (lf 47834058006599) (lf 47834058006599)) (lf 2039929) (lf 819750794189783086)) (node (node (lf 1319057) (lf 909815645481811990) (lf 1319057) (lf 1319057)) (node (lf 114912858300559) (lf 9224110709665224228886) (lf 114912858300559) (lf 114912858300559)) (lf 3178765) (lf 6862900447727854010392))) (node (node (node (lf 7379382255801213173892) (lf 8043618172535514284062) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12685058213) (lf 74771488473096) (lf 12685058213) (lf 12685058213)) (node (lf 14832853195) (lf 137447141605446) (lf 14832853195) (lf 14832853195)) (lf 3457357)) (node (node (lf 114908697059469) (lf 9372062982216054931510) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819325111) (lf 909804095509151756) (lf 12819325111) (lf 12819325111)) (lf 1712289) (lf 3473791)) (node (node (lf 10404369013426501148682) (lf 882794047046451212) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 118761216090308) (lf 82471291109396) (lf 118761216090308) (lf 118761216090308)) (lf 13946297033705294348346) (lf 1117009263874179139)) (node (node (lf 161631833538599) (lf 84670314455066) (lf 161631833538599) (lf 161631833538599)) (node (lf 7583965201) (lf 7453223280784909303834) (lf 7583965201) (lf 7583965201)) (lf 3211543) (lf 7822320290746845429784))) (node (node (node (lf 42334217805837) (lf 8855220874082240544808) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639543) (lf 74771488620552) (lf 8120639543) (lf 8120639543)) (lf 8389369941) (lf 3440993)) (node (node (lf 1243039680132513813) (lf 8855365006862502707272) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564861) (lf 675618010907705358) (lf 1564861) (lf 1564861)) (lf 16107798700) (lf 756688304778575896)) (node (node (lf 85837127663781805736280076) (lf 882794047180668942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233316286277107722) (lf 4697931796) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 14093889002893308837950) (lf 7526983229984559317008)) (node (node (lf 12550791341) (lf 141300800765990) (lf 12550791341) (lf 12550791341)) (node (lf 14363033746) (lf 84670314758170) (lf 14363033746) (lf 14363033746)) (lf 3408159) (lf 9297870667660967264284)))) (node (node (node (node (lf 13221568645) (lf 8855274910680699322396) (lf 13221568645) (lf 13221568645)) (node (lf 11879702671) (lf 17247830086) (lf 11879702671) (lf 11879702671)) (node (lf 122060287959190) (lf 1125990074983956516) (lf 122060287959190) (lf 122060287959190)) (lf 3326259)) (node (node (lf 43433863553039) (lf 9298239969427482083368) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845873339) (lf 639588119879991308) (lf 16845873339) (lf 16845873339)) (lf 6375989279) (lf 3482023)) (node (node (lf 7896026205551489900690) (lf 88519813898248) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 46734412161093) (lf 7231862345302922264590) (lf 46734412161093) (lf 46734412161093)) (lf 16980582581) (lf 1116978477548462108)) (node (node (lf 8191075032088930599054) (lf 111061479538708) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14832738501) (lf 6051225692985136201750) (lf 14832738501) (lf 14832738501)) (lf 3318163) (lf 9371873810140984098832))) (node (node (node (lf 92918464454791) (lf 7527046288075924013086) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653521) (lf 7453115184498247565320) (lf 11879653521) (lf 11879653521)) (node (lf 14564368585) (lf 1126010965704917030) (lf 14564368585) (lf 14564368585)) (lf 3260743)) (node (node (lf 927837191354318991) (lf 9150485880549023481910) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107373) (lf 693631313126834188) (lf 12685107373) (lf 12685107373)) (lf 1827033) (lf 3277179)) (node (node (lf 1269787) (lf 141296371826696) (lf 1269787) (lf 1269787)) (node (lf 1468220762355195970) (lf 1125977980356050958) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 140754200232120) (lf 1144009971319988270)) (node (node (lf 160532187643941) (lf 141297311465494) (lf 160532187643941) (lf 160532187643941)) (node (lf 13893197967) (lf 1125982378402299926) (lf 13893197967) (lf 13893197967)) (lf 3326221) (lf 6715371531134182948888))) (node (node (node (lf 1006739467) (lf 9371783745845017919518) (lf 1006739467) (lf 1006739467)) (node (lf 3691307031) (lf 1125974681820758024) (lf 3691307031) (lf 3691307031)) (node (lf 14967070923) (lf 1126010965705277514) (lf 14967070923) (lf 14967070923)) (lf 3408207)) (node (node (lf 7674638256168252850316) (lf 8043699252721969889338) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292335) (lf 7453367388276404027404) (lf 12819292335) (lf 12819292335)) (lf 66528037642281) (lf 711647910458277904)) (node (node (lf 981871590655615122) (lf 88520082128908) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 118761216090248) (lf 882790193923571732) (lf 118761216090248) (lf 118761216090248)) (lf 139654890217658) (lf 7895891089861657165840)) (node (node (lf 57727112241189) (lf 1125988427864424474) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448465) (lf 882790193923670042) (lf 14027448465) (lf 14027448465)) (lf 3408153) (lf 6346391615862070296604))) (node (node (node (lf 9887797121271134789642) (lf 7896026211044618059816) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8120639529) (lf 882780298453483528) (lf 8120639529) (lf 8120639529)) (lf 8389369885) (lf 3539297)) (node (node (lf 47832447000599) (lf 9372026963314640552008) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105535) (lf 909805195020632078) (lf 2105535) (lf 2105535)) (lf 1974479) (lf 837753098071392280)) (node (node (lf 990879889489084556) (lf 909815644944941070) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13826097355) (lf 137447141064724) (lf 13826097355) (lf 13826097355)) (lf 1056893) (lf 7379481334988652527632)) (node (node (lf 1523886) (lf 137449758998566) (lf 1523886) (lf 1523886)) (node (lf 1531274456747122756) (lf 1125984577426096154) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 3309861) (lf 6862963500321660567580)))) (node (node (node (node (lf 882795696314450053) (lf 8043681221830785957916) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1433743) (lf 141300801011786) (lf 1433743) (lf 1433743)) (node (lf 8120901719) (lf 1125990074984235044) (lf 8120901719) (lf 8120901719)) (lf 3408193)) (node (node (lf 43433863667727) (lf 8043708252224643252268) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126004373065261210) (lf 76970511728652) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 17114587355) (lf 3252619)) (node (node (lf 1253401) (lf 725156514947497992) (lf 1253401) (lf 1253401)) (node (lf 1459212463857246274) (lf 78070023503886) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 16913465524) (lf 837756396606275614)) (node (node (lf 1318945) (lf 725164212468531222) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 693636812966674454) (lf 1695823) (lf 1695823)) (lf 3449251) (lf 6862891440528599253016))) (node (node (node (lf 84122371432581) (lf 7379508364282998194206) (lf 84122371432581) (lf 84122371432581)) (node (lf 20535754804) (lf 7231763262812585050120) (lf 20535754804) (lf 20535754804)) (node (lf 16711884953) (lf 107759119417412) (lf 16711884953) (lf 16711884953)) (lf 3424585)) (node (node (lf 44531361898509) (lf 9150512902146787754038) (lf 44531361898509) (lf 44531361898509)) (node (lf 12684992669) (lf 7231862344203410636812) (lf 12684992669) (lf 12684992669)) (lf 1810649) (lf 3391869)) (node (node (lf 50029725442059) (lf 725157614727577612) (lf 50029725442059) (lf 50029725442059)) (node (lf 57729259987013) (lf 1125977980356329486) (lf 57729259987013) (lf 57729259987013)) (lf 69827377979451) (lf 927851479636181059)) (node (node (lf 98967590600869) (lf 141297579245594) (lf 98967590600869) (lf 98967590600869)) (node (lf 5436465229) (lf 909809595080851478) (lf 5436465229) (lf 5436465229)) (lf 3440913) (lf 7379508360984463310872))) (node (node (node (lf 5033287691) (lf 8043708244528061857822) (lf 5033287691) (lf 5033287691)) (node (lf 65424633159703) (lf 693629111956094984) (lf 65424633159703) (lf 65424633159703)) (lf 14698504347) (lf 3424597)) (node (node (lf 1237139) (lf 8043735281518988918842) (lf 1237139) (lf 1237139)) (node (lf 17114325167) (lf 76972793839628) (lf 17114325167) (lf 17114325167)) (lf 1621361843598065704) (lf 900799095143686160)) (node (node (lf 15944730714125) (lf 88520215658510) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829174317131) (lf 84670314397716) (lf 58829174317131) (lf 58829174317131)) (lf 1711438235534573660) (lf 6862891436130552741904)) (node (node (lf 97318121808009) (lf 90170758578212) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174948553) (lf 84670314496026) (lf 16174948553) (lf 16174948553)) (lf 3244315) (lf 7379409283991684235292))) (node (node (node (lf 112711552835717) (lf 7379535391378320605224) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622839) (lf 74774710108168) (lf 16711622839) (lf 16711622839)) (lf 14832853149) (lf 3260771)) (node (node (lf 1252047979033116695) (lf 9371927887421373104206) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 2105533) (lf 675618011981463566) (lf 2105533) (lf 2105533)) (lf 16174932143) (lf 981868287690825752)) (node (node (lf 1302559) (lf 88520216461326) (lf 1302559) (lf 1302559)) (node (lf 42336231399437) (lf 107760058925076) (lf 42336231399437) (lf 42336231399437)) (lf 2105597) (lf 7896026197850478526480)) (node (node (lf 1351112876580175884) (lf 107760797139012) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1777877) (lf 909817289648685092) (lf 1777877) (lf 1777877)) (lf 3260711) (lf 8043564128240474112028))))) (node (node (node (node (node (lf 17314627594) (lf 7527091322972686172188) (lf 17314627594) (lf 17314627594)) (node (lf 12684992677) (lf 141300398473284) (lf 12684992677) (lf 12684992677)) (node (lf 14832804037) (lf 7453367401470543560740) (lf 14832804037) (lf 14832804037)) (lf 3506477)) (node (node (lf 918828892453732493) (lf 7822320299542938452008) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622825) (lf 1125974681821560840) (lf 16711622825) (lf 16711622825)) (lf 16980353181) (lf 3309929)) (node (node (lf 118208171548823) (lf 9372026971011221946454) (lf 118208171548823) (lf 118208171548823)) (node (lf 2105521) (lf 6051225688587089690638) (lf 2105521) (lf 2105521)) (lf 139654084542638) (lf 900805692213452828)) (node (node (lf 86440483642843358226989070) (lf 88521021014036) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 121509793849541) (lf 137447141326868) (lf 121509793849541) (lf 121509793849541)) (lf 3195139) (lf 7600959357463881646096))) (node (node (node (lf 22541666230281) (lf 9150566931048665137180) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 137447611514984) (lf 3288670225) (lf 3288670225)) (node (lf 5973286937) (lf 107760058925094) (lf 5973286937) (lf 5973286937)) (lf 3547567)) (node (node (lf 113809185431687) (lf 9150485876150976970798) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094074925) (lf 7231799293808627335180) (lf 4094074925) (lf 4094074925)) (lf 14966972575) (lf 3424633)) (node (node (lf 101715094462601) (lf 1157509775756574728) (lf 101715094462601) (lf 101715094462601)) (node (lf 112163609419908) (lf 882783596988366862) (lf 112163609419908) (lf 112163609419908)) (lf 69826975031351) (lf 1080950779504255006)) (node (node (lf 1319071) (lf 141297310810134) (lf 1319071) (lf 1319071)) (node (lf 12322785372643846045710) (lf 7453223278585886048278) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 3211529) (lf 6198817661073102192664))) (node (node (node (lf 110511187435657) (lf 7379535385880762466334) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094074917) (lf 738665108095533064) (lf 4094074917) (lf 4094074917)) (node (lf 67626341195851) (lf 111058593857606) (lf 67626341195851) (lf 67626341195851)) (lf 3342667)) (node (node (lf 82209907429036952849072136) (lf 9371909859828724056118) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341883) (lf 9224110704167666089996) (lf 8523341883) (lf 8523341883)) (lf 2105561) (lf 3539325)) (node (node (lf 10404224882845128286218) (lf 738678858970333196) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 99135164195684672269221896) (lf 82468069883924) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 69827243630651) (lf 1080977167783411779)) (node (node (lf 1324087980348211239) (lf 909815645750247450) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436448785) (lf 738675003834531866) (lf 5436448785) (lf 5436448785)) (lf 3195157) (lf 7379535382582227583000))) (node (node (node (lf 24740957921293) (lf 9371927861033094037534) (lf 24740957921293) (lf 24740957921293)) (node (lf 12349530262) (lf 7453223270889304653832) (lf 12349530262) (lf 12349530262)) (lf 8389369947) (lf 3318163)) (node (node (lf 46732801187861) (lf 9150666026733141884986) (lf 46732801187861) (lf 46732801187861)) (node (lf 499761) (lf 9224281840953506480140) (lf 499761) (lf 499761)) (lf 16980222125) (lf 981863889644314640)) (node (node (lf 85835946946058649289785356) (lf 738678859104550926) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291233317385855918146) (lf 90166933094420) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 2072797) (lf 6715326490739862650896)) (node (node (lf 101166412497032) (lf 10805100582) (lf 101166412497032) (lf 101166412497032)) (node (lf 14698586259) (lf 882790197279359002) (lf 14698586259) (lf 14698586259)) (lf 3440925) (lf 8043492070646436053020)))) (node (node (node (node (lf 9798992004) (lf 7527109337371195686940) (lf 9798992004) (lf 9798992004)) (node (lf 1548461) (lf 111059332055110) (lf 1548461) (lf 1548461)) (node (lf 12617996333166656798742) (lf 909817289648947236) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3227955)) (node (node (lf 25839664226315) (lf 9150512894450206359592) (lf 25839664226315) (lf 25839664226315)) (node (lf 67624193450011) (lf 7231763265011608305676) (lf 67624193450011) (lf 67624193450011)) (lf 6376054863) (lf 3408241)) (node (node (lf 118208171532423) (lf 9298276037806919712880) (lf 118208171532423) (lf 118208171532423)) (node (lf 581699) (lf 693632414920163342) (lf 581699) (lf 581699)) (lf 1974481) (lf 963856087936163868)) (node (node (lf 122606218076303) (lf 17247289364) (lf 122606218076303) (lf 122606218076303)) (node (lf 13758980237) (lf 7919697940) (lf 13758980237) (lf 13758980237)) (lf 3260675) (lf 9150485859658302554128))) (node (node (node (lf 1188972293469110281) (lf 7379454321087469649950) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702697) (lf 630578717172793352) (lf 11879702697) (lf 11879702697)) (node (lf 14564384969) (lf 7919419430) (lf 14564384969) (lf 14564384969)) (lf 3342661)) (node (node (lf 783713206245908614) (lf 9372026952319524274228) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8389107757) (lf 6051225687487578062860) (lf 8389107757) (lf 8389107757)) (lf 761937) (lf 3187075)) (node (node (lf 972878685320454294) (lf 88519813414920) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12027664488512367419458) (lf 9224254820455253835790) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 13872528070710259286072) (lf 927837185984978990)) (node (node (lf 1351717) (lf 88520753217558) (lf 1351717) (lf 1351717)) (node (lf 14027448463) (lf 882787994900414486) (lf 14027448463) (lf 14027448463)) (lf 3244301) (lf 7379409281792660979736))) (node (node (node (lf 7379454317793297612932) (lf 8855274911780210950174) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103366442524836) (lf 909801896485748744) (lf 103366442524836) (lf 103366442524836)) (node (lf 16846135515) (lf 137447141720134) (lf 16846135515) (lf 16846135515)) (lf 3490125)) (node (node (lf 97316511015049) (lf 9372080996614564446262) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819325103) (lf 76972793577484) (lf 12819325103) (lf 12819325103)) (lf 9445732885817342951584) (lf 3506559)) (node (node (lf 120409073885339) (lf 1157532865769537548) (lf 120409073885339) (lf 120409073885339)) (node (lf 972891882211803272) (lf 1125982378402168852) (lf 972891882211803272) (lf 972891882211803272)) (lf 139105067032763) (lf 6641512492847125954576)) (node (node (lf 1384489) (lf 88521021767706) (lf 1384489) (lf 1384489)) (node (lf 14027448525) (lf 738675008263716890) (lf 14027448525) (lf 14027448525)) (lf 3277079) (lf 7896107267041817853976))) (node (node (node (lf 9887652997286160605194) (lf 9150368779262130241576) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3825639465) (lf 909801896485896200) (lf 3825639465) (lf 3825639465)) (lf 6241820701) (lf 3473761)) (node (node (lf 1237015) (lf 9150512912042392404040) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 78067875872782) (lf 1564857) (lf 1564857)) (lf 138554572898476) (lf 774702703288090648)) (node (node (lf 85837127663781805736230924) (lf 1157532865903755278) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291233317385788735498) (lf 111055640772628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1153061709118423230) (lf 7895918111459421437968)) (node (node (lf 12483674284) (lf 17247830054) (lf 12483674284) (lf 12483674284)) (node (lf 14631469202) (lf 909811794104107034) (lf 14631469202) (lf 14631469202)) (lf 3178789) (lf 9371657643955939688476)))) (node (node (node (node (lf 11074117765) (lf 9150422815860589019164) (lf 11074117765) (lf 11074117765)) (node (lf 1450159) (lf 10805493830) (lf 1450159) (lf 1450159)) (node (lf 1777753) (lf 909817291662245924) (lf 1777753) (lf 1777753)) (lf 3522871)) (node (node (lf 25840603750411) (lf 9372026945722454507560) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819325083) (lf 639588120819515404) (lf 12819325083) (lf 12819325083)) (lf 8523603999) (lf 3506545)) (node (node (lf 7896026202252887867526) (lf 88520082333708) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11953868503918762827842) (lf 7453223274187839537166) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 16711852213) (lf 1144000075715338268)) (node (node (lf 8191210140627843104918) (lf 17247830036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 121509793800333) (lf 693636808537489430) (lf 121509793800333) (lf 121509793800333)) (lf 3326211) (lf 9372026932528314974224))) (node (node (node (lf 110510650499207) (lf 8043555122140730982430) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686353) (lf 630578721601978376) (lf 16174686353) (lf 16174686353)) (node (lf 14564368537) (lf 137447141605414) (lf 14564368537) (lf 14564368537)) (lf 3293511)) (node (node (lf 927837191354310790) (lf 9371846809433940754486) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685107357) (lf 693631315408535564) (lf 12685107357) (lf 12685107357)) (lf 1827025) (lf 3309947)) (node (node (lf 17044376608779) (lf 88519813808136) (lf 17044376608779) (lf 17044376608779)) (node (lf 1468220762757849154) (lf 909805197034340366) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 2056315) (lf 900818886352986164)) (node (node (lf 160532187676709) (lf 1125988427595989014) (lf 160532187676709) (lf 160532187676709)) (node (lf 14966972559) (lf 882787995034877974) (lf 14966972559) (lf 14966972559)) (lf 3211535) (lf 7379454317788934766616))) (node (node (node (lf 1812045835) (lf 7600959365160463040542) (lf 1812045835) (lf 1812045835)) (node (lf 7986405415) (lf 675614715594063880) (lf 7986405415) (lf 7986405415)) (node (lf 16846151899) (lf 137447141720168) (lf 16846151899) (lf 16846151899)) (lf 3440975)) (node (node (lf 7674638256168252850312) (lf 8043708259921224646714) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292319) (lf 882782500697964556) (lf 12819292319) (lf 12819292319)) (lf 62129453998121) (lf 756683906732064784)) (node (node (lf 981886983952629915) (lf 141296640262156) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 972891882211803272) (lf 84667093172244) (lf 972891882211803272) (lf 972891882211803272)) (lf 1144052860663316666) (lf 5829873768000938803216)) (node (node (lf 57727649128487) (lf 90170758316068) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432137) (lf 84667093270554) (lf 14027432137) (lf 14027432137)) (lf 3424537) (lf 6420178592157042720796))) (node (node (node (lf 95117487743109) (lf 8855256902879259574312) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639513) (lf 882780300735184904) (lf 8120639513) (lf 8120639513)) (lf 14832853205) (lf 3162467)) (node (node (lf 47832447049751) (lf 9372062992111659581512) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548473) (lf 78072305057806) (lf 1548473) (lf 1548473)) (lf 1974447) (lf 900803493190197272)) (node (node (lf 990895282853224602) (lf 1157536164438687758) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14631403723) (lf 107756837699604) (lf 14631403723) (lf 14631403723)) (lf 1056889) (lf 7379508356586416799760)) (node (node (lf 1417261) (lf 141304022384678) (lf 1417261) (lf 1417261)) (node (lf 1531274456747122708) (lf 1125984577426210842) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 3326245) (lf 8043555121041219354652)))) (node (node (node (node (lf 9597689991) (lf 8043699236229295472668) (lf 9597689991) (lf 9597689991)) (node (lf 12819226767) (lf 111061479899210) (lf 12819226767) (lf 12819226767)) (node (lf 5973385289) (lf 1125990074984349732) (lf 5973385289) (lf 5973385289)) (lf 3440961)) (node (node (lf 9961593097067841052682) (lf 9372026947921477763116) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094124085) (lf 909804095509004300) (lf 4094124085) (lf 4094124085)) (lf 14967070879) (lf 3277175)) (node (node (lf 13745439023113) (lf 725157614459142152) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747322053) (lf 909805195020779534) (lf 117111747322053) (lf 117111747322053)) (lf 16644735156) (lf 900806791725080606)) (node (node (lf 270367) (lf 1157509776696098838) (lf 270367) (lf 270367)) (node (lf 43435743043599) (lf 693636813906198550) (lf 43435743043599) (lf 43435743043599)) (lf 3482023) (lf 7379400274593406222360))) (node (node (node (lf 110510650499205) (lf 7600878300367170224158) (lf 110510650499205) (lf 110510650499205)) (node (lf 20535787572) (lf 639585918575034376) (lf 20535787572) (lf 20535787572)) (node (lf 9150562459341049888920) (lf 107760058941508) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3539273)) (node (node (lf 44531361882121) (lf 7896161326730020814902) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091037) (lf 738667309400621068) (lf 16980091037) (lf 16980091037)) (lf 1810641) (lf 3416479)) (node (node (lf 50031738724379) (lf 88520081440780) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 1125977980356444174) (lf 40136939708425) (lf 40136939708425)) (lf 68727732002907) (lf 954873077803057219)) (node (node (lf 94569275629700) (lf 882794047985975322) (lf 94569275629700) (lf 94569275629700)) (node (lf 5436465225) (lf 909809596020375574) (lf 5436465225) (lf 5436465225)) (lf 3457297) (lf 7379517368183718068248))) (node (node (node (lf 5033385995) (lf 8043735266125826129950) (lf 5033385995) (lf 5033385995)) (node (lf 93696104730989123407757334) (lf 7453178234893030866952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16846119067) (lf 3539285)) (node (node (lf 1269907) (lf 8855419042361449857082) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 76973733363724) (lf 17114325151) (lf 17114325151)) (lf 8255266891) (lf 918813493921603600)) (node (node (lf 33537051025429) (lf 725162012908371982) (lf 33537051025429) (lf 33537051025429)) (node (lf 43435877294091) (lf 1125984577425457172) (lf 43435877294091) (lf 43435877294091)) (lf 1711438235534573628) (lf 7379400270195359711248)) (node (node (lf 101716168319113) (lf 909817295487451172) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399313) (lf 1125984577425555482) (lf 14027399313) (lf 14027399313)) (lf 3277083) (lf 7526983236581629083676))) (node (node (node (lf 112711552966797) (lf 8043618178033072422952) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622761) (lf 909801898499457032) (lf 12416622761) (lf 12416622761)) (lf 14832804045) (lf 3309923)) (node (node (lf 87421443301523) (lf 9150666037728258162766) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515697) (lf 7231799294908138962958) (lf 1515697) (lf 1515697)) (lf 2089167) (lf 1080947480969371672)) (node (node (lf 17044242358287) (lf 141296774594574) (lf 17044242358287) (lf 17044242358287)) (node (lf 12249052440094493458500) (lf 1126007667169984532) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 2105593) (lf 9150404794865009737744)) (node (node (lf 11068316686594672459788) (lf 909834887673495620) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832804037) (lf 90166933110820) (lf 14832804037) (lf 14832804037)) (lf 3309863) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 1106053) (lf 8043600157037493141532) (lf 1106053) (lf 1106053)) (node (lf 11611185293) (lf 1126007669787672644) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 882795693897973796) (lf 1761367) (lf 1761367)) (lf 3522861)) (node (node (lf 918828892453707908) (lf 8043681228427855724584) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622809) (lf 5682236762817187397644) (lf 16711622809) (lf 16711622809)) (lf 6376087631) (lf 3342697)) (node (node (lf 100615582834823) (lf 9150666044325327929434) (lf 100615582834823) (lf 100615582834823)) (node (lf 2105505) (lf 693632410490978318) (lf 2105505) (lf 2105505)) (lf 1657395039200477232) (lf 918820090991370268)) (node (node (lf 86441664234464075638292494) (lf 90170758299668) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 13758980293) (lf 111057654333460) (lf 13758980293) (lf 13758980293)) (lf 3219847) (lf 7822320286348798918672))) (node (node (node (lf 40133852274697) (lf 9298140883638609985564) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 141304022384744) (lf 7583703081) (lf 7583703081)) (node (lf 8120901657) (lf 1126007667169984550) (lf 8120901657) (lf 8120901657)) (lf 3178821)) (node (node (lf 113811198713999) (lf 9371873826633658515502) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074909) (lf 675616914617319436) (lf 4094074909) (lf 4094074909)) (lf 17114587295) (lf 3449251)) (node (node (lf 119307280507017) (lf 738678858701897736) (lf 119307280507017) (lf 119307280507017)) (node (lf 116561655931012) (lf 7453367389375915655182) (lf 116561655931012) (lf 116561655931012)) (lf 1684415537923153974) (lf 1116979577060089886)) (node (node (lf 1319069) (lf 882794047717539862) (lf 1319069) (lf 1319069)) (node (lf 12322848423038629232654) (lf 738672809240461334) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3293449) (lf 6641539518842936737816))) (node (node (node (lf 110512261243017) (lf 7527109338470707314718) (lf 110512261243017) (lf 110512261243017)) (node (lf 3557072917) (lf 74769340989448) (lf 3557072917) (lf 3557072917)) (node (lf 67626072629275) (lf 1126010965704917062) (lf 67626072629275) (lf 67626072629275)) (lf 3375437)) (node (node (lf 82209907429036952849055752) (lf 9150666024534118629430) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309023) (lf 882782497342275596) (lf 4228309023) (lf 4228309023)) (lf 1777825) (lf 3359103)) (node (node (lf 10404368998033204142090) (lf 1157515273583230988) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 114912455598217) (lf 909809593067159572) (lf 114912455598217) (lf 114912455598217)) (lf 69827243499579) (lf 1117005965339246659)) (node (node (lf 161631296618535) (lf 88521021653018) (lf 161631296618535) (lf 161631296618535)) (node (lf 7583965257) (lf 7231862351899992031258) (lf 7583965257) (lf 7583965257)) (lf 3277077) (lf 7600896311467144855576))) (node (node (node (lf 42333143965709) (lf 9372026940224896368670) (lf 42333143965709) (lf 42333143965709)) (node (lf 104465954168982) (lf 9224110701968642834440) (lf 104465954168982) (lf 104465954168982)) (lf 6241869853) (lf 3375457)) (node (node (lf 1243039678521868309) (lf 9372026955618059157562) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 466993) (lf 76973733642252) (lf 466993) (lf 466993)) (lf 16913400012) (lf 702645109250031640)) (node (node (lf 85837127537679366701088780) (lf 88520215805966) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99739700883462732043010058) (lf 1125990074983677972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2072765) (lf 6862900443329807499280)) (node (node (lf 101166882300040) (lf 17247551526) (lf 101166882300040) (lf 101166882300040)) (node (lf 14698602643) (lf 909811792090808346) (lf 14698602643) (lf 14698602643)) (lf 3473693) (lf 8855148809891132719132)))) (node (node (node (node (lf 9463472261) (lf 7822257242551085383708) (lf 9463472261) (lf 9463472261)) (node (lf 1417357) (lf 141300800766022) (lf 1417357) (lf 1417357)) (node (lf 14564384919) (lf 90166933372964) (lf 14564384919) (lf 14564384919)) (lf 3277107)) (node (node (lf 25840603766799) (lf 8855419032465845207080) (lf 25840603766799) (lf 25840603766799)) (node (lf 8254873627) (lf 639588117598289932) (lf 8254873627) (lf 8254873627)) (lf 6376054815) (lf 3441009)) (node (node (lf 6715326495144419672198) (lf 9372063014101892137072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 614467) (lf 693632415859687438) (lf 614467) (lf 614467)) (lf 1974449) (lf 981870486714081308)) (node (node (lf 105014031999119) (lf 107762944606228) (lf 105014031999119) (lf 105014031999119)) (node (lf 14027432133) (lf 137447141605396) (lf 14027432133) (lf 14027432133)) (lf 3285391) (lf 9298059812248247402512))) (node (node (node (lf 1188989886728896521) (lf 8043537107742221467678) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702673) (lf 7231754255613330292744) (lf 11879702673) (lf 11879702673)) (node (lf 16711885015) (lf 137447141326886) (lf 16711885015) (lf 16711885015)) (lf 3162439)) (node (node (lf 927828394321764486) (lf 7600959378354602573878) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8389107741) (lf 693631310979350540) (lf 8389107741) (lf 8389107741)) (lf 729169) (lf 3195259)) (node (node (lf 7969822190145161576584) (lf 909815644542287880) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12027664488512367419458) (lf 909805195021041678) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 113643749955258445145505848) (lf 963865983540813870)) (node (node (lf 1315079681447624741) (lf 141297311350806) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14966972619) (lf 82468070014998) (lf 14966972619) (lf 14966972619)) (lf 3260685) (lf 7895918115857467949080))) (node (node (node (lf 7379454317793767399558) (lf 9150422816960100646942) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1499191) (lf 74773770174472) (lf 1499191) (lf 1499191)) (node (lf 14832853147) (lf 111058594103370) (lf 14832853147) (lf 14832853147)) (lf 3539277)) (node (node (lf 114908697059465) (lf 8855337977568157040698) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819325087) (lf 1125976880844161036) (lf 12819325087) (lf 12819325087)) (lf 23757406274) (lf 684626312694005776)) (node (node (lf 120409073901723) (lf 88520081850380) (lf 120409073901723) (lf 120409073901723)) (node (lf 114362699776136) (lf 738675003700232212) (lf 114362699776136) (lf 114362699776136)) (lf 140204578660539) (lf 7379382255796850196496)) (node (node (lf 26940786663461) (lf 84671053348890) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448521) (lf 738675009203240986) (lf 14027448521) (lf 14027448521)) (lf 3293463) (lf 9371873814539030609944))) (node (node (node (lf 9887797112474236461066) (lf 7379508369780556333096) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3825639449) (lf 74773770321928) (lf 3825639449) (lf 3825639449)) (lf 8389369933) (lf 3490145)) (node (node (lf 30238650343447) (lf 8855419050058031251528) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564849) (lf 882783596853755918) (lf 1564849) (lf 1564849)) (lf 16913105068) (lf 783709902542848024)) (node (node (lf 121506572230797) (lf 88520216068110) (lf 121506572230797) (lf 121506572230797)) (node (lf 120410416455883) (lf 6979633172) (lf 120410416455883) (lf 120410416455883)) (lf 2105473) (lf 8043492064049366286352)) (node (node (lf 1425580) (lf 10805493798) (lf 1425580) (lf 1425580)) (node (lf 14631485586) (lf 909811795043631130) (lf 14631485586) (lf 14631485586)) (lf 3195173) (lf 7379454319987958022172)))) (node (node (node (node (lf 13221601413) (lf 9297996768450533867548) (lf 13221601413) (lf 13221601413)) (node (lf 12819226767) (lf 17247944774) (lf 12819226767) (lf 12819226767)) (node (lf 5973401685) (lf 909817292601770020) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 43432789794827) (lf 9372062974519473537064) (lf 43432789794827) (lf 43432789794827)) (node (lf 16845889723) (lf 76968364245004) (lf 16845889723) (lf 16845889723)) (lf 14967070935) (lf 3539313)) (node (node (lf 7896026205551489900678) (lf 88521021857818) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1459208065542299714) (lf 738668412133474318) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 16980287669) (lf 783713201077731358)) (node (node (lf 8191210140627843104910) (lf 10805493780) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13758931085) (lf 693636810684973078) (lf 13758931085) (lf 13758931085)) (lf 3350935) (lf 5829873772398985314328))) (node (node (node (lf 92919001325703) (lf 7379481342685233922078) (lf 92919001325703) (lf 92919001325703)) (node (lf 3959873589) (lf 9224002615577585745928) (lf 3959873589) (lf 3959873589)) (node (lf 16711885001) (lf 137447141720102) (lf 16711885001) (lf 16711885001)) (lf 3342663)) (node (node (lf 1187857) (lf 7896134305132256542774) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 693631316348059660) (lf 16980091067) (lf 16980091067)) (lf 2105567) (lf 3342715)) (node (node (lf 32437673631771) (lf 141296371941384) (lf 32437673631771) (lf 32437673631771)) (node (lf 1646665) (lf 909805197973864462) (lf 1646665) (lf 1646665)) (lf 69827377979499) (lf 1144014369366499382)) (node (node (lf 99517413531813) (lf 738678859909857306) (lf 99517413531813) (lf 99517413531813)) (node (lf 999913480378728590) (lf 909809593067552790) (lf 999913480378728590) (lf 999913480378728590)) (lf 3244303) (lf 7895963151853741735960))) (node (node (node (lf 5033271307) (lf 8043681222930297585694) (lf 5033271307) (lf 5033271307)) (node (lf 7986405399) (lf 9224047651573859532808) (lf 7986405399) (lf 7986405399)) (lf 14967070875) (lf 3539279)) (node (node (lf 7674638256168252833928) (lf 8855364999165921312826) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325175) (lf 9224254819355742208012) (lf 17114325175) (lf 17114325175)) (lf 66527500509225) (lf 783705504496336912)) (node (node (lf 981886983818403986) (lf 88520082243596) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1663051) (lf 909811792090447892) (lf 1663051) (lf 1663051)) (lf 138555311210682) (lf 6641530507245635469328)) (node (node (lf 57727112241161) (lf 882795691481792545) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948557) (lf 909811792090546202) (lf 16174948557) (lf 16174948557)) (lf 3490073) (lf 6641539521041959993372))) (node (node (node (lf 112711552868493) (lf 9150404808059149271080) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 909801896486158344) (lf 12416639145) (lf 12416639145)) (lf 14832853197) (lf 3195235)) (node (node (lf 1252030385236410391) (lf 8043708269816829296716) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1548465) (lf 78073244581902) (lf 1548465) (lf 1548465)) (lf 17114734799) (lf 918817891968114712)) (node (node (lf 8117414157133615939724) (lf 88520216346638) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14631420107) (lf 909834881834975252) (lf 14631420107) (lf 14631420107)) (lf 1056881) (lf 7822230214356251344912)) (node (node (lf 11068316686594672459788) (lf 107756837699617) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12544200349672429617172) (lf 882795691481808932) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3162407) (lf 9297933718055750565916)))) (node (node (node (node (lf 10134560903) (lf 8043708243428550230044) (lf 10134560903) (lf 10134560903)) (node (lf 3288719377) (lf 141300801126474) (lf 3288719377) (lf 3288719377)) (node (lf 8120901717) (lf 107756837699622) (lf 8120901717) (lf 8120901717)) (lf 3473729)) (node (node (lf 9961593105863934074890) (lf 7600896323561772761134) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094124077) (lf 76972793430028) (lf 4094124077) (lf 4094124077)) (lf 14967038159) (lf 3309943)) (node (node (lf 84628054252200188107210772) (lf 88519813005320) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 112713432342661) (lf 78072305205262) (lf 112713432342661) (lf 112713432342661)) (lf 16913170612) (lf 927828389891956766)) (node (node (lf 270365) (lf 738678859641421846) (lf 270365) (lf 270365)) (node (lf 52232104534031) (lf 738672804811276310) (lf 52232104534031) (lf 52232104534031)) (lf 3514795) (lf 7526974227183351070744))) (node (node (node (lf 92919001325701) (lf 7896026205547059920926) (lf 92919001325701) (lf 92919001325701)) (node (lf 20535787574) (lf 7453124191697502322696) (lf 20535787574) (lf 20535787574)) (node (lf 1794139) (lf 1126007667170000964) (lf 1794139) (lf 1794139)) (lf 3195211)) (node (node (lf 44533509398537) (lf 9371900852629469298742) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228341815) (lf 7453223273088327909388) (lf 4228341815) (lf 4228341815)) (lf 2105565) (lf 3441021)) (node (node (lf 32437673615371) (lf 141296639574028) (lf 32437673615371) (lf 32437673615371)) (node (lf 57729259986953) (lf 693636807732150292) (lf 57729259986953) (lf 57729259986953)) (lf 68727732002875) (lf 963880277192015939)) (node (node (lf 98967322140804) (lf 1157532866709061658) (lf 98967322140804) (lf 98967322140804)) (node (lf 5436465169) (lf 9224281846451064619030) (lf 5436465169) (lf 5436465169)) (lf 3490065) (lf 7600878297068635340824))) (node (node (node (lf 1155085) (lf 8855419026968287068190) (lf 1155085) (lf 1155085)) (node (lf 104465954168982) (lf 693629117324804104) (lf 104465954168982) (lf 104465954168982)) (lf 9224371956933029609626) (lf 3359063)) (node (node (lf 29139004497941) (lf 9150566947541339553850) (lf 29139004497941) (lf 29139004497941)) (node (lf 516153) (lf 1125976880844423180) (lf 516153) (lf 516153)) (lf 16980517069) (lf 927820693310562320)) (node (node (lf 51129237069845) (lf 1157507577135939598) (lf 51129237069845) (lf 51129237069845)) (node (lf 58829979623499) (lf 90162503909396) (lf 58829979623499) (lf 58829979623499)) (lf 14020102025499227422780) (lf 7822122127965194256400)) (node (node (lf 828759099802157192) (lf 141298250874916) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16174948497) (lf 882790194058133530) (lf 16174948497) (lf 16174948497)) (lf 3293467) (lf 7600770212876601507868))) (node (node (node (lf 774704907479523460) (lf 8855274917277769089064) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622745) (lf 909801899438981128) (lf 12416622745) (lf 12416622745)) (lf 14832803997) (lf 3342691)) (node (node (lf 100615582834835) (lf 9372026966613175435342) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515681) (lf 675618014128947214) (lf 1515681) (lf 1515681)) (lf 2089135) (lf 711654507528044572)) (node (node (lf 52228882915351) (lf 1125988427059118094) (lf 52228882915351) (lf 52228882915351)) (node (lf 12249052440094493458444) (lf 111055641034772) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2105585) (lf 9371765723749927010320)) (node (node (lf 11879686309) (lf 107762944901188) (lf 11879686309) (lf 11879686309)) (node (lf 1810645) (lf 90167872634916) (lf 1810645) (lf 1810645)) (lf 3326247) (lf 7379508363183486566428))))) (node (node (node (node (node (lf 1204357) (lf 9371765730346996776988) (lf 1204357) (lf 1204357)) (node (lf 1417381) (lf 111055641034785) (lf 1417381) (lf 1417381)) (node (lf 65427317907527) (lf 882795694837497892) (lf 65427317907527) (lf 65427317907527)) (lf 3162419)) (node (node (lf 1171471) (lf 9371846801737359360040) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 6051171644292049518604) (lf 1531963) (lf 1531963)) (lf 8523604059) (lf 3285391)) (node (node (lf 118207768879239) (lf 9372026973210245202010) (lf 118207768879239) (lf 118207768879239)) (node (lf 9445588753034933305504) (lf 7231817309306648477710) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 13577380161131920359472) (lf 927827290380328988)) (node (node (lf 86441664369572614550798350) (lf 141298250317844) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 112713566560397) (lf 111058593857556) (lf 112713566560397) (lf 112713566560397)) (lf 3227907) (lf 7896107262643771342864))) (node (node (node (lf 40134926016521) (lf 9371927859933582409756) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703057) (lf 137449758998646) (lf 7583703057) (lf 7583703057)) (node (lf 103972048106303450790821912) (lf 111055641034790) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3195205)) (node (node (lf 96217938911367) (lf 9150666020136072118318) (lf 96217938911367) (lf 96217938911367)) (node (lf 8389107765) (lf 7453160222693544607756) (lf 8389107765) (lf 8389107765)) (lf 778333) (lf 3506553)) (node (node (lf 119309428007063) (lf 88519813152776) (lf 119309428007063) (lf 119309428007063)) (node (lf 116561924366468) (lf 882783599270068238) (lf 116561924366468) (lf 116561924366468)) (lf 1684412239320891446) (lf 900814488306475052)) (node (node (lf 1319065) (lf 88520752939030) (lf 1319065) (lf 1319065)) (node (lf 14027448523) (lf 738672810179985430) (lf 14027448523) (lf 14027448523)) (lf 3326217) (lf 6715326495137909162008))) (node (node (node (lf 6198790635083801870468) (lf 7822257243650597011486) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416622757) (lf 882780298318872584) (lf 12416622757) (lf 12416622757)) (node (lf 12765570287955624935450) (lf 7919697990) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3391821)) (node (node (lf 79724190736521) (lf 9372026953419035902006) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341855) (lf 76970511876108) (lf 8523341855) (lf 8523341855)) (lf 2105553) (lf 3383707)) (node (node (lf 10404369013426366930954) (lf 88520081588236) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 119310502109321) (lf 82470351585300) (lf 119310502109321) (lf 119310502109321)) (lf 67627146502203) (lf 1080980466318344259)) (node (node (lf 161631833489447) (lf 141297579786266) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436416017) (lf 738675005982015514) (lf 5436416017) (lf 5436416017)) (lf 3326229) (lf 8043618169236979400728))) (node (node (node (lf 42334217707533) (lf 7379481348182792060968) (lf 42334217707533) (lf 42334217707533)) (node (lf 12752183446) (lf 882780298319020040) (lf 12752183446) (lf 12752183446)) (lf 6241820749) (lf 3408225)) (node (node (lf 1243039680132481045) (lf 9372080998813587701818) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 96718788214909369626001440) (lf 1125976880844816396) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16913399980) (lf 711652308504789016)) (node (node (lf 85837127663781805736280084) (lf 141296773939214) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291179273090748661770) (lf 107756703236116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 14093889002893577273406) (lf 7379409277394614468624)) (node (node (lf 828759099802157192) (lf 111061479538726) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14631485652) (lf 84669375234074) (lf 14631485652) (lf 14631485652)) (lf 3359007) (lf 9150296715071022415900)))) (node (node (node (node (lf 11074084997) (lf 8043618171436002656284) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 10805379142) (lf 1433647) (lf 1433647)) (node (lf 14967038103) (lf 90167872897060) (lf 14967038103) (lf 14967038103)) (lf 3309875)) (node (node (lf 43432789811215) (lf 9150566937645734903848) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107355) (lf 7453124193896525578252) (lf 12685107355) (lf 12685107355)) (lf 8523604047) (lf 3457393)) (node (node (lf 7895918115861830975622) (lf 9372081028500401651824) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1613893) (lf 738668406764765198) (lf 1613893) (lf 1613893)) (lf 16980582613) (lf 1080949679992627228)) (node (node (lf 7010483411371519295630) (lf 10805100564) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 114912724033677) (lf 137447141720084) (lf 114912724033677) (lf 114912724033677)) (lf 3293443) (lf 8043708236831480463376))) (node (node (node (lf 1188989886728962057) (lf 6862963501421172195358) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686289) (lf 630578719320277000) (lf 11879686289) (lf 11879686289)) (node (lf 14564384921) (lf 111057654333478) (lf 14564384921) (lf 14564384921)) (lf 3211591)) (node (node (lf 927837190414786694) (lf 8855337975369133785142) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12685107381) (lf 7231817308207136849932) (lf 12685107381) (lf 12685107381)) (lf 106390194915959185433296928) (lf 3219847)) (node (node (lf 972878685320454280) (lf 88519813693448) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1468216364308684866) (lf 78072305467406) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 13872528070709319761976) (lf 981880382318731310)) (node (node (lf 160531650773029) (lf 88520753332246) (lf 160531650773029) (lf 160531650773029)) (node (lf 122609439694991) (lf 909809593067290646) (lf 122609439694991) (lf 122609439694991)) (lf 3293453) (lf 8043492068447412797464))) (node (node (node (lf 7379454317793767399556) (lf 9297996769550045495326) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4228309031) (lf 74774709698568) (lf 4228309031) (lf 4228309031)) (node (lf 121510733373595) (lf 1126010965705162826) (lf 121510733373595) (lf 121510733373595)) (lf 3359055)) (node (node (lf 6493974569610265067656) (lf 9150485882748046737466) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 17114325179) (lf 882782497476739084) (lf 17114325179) (lf 17114325179)) (lf 66528037642313) (lf 702640711203520528)) (node (node (lf 837756402579759250) (lf 909815644810723340) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 118760746287240) (lf 84664945688596) (lf 118760746287240) (lf 118760746287240)) (lf 139654890217690) (lf 7822104113566684741648)) (node (node (lf 22542605918217) (lf 141297579900954) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948559) (lf 9224110711864247484442) (lf 16174948559) (lf 16174948559)) (lf 3326231) (lf 9372026936926361485336))) (node (node (node (lf 9887797121270329483274) (lf 7379517376979811090472) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825541145) (lf 1125974681820905480) (lf 3825541145) (lf 3825541145)) (lf 6241755165) (lf 3514795)) (node (node (lf 47830836387863) (lf 9298239987019668127816) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564833) (lf 78070023356430) (lf 1564833) (lf 1564833)) (lf 2089201) (lf 819738699561877528)) (node (node (lf 846764701413228684) (lf 141296774201358) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 119860593524939) (lf 7919157268) (lf 119860593524939) (lf 119860593524939)) (lf 1056895) (lf 7379454313390888255504)) (node (node (lf 1523884) (lf 17247944742) (lf 1523884) (lf 1523884)) (node (lf 1744981) (lf 84670315036698) (lf 1744981) (lf 1744981)) (lf 3260709) (lf 8043537106642709839900)))) (node (node (node (node (lf 13221798021) (lf 9371783744745506291740) (lf 13221798021) (lf 13221798021)) (node (lf 1564847) (lf 137449758998598) (lf 1564847) (lf 1564847)) (node (lf 5973401673) (lf 90167873175588) (lf 5973401673) (lf 5973401673)) (lf 3375425)) (node (node (lf 43433863536651) (lf 8043618180232095678508) (lf 43433863536651) (lf 43433863536651)) (node (lf 16845856923) (lf 882782497342128140) (lf 16845856923) (lf 16845856923)) (lf 14967070927) (lf 3211639)) (node (node (lf 7896026205551422750854) (lf 137449759055994) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1459212463588810818) (lf 882783596853903374) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 16913465556) (lf 819741998096760862)) (node (node (lf 8191210140627843072142) (lf 137449758998548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8117504253868195217548) (lf 7453178242589612261398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3416479) (lf 6715317487938654404632))) (node (node (node (lf 110512261111943) (lf 8043564129339985739806) (lf 110512261111943) (lf 110512261111943)) (node (lf 168229171806260) (lf 639585916427550728) (lf 168229171806260) (lf 168229171806260)) (node (lf 14564270233) (lf 909834881834991684) (lf 14564270233) (lf 14564270233)) (lf 3375433)) (node (node (lf 9346855575561) (lf 8855364996966898057270) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 738667307253137420) (lf 12685058221) (lf 12685058221)) (lf 1826977) (lf 3375485)) (node (node (lf 50029859676187) (lf 1125988426656464904) (lf 50029859676187) (lf 50029859676187)) (node (lf 44535120453701) (lf 78073245270030) (lf 44535120453701) (lf 44535120453701)) (lf 69827377979483) (lf 918836583665786938)) (node (node (lf 99517145063557) (lf 88521021112346) (lf 99517145063557) (lf 99517145063557)) (node (lf 1712209) (lf 1125982378402562070) (lf 1712209) (lf 1712209)) (lf 3408145) (lf 7379481339386699038744))) (node (node (node (lf 1812062219) (lf 8043699237328807100446) (lf 1812062219) (lf 1812062219)) (node (lf 34638307581975) (lf 6051225685288554807304) (lf 34638307581975) (lf 34638307581975)) (lf 16846119115) (lf 3391829)) (node (node (lf 10403111059) (lf 9150512904345811009594) (lf 10403111059) (lf 10403111059)) (node (lf 12819226783) (lf 909804095509413900) (lf 12819226783) (lf 12819226783)) (lf 1621357445551554600) (lf 837748700024881168)) (node (node (lf 981886983952621714) (lf 1125988426924900364) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 50033081294923) (lf 84669374873620) (lf 50033081294923) (lf 50033081294923)) (lf 2072701) (lf 6715317483540607893520)) (node (node (lf 57727112224777) (lf 882795697723179044) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432081) (lf 84669374971930) (lf 14027432081) (lf 14027432081)) (lf 3522841) (lf 6862900449926877265948))) (node (node (node (lf 95118293049477) (lf 9371765736944066543656) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639129) (lf 74773770584072) (lf 12416639129) (lf 12416639129)) (lf 16980353243) (lf 3228003)) (node (node (lf 1252047979033067543) (lf 9298140911126400680014) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548449) (lf 1125977980355641358) (lf 1548449) (lf 1548449)) (lf 17114734767) (lf 927825091357073432)) (node (node (lf 990895282853224588) (lf 141296774479886) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1679437) (lf 107759119400980) (lf 1679437) (lf 1679437)) (lf 2105599) (lf 7379517363785671557136)) (node (node (lf 1351112876781576204) (lf 107762944622660) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14564368581) (lf 90164651409444) (lf 14564368581) (lf 14564368581)) (lf 3211559) (lf 7379481341585722294300)))) (node (node (node (node (lf 10134610055) (lf 8043735265026314502172) (lf 10134610055) (lf 10134610055)) (node (lf 3288702993) (lf 17247944808) (lf 3288702993) (lf 3288702993)) (node (lf 5973385241) (lf 909834881834975270) (lf 5973385241) (lf 5973385241)) (lf 3506497)) (node (node (lf 9961593105864873598986) (lf 7600959373956556062766) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094124061) (lf 1125976880844013580) (lf 4094124061) (lf 4094124061)) (lf 17114587351) (lf 3342711)) (node (node (lf 84628054252200188107210760) (lf 725162012505718792) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 117111747289221) (lf 78073244729358) (lf 117111747289221) (lf 117111747289221)) (lf 69827109511255) (lf 963857187447791646)) (node (node (lf 270361) (lf 1157515274254319638) (lf 270361) (lf 270361)) (node (lf 12322848423588720623686) (lf 7231862349700968775702) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 3547567) (lf 7895909108658213191704))) (node (node (node (lf 110511187370117) (lf 8043600158137004769310) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 639585920856735752) (lf 1482805) (lf 1482805)) (node (lf 67626206978123) (lf 909834884787814468) (lf 67626206978123) (lf 67626206978123)) (lf 3244363)) (node (node (lf 82208726765350394861289480) (lf 8855401025763917086774) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228341807) (lf 738667311682322444) (lf 4228341807) (lf 4228341807)) (lf 1810593) (lf 3473789)) (node (node (lf 50029859659787) (lf 725162012774154252) (lf 50029859659787) (lf 50029859659787)) (node (lf 57729259970569) (lf 82465922400276) (lf 57729259970569) (lf 57729259970569)) (lf 68727731871803) (lf 1080973869248479299)) (node (node (lf 98967590576260) (lf 88521021374490) (lf 98967590576260) (lf 98967590576260)) (node (lf 5436448841) (lf 82471291781142) (lf 5436448841) (lf 5436448841)) (lf 3522833) (lf 7896026202248525037592))) (node (node (node (lf 15944059559947) (lf 9150566932148176764958) (lf 15944059559947) (lf 15944059559947)) (node (lf 12752191671) (lf 738665108229881864) (lf 12752191671) (lf 12752191671)) (lf 6241869909) (lf 3211609)) (node (node (lf 46731190542357) (lf 9298140900131284402234) (lf 46731190542357) (lf 46731190542357)) (node (lf 516145) (lf 909804097522712588) (lf 516145) (lf 516145)) (lf 16980517037) (lf 954842291477438480)) (node (node (lf 33537051025421) (lf 725164211931660302) (lf 33537051025421) (lf 33537051025421)) (node (lf 58829040082955) (lf 90164651393044) (lf 58829040082955) (lf 58829040082955)) (lf 1711438235534327868) (lf 8043483056850111528976)) (node (node (lf 101166882300068) (lf 1125990077601628196) (lf 101166882300068) (lf 101166882300068)) (node (lf 14698602709) (lf 7453367395972985421850) (lf 14698602709) (lf 14698602709)) (lf 3375389) (lf 7822131141761518780444))) (node (node (node (lf 918820095555379332) (lf 9150422822457658785832) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622837) (lf 74774710386696) (lf 16711622837) (lf 16711622837)) (lf 16980353229) (lf 3178857)) (node (node (lf 118207768879251) (lf 9372062995410194464846) (lf 118207768879251) (lf 118207768879251)) (node (lf 2105529) (lf 7453160223793056235534) (lf 2105529) (lf 2105529)) (lf 1695919) (lf 783712101566103580)) (node (node (lf 52228882915343) (lf 1157562552718147598) (lf 52228882915343) (lf 52228882915343)) (node (lf 12249052440094493409292) (lf 6979895316) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 3162371) (lf 7600896307069098344464)) (node (node (lf 11879686285) (lf 141300398358596) (lf 11879686285) (lf 11879686285)) (node (lf 1745093) (lf 1125990074983694372) (lf 1745093) (lf 1745093)) (lf 3391789) (lf 8043591149838238384156))))))
set_option maxRecDepth 524288 in
private def p20671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x226c15581f883eb05cc12d40a18aee15f40b987cf03ea02842bb857b0afa243426384b5060a0c0c17f82f101a600740198031032e028c43288cb135907d62bb857d0f2614242cc803711e20f1c010830305fe077c0d585770afa05cc3e7819f00ba15e4487820511360aac10f81f5018a17fc35d85b68b33142418182ff03c914260b985991186131c28445998aee15f43c98893044605cc3e78023000a15ec4868273084a067c02e84b5060a0bfc178801b003a013c0cb8865110e03142dc85990ba6047c465c0ed04ba06b2443c5770afa131c26184b5077a332c47e83b5070e0d22309c19f024203142cfc5d30d4a16e212dc4c709860c0c17f81e506a2230a0b9cce1110e232c075857d0aee15ec486856d01f605cc07f80fd01ae21944148903035a10642908269058a273c09a88e50a56337c354825b0b3e184a465c00b09860c1417f800d025d05ce25e830505f2221c06b8172910f0c1417f84c30255175633785d4814715f42bb80a3099e221a051c57d0aee028c47845bb895e174c35286688b37166c2dd45e78d8e179a464c6090d2f1abc34b48c781aa1e4a443c4d51125028e2688886814302840518502918715f42bd8577121a1f3c44988f109aa00a449848bd992227ba314c629036116fe2cf85be86570cac459cc5f09991a2e34585fe90ef08fc28c48078c4a0c623e0c67309991df631481ae8d1f166c347468d8c721a94346473586060bfc0ef81e50d47003c633450989860d42210c0d70015107663a862c854f0a9c2af42258d761ae20d6c57d0af213942738ce90aee15ec46488c7119615b425e830505f206b443b8271044a107429786a10d46165c2cc86b90d1a142425583c90abe1df41568075100d10762bb857b1192130c18282ff083210742108425118622f445987c107c204bc670803f001516563158cad036506b62be857909ca0ddc27381f319d215dc39a857b0396145c28c83ef07fe08fc0da89dd13fe16540d646298be217ce33186288b2b17cc2ca831899d315dc2bd88c90afa231c2bc84c70986133c45984e50a2e339e18d83488baf167c2eb4ce5862a1896266862519c71aac3394ce189860c1417f812b003a04ba403c177100d337e17c82f10b120a6266ec30d00b20d9a66dc1d1112533660c4815099af131c2618015001a0d4a66ac02d19a717d42d0c6ab0b41334665181c88c7f15e42bb854f08b616222fec5fd0c7e0cc2667c2510c15333606d800a999715f42bc84e48feb332c150829d0fe9332e3f882ab102933261e98cc4998f06940b9466d895e19b41fa4cc586360d2a429c3cd092e331442984cb06da10c4193494b9292252c1834cc588e611d41934987930e26141834cc386da0ed244fc61905cd214e1e683b4906b214c048808f1069214e429808d113d32e665c82e69983167c3384cbf8b321a8a65ec6bb0bfd01ee0d2848100f605d2336c6670caf1aec32b459d8b3a19b42574cbb89620ed2325c66f0c9532e630b898b8d8e1b122e4c6af0b91251621a85308bb31a642ec4943928a250c18345699312262c183418f83460b340c7448f8ade123c2b44cb78d761782345c6bb0d1532d6102807c8cbb1b1c32e464f8d8e193a64ecca30389239e33a84cc90ff17e42e5c6870b9521f62638305060601d406848798afa15ec43f8879099e21f229ac53511c214ee29d88e68a6b150429a88de993317dc1974a0d8cc618ca501c01b0159270664585f4937b161c2ec45958b2a18aa4cdc5950bf9248e2fe83330c7f165431a45858b0a0c2c31ec62f066516ce35785b28b1315f42bc85770b12140c306c55103d2139a305cc9b039116262bc85770b12153a2fbc6330cc617ea2c4c4570b111636306858d0b17162c0014589887a0e6417882ff04be15f42bc8577098e12d42a88287076a315c2fb8a151382283402d8c8f0c16162431f8a028bef17dc4e789c704a618f4199832f08120ce419e899b137a32d449149358022002a31ecc990c5d17de21e857d0af217dc50e8a1f00b624d4197862f0b0a18f4501c36506ee139249ac33506720cf450189350022006c64e83248bef323c12986090c1616142c485f70c5e17640e38333065e101420488c5143226b402d80d9003e05240bc8116918b15f42bd84d309aa231265ac011003632ce06c800a99631a6431f4caf8632160631285810aff15fc0014cad8b2a17ca655c015070e0c9a634c05318d132962be8579194931ae0018c6b0365170635585c09953014c0ac8146994f00740054ca5840e139a651c4cd0bee1abc33a4ca184a6321e2668c870479327e00a800a993b0f8c0054c9b8bee32662c286090479325e0ac80e8992b08e43048c938b0a17dc0e34c9184a226c2647c253047919e633c84cc991b181c645c6ab0bd532262bd857905fe0be412585188b531aac2d44c878cf23216343860c8b0f1a642c34c838066034a640c52111fd31fe62d836a8c83198c3204c7d86d231ee31f858918f3161c0014c5b98b618fa63bcc5d0c7931d6355862498e70c342664c718392318663085f68b23133433d858f8b22163c0014c6f803e002a636c00318d717ac355857e98d305640384c678036002a632c33318c718bc630c5850b07160c0014c5f8cea3176357862e98b7162433b84cc98b31abc2fb4c5786160c345064c55878a141e11284d30a0d) (ReplayFast.packedGroup 6 0x147c45c458983e207e4043857d0aee131c25a82f905e2140c1cc83b51102279418588850532162406d85bd0fd516260f8862f0d5e18242c448858af215dc22b854e81f70be417883ed0fd603ea440c2f105fe097c14384c3096a337c06d87eb080a1044413886b14220c2c199862f0d5e1824647469b8d0e1a6a358c6870d6121de18284b505e2065406b819690d7094c33e46778af619da2ffc57d0af617fa30cc57d0af61862319c57b0c6621e2433c30305fe077c0f2800f194d209e26384c306920d4440bc011194d1e0e2bd87828cef19dc413886b099e219a3c1c783111e133c442473586160cba2f5c1b30b6b133467185ea8b130a1c2bd85790e6907e62bc857703f2154414b85890b6a259a39ac877047516d62bb85790aa20a5c2c489b9110227bc17882ff04be27942be857713d61cd42da82190a0600f433e83990762148c40b89e8910315dc2bc854f0af615e443ac3e30a2d21ce1858923039121c61858c99039121a635585eb035d219662c862690531504266481780b61e4a3c1c57d0af623b448284d5111919de2be857b102d18f614689c68c671344467461b945227bc4e7828d0c1507e617881f90afa15dc17c82190a0607c41cc83b1050e0a6462b80db05e20bfc12f87350b6a186c2dc867d13d6287c4d68c8f0c121abc50884090c7907e64bf896705fe0bc412f897b04a61e0c4b7830b0afa15dc26384b503f20ed44b9850309b6083c66841f992ee19dc06b896f098e130c3f58459080a0dcc1f581f9038e072c673867c83f317ec331863312ee0c2c198833903f11e0e4bf82f905e20a644b081f1051a17f6107860a8b731e0c4d18255117900f601e85e0814700f42be857b014614e443c88e309aa2332051c57d0af615e42dc403d8af615dc01e80a30bfa134c479482789a2134c4514817914e21a426a88a08fd711641f6461b8312007c30d82c48f9f035c0c481568f270c2c632467d8afa15ec33e88c5115e1344458478384a622f235cc9eb0142182a0fcc1f912d519f62be857b10e621d4267886e8cef25bc185897b0afa15ec26184b512ba104412c8409118222fc26884cf030919be65181c68c37002c18284c305fe043401c812e8c3322fc43884d1118117fe444888b099e22022fec57b0aee028c44a45e9803e062405945e185fe0bc412f80a10359174e33e84cc8b7b101419945b99216224426a88ee8b6b131c261834906a2166600d89348b2f19dc6394587811e024441b452d906a1e0a027c17b013e000c2c385b4809b013c002804c8a0f0ae40bb434f8aea141a096c22f01a100d601a812c869b0d34260834e8a130f2c661448d87a611d42654177834a05da210c2ad0ab91066215849d079a132a162c01f01550aae20d8311068505ae0ce82a900c605aa138c003137a050a134c42f0255096e00f8420830b17f40e34183870e01fa0b3c66f0b79042618284c70606320a083c22707920302080c00d001503fe22c8372817302e4413881702821faa05cc0b910a204dc47040b9827604d443140a193d6094c50f403d8afa15dc25e830505f2028401e8177105100f666584c7014200f425e81f9072d00f605c857d0aee00f422c8906807b15f42bb80ff007a03ac25a848511fa0bc4182848910ca065c05481ed040e322207fc0b90262040401e80eb014215f42bb84c3060a0bfc095893d01fe1f3a080c03d01d615f42bb84c3060a0bfc17c812b0f9e03744558ca5049503fe2bb857b0afa243413984250af2243c1568471033a02842b684c7060a0c0c0b385e10b2e17443338121095e008405d88c681f7115c14c40b98aee15f417884b5007a03ac182819310ca130c17f812b11961f3a01ec5790aee15f448782ad08e215b401e85970d72157a020c01d196500fe1d88370807b15dc2be819d014215ec48684c709860c1418185d1007a1f3c2128273023e047401080df01aa24043c9802511e20d4c18d8cca807b130c18282ff02561a8405085770af615f4486856d098e0c1418180ff1206106401e879301aa0404020889304e2254c4c9852d02b202e201ec5770af615f448680ff120600fc138803d112500fe2bb857d01fe240c2bb857d0ada1a842bd890d0832130c18282ff025e03ec01f852e81f733842bb857b0afa243420c856d0016096c295403d860a0bfc261812f19c215dc2bd857d121a10643338579121e11c40ce856d008a00f447883c7095e123443280fb001503fe2bb857d0c3215e448782ad033a15ec486856d020603fc084810710ca06b413482c505ce15dc2be85e9033a02842bd890d098e130c182830305fe04bc0c2879301a20404043899312a605640c141858afa15dc1118893007a002a080c0410086028a05cc6670bd215e42bb857d121e11c40ce80a10af624342b684c7060a0c0c29081ad0202219424684af030a021c05c80d10f25096e2bb857b0afa243407f80fd120614840d6403f807e00f405141f98af615e41ff851683eb1a942e941738c360b9a050c17303f20284659417383f202842bb857d02e61f3c0fa800b0afa15ec2bc857705fe0bc412e8517035a03c41f0890283f305cc18182ff002600340ee8cd7118507d62bb857b0afa24340b987cf04e610940cf81f50042047c2e885970bfe268c18182ff135a07e40ef8cdb133d07e62bb857d00ba15e448781ab040a)) (q (ReplayFast.packedGroup 6 0x4ba43ac3ef087a0faa439c253038d21ae202886987de0fa2433c40507de0f9a420c45b01b60fb241ec4a3032920ee12a823c828b162c2c481449053064c0594229856e08a4183482784a6070a343c1c7039606f634381bc8fd732e42ad412d87ae04b23dec25f02191e0e63681ae8c7f1df418a426787d60f9c00384050c7d098e13382eb04c51dee19c83148d97083c0e446c783aa071a362c3ff064d1a6634c83ea8d77112c22984ca8d73005419146af991619d2355c3ff0d4b0fa434cc007064d1a5e63a83148d23160418a4687847e08e22cbc3671962165a340c335064119fe506819e8cfb321411e416d82a206940b684ca8cf70c5403786778b6218aa33ac1cf035d19ce186858e8ce309640e4466b98ee0daa334c8b3033d199e12f8277021d199619c819e8c2f185c2ad4663867a067a330c0f70b96162a32fc58f0c1e08e232cc189058919261eb80d28907120c15d817687270e4c193464787361e4a31fc325066a067a31ec23f0a3518e619d819e8c67075c0d7462f839606ba311c2450c3d188605b8c790af601ba30fc2390c3b32340d9461b848a31aa30cc8e70d2e149a30bc59d0d95185600b83268c23005c0df460d8b06181662e819e8c030e6c19945ff8a0a1a3c2b54235846a06ca155c3bf055510862b88420854f15cc153456784ea097218cc309063114be2b9852e82d306740b44163833a058a0b2c19d02c9156e2b78566817f068405f431386120c4a18bc309062d0c5618483148a5715cc29543318ae2156a196c30b0659067e1858330818b068406240c183420302090c19f024104760cf811c823f067c08f455f8ae2157a2acc5710ab115762b8855c86cf0c341b34369861a0da21b2c30d06c90d8e186836286d70c341b545058aea14122f0c6230c09000e30a80028bbb185430845cf8c2a173a2e3c6150b8d16c630a85b08b4f18542d345db8cc617722e6c6630b9916be33185ae8b4b198c2d245c58d2219222dec6910c0116e635286588b571a9431c45a38d76191a2c9c6c70cc1162634385da8afb1a1c2e2457b8d3216aa213c6af084d15e635786808aef1abc2d1456d8d5619fa266c67b099912be33884ae8ad719ac25745318cd212ba284c667095d141e33284ae884f197c21342e78c3e0b9a0cdc61d05cd000e2c98002830f066c0c340c38342030a199c30b06650d3e1e2834e80ef01dc28344d1892e1422263c57b128904b60d4812c830700540c14269834e09a2261c0170649041e0d08106886310c466444bd802632d206ac1a901a9033e0d480ce81a706a406940d1835203420b8c1a502e105be0d2816e82eb06940ba41978346065a0c9c1a3032504be0d3812e8253069c094412b834e04aa25ac57b0a6106460d18190832b068c0ca448f8aee15aa03dc2b900f50cbe17384af19821882182c4cd10d219ca181c61705cd0bfe17386230c410be60c480ac85e3031c05641f9841e07c20d6c30b0309042662e85ec81f70a1c0f981ee81470dd40a680b2814300441a84047841a07ba01ec29703e100de631832e806b10241994031807a07e42bd84c3096a0c0c17f82f103be079412f800f014200dc01a804701b62204433800b0b72104401881ad0bfe028c28f85e11429028e41e808f0ef1011e0508037006a0c0c01e82ff03be15ec2bc84c3096a028c433841107da042407d804703dd04260fc84bd096a042431f845c814702842bd8579014621d41ba40a3814200dc01a82ff060600f40ef81f90212337c05181ee821327941cd89e8814700f42bd8579008f06d428c4037807a07e40438305096a0bc40cb887710cd00d6181803d05fe077c0f2800f05e2097c2be857b060a130c25a804710ce002c2dc8411006a00dc45c88b710761ef445a88ad01de133c4d6404785e20bfc12f8305098612d406c85b9082204ac41d87bd116a03bc02389b0814300f40fc8087098e130c25a82f905e20ed427f888503e20a6406d87eb10ce1042027c057009d011e2bd8577008e32040d640478a3e148c45c403d83f20be4178858909fe00f44f289eb008e13441cd89e9110a22044f982991372028c146887909a618ca023c589007a27bc4f5857d0af215dc3068046807b07e4178858909fe083c2b682ff0c7e028450f8a151452097c2de803d09a2042433e839b03d2093c50e80a3091e220436289cf0d8e0a34344887918aa18ca2dec63f142a16f40fc8335104e16e430d8871110217861cd8a1c8b7b036406d85b90c3504262be857909cd028631f81f905e2162427f820f0af60bfc12f8109142228942f080a10b7a0e6c50c88810c7a1ae22dec5bd10e5042617882ff04be18fc435804783f2021c178858905fe097c27f857b060a131c26184b506920d440088047104e002c20885b9032e042430c81ad0a3e22e42ffc841011e1dea023c4c303f2021c17884c706920d4400882ff060a0be400480d901b604ac14c804703de21f466544d18afa17fc31784d509a223a2317c57d0af623ec26988ea8b1316244f7862f0b1207c466f80db03f2021c2be8577098e130c25a8503143e0ed433b80fb104e1042317c58913de16240f88cdf01b607e431f80870afa15dc26384c3096a0bfc1788503143e2854514825f07320ed418580fb08b210142088333104e18bc01e867d0d5e070433a88290f05220622c83748b7b) (q (ReplayFast.packedGroup 6 0x70c06e80df062e18ac65681b30552189c62c87ed0446008c13782fd03460bdc3fe808b04ae0224125883884af24440cc80bf02ce0b9c12b81c8811706a40d1820f011602ac48d47d9836e004c00687d88ffb0c240d481a5000615fc348862b19160ddc18b808301c21fde0f981b28fdb070c62a87d9834a070c17e82f7049609143fe41c385fa06941808925004628a4492802305fa0c0406e886d05fa0bdc12541b78f660bf40d481a3034a0bdc18082ef1292315c0e187670fb2316c415893b01ba315441c81b71285070e0d481a503861fdc3ad41c39276315c3d9894905fa0bdc18082ef119a316c4a387f710021fb412689190386003c2fa8c5f128516362c6823c98bf31d4645831701c206c262dc1a9034e072c011804d1231315e0d281a70fee1e6a62ac0df01ba18a2466c0050352068c62a47f78fee06a40d3804d1232251c466877710df0bf4177825e8eef06a40d3886f0f76008c3bb48cd800e00140d181a711991fde4a38007000a068c0d3893b0fee2336126810d04a224fa3fbc1cb000a06a40d181a70fee1d343d588cd18ab083c04680ab127123363d9894905fa0bdc18082ef119a24640078943038617ec2fa85f319160c5c07181b0919b00bc66981c28fef072c3d98949000e001417e81a305ee0c0417781a701be03743148943001e246408d893f021e10140d6894c8fdb00843d9894905fa06a40d28301034e1d6c3cd80230fda1fdc1078801049a07744a381b7038624ec3fe85fb01c22332400c1a7034a1e6c0d187d9000e0014086880101da24fa3fbc1a503461f640d4875b000a02ac3fb47b385fa06a40d28301034e005c008801512321ecc3ad879b004628a60ee87ec8fef31543fb47b38022005448c87b3039628a23d9c011002a24ec00b82fd05ee0c043d980dd049621b60ee886c98ab023449c47b38022005c17e8301034e07743d94a29802a005c5148c5512760bbc18082fd05ee250c0d3824b048a1ee262ac93b05fa06a417b80dd0046092c3b94a2992760bf417b81a71451220e17e81a505ee0c0417781a71106005c00a894303ba24ec48c8947039e1fb4514c7b301ba092c4364883800e001417e81a3034a0bdc18082ef034e252c4f089290026275c0ee898d039e1fb441587b30266046c06f89bb134a220c0a883df021d1dae19f83391255152e1c584eb0a960dca052c3d101491d463b580ed0ea119ee1bc867a8b3f09cc212811f0b3e030a298c3c308ce14c2115c27504560792295c2730a552896184830d186d063e0c782cd032a103c24d83ec943f16840164a1d8b8e18aa461c3db01a51a5e19d86968a9b081446181ec814b08b405280d0893312642a6848e92ff0b6416781f085a30b444bf4a19859e123a447c88f06e1285624a84cb085610a4261488f802e223a246c495091928461bc831493df081c27649e589422232461c21703de004c10288c313ca27bc0df49ff800a27ce0f781ed037606fc13d82af13e527be15789ee93e70b2c4f7c22b060d27ae240817684f706fc13d81ba83b7003c0ed81ba93d30cfc18a49e5840a004c461827b037d223e44783b110a60dca4eec009003e0fb41f584290821273e05b802c8407080c0f749c7855e07ba4dec2b303dd26e619d83149363046c0174045886e01124d6c1f1056207b215cc2b903dd1236215848c9357082c4d1c29103dd267e106804701060acc0a58cc6932712840cb497f859207c24bdc98102b226624bbc377063125ce19a804c8d5f073c0e286af0be925be0e787a30bda19d23d1c1a3034e317462c8333038e03c407987a2830b0c2c0c2496b8672135c39a8967941a1a0a4b0c0f90666173c31a495d8852254e24e84ca928b0b3424d814d032524f626d844506d5148662c8c5d033e14840e348a184a22282498c2b9198d248e06a822d03d9243e21684b4921b32f40fb449f8442141216ac49f05aa123a485c38506e108ce21c8285025d04ae11980d4822b10e409541118222002408a490788ae0dca35cc3950d7108a623a847b07d500c6018822882db00c40b646bb80621aea246c03109191066018841890a700c442944cb8062132a183c031060d241610081ec9207160418b490186ee0e641b848fb850e07c2412c82510c1205609b881491e701442c746298c520c5a478c3990e691f8618485908f3f1f84076879e91df262c2ad48d19036215c09a88d09067036c22d8150905f1f44419813b105d23b614b81ee91d70c342c848e58b3617920c2c40904b20612471cc6d0ce919f6143867c904b237c09a8824813b16cc04e436398b60d8a470c679119f321411c48cd8be60c5a3bec77d062d232e10781ec918f0c2c2c848c580363332428c53710a10cae28f832a8ce7016433948c3840a004c0dd461984aa1862460c2c70ab522fe0e881c4917b07440d788b99382071245bc30d18f91b2636485048b2b165418a48b580ae163a458c20d03d918963128316915f089428448ad84a2321a310c0510c4122ae0d788a7992617b2451c20d072d228663081c68d931a3c364489b867218fa44ac38b06e1224e19c8696883b107439a46978e6a1a5c316489186723392447c0170645223616b8194808b0114140812e911703641f4488988b6036c1f54887816602b4442c22d01a921f6294852690f326b44d583068b6316c43214877885e) (ReplayFast.packedGroup 6 0xdd23dbc2270a0917fe11383c90bfd1ec61c58372838726ec26284c9038602261a580888a7f074444d4423884614fc29c88628847214442441818bae16fc3dc411d89262302083c1810792089c19782e702ba05840b385d5020e05ec08e4181844e06040bf817d05ce059c2ea87b084df17540b384230f75038e137822300460b9c07181670f6d1f0e26282fd09691eee01283c70f7304843dbc1590189038e011822301c604823d9c1a903461d94113884a8f53068c0d2884d026e204a3c6c1a3034a1e323ccc1a3034a069c3cc81370f511ec6083815902391eae411813510bd1e8e09a847110c11e6e0d181a5034e1ebc09a87a08a6f068c0d285370f1b2054427447988f224c2334c30b067219a23c5c47902e91e2611780d48f0f015c00144018802100c2654785870a0dca3b9c2b704951d6e1b983cb06e91d361c080fe8aab15842aa4733800e3362252c4a5091d085623a84c307a62852108c21504220c1a1c9c015072518fe1c3836e8c5309140d9c1b30c4f03ec11d461d850e07ba114c3cb04520fb44ae83ea8bcf0c541ac87348bcb15f42f745e3801a319a2efc309100d171e485849706e516e6003807e8ad315a40288059129d15a64b88055127114560d989c1039112b60d481a5002601fa254c4a900a2015c4a044a99272014c4af42df839208f412bc20f11f5077e0268049001e077a0c3c1a90346280a079c18701e612a412b805106c60b7a254c18701e6015c029893906c706a40d18219076202c216fc45912bd022e26281a90992069c1a4808b0099061e0c380f284bb27040d7425788b225020e1c9bf067624820b2c24502c7187411d40f381e606a40d181a5034e05944b8805100ae253c4e180db029e0a1c4f388b1041a083c03e860b000a0034126810d02c505960d181a500b601644af883301b625f40a784db050e25940008ca112f103ce0d481a3034a0004079821903e202ac1628287000a01fc0b2805500b624fc4a38941007a255c26d88ac82cb06a40d180ab03e20a1c0b241b786760222079c1a9034603cc0b9c2190155058e4d481a9034a12f44ed89e705fa0c0417781a7125a07740e7825d04a2264408d87b081e7001400d801f02c603cc0b4c21903e103ce0d481a501e6015402d8169128103ce0d481a3034a270c029894f00fa12f40f981e901620e640794165803e06a40d1800113ce28244d482510c1608f41078609016231741cc80351435058e00481a50346053c143801f087a05cc14b816303da083c0b2805513ce333c4d44165927e333c4a34163803e006c1bb81a9034607cc10381e901620e64079805502c62532079c2fd060207744f3892d141226a44ed816501e505ce00281a5035205a6106807c82c70bf418081dd02d2058c4f8416982c626cc4ef896f126d05960e787a30bd9058e00084db06c503ce4f3892d0cea276a045c2fd0602077a044c1a9034606940d38005000e1ecc0db8013001a02243ad874d0ece022c06f80dd0f0a1dcc28985150f161e341398425055a11c407983df02a21e2409b8169137624844da85e318aa32fc0eb852e81e706a40d18767034e1d340d2875b05fa0bdc18082ef021e1e1c077899d123e269462a81d710f1038e0fa817281170bf40db82f705de0c040098987001a247404480f303520bf418081dd0edd02260db800d00261ecc17e82f706020bbc045891d131a261c071802305be0594255846b0c521df4152821f04ae070c0448133018223940b14257923a008c17e83010346095a0b2c1b70026003404580e302ca0b7e48e802305fa06941808a2882cb06dc006808b123a038c01182fd00260c043d98007000a068c0b2825783ba20aa0b2c98d05ee0bf418082ef130e06a40d181a503860224099895913060594055814f0bca16f412b863f0552087c0fb4257835206941bb81e90105070e18481a9034a15fc3488c8b06ee1f640d740e3836e022c3d9898d034e06943cd81a30f56038c09981350f8600140e18309035207a404183770d21070e0d381a30f5606a405587b7011a25620c3c1a9097e0e2c4cf40e3834e06943cd82f7036e0bf4009830105de022c4c3800d123a1ecc0c3846b01c5061e4c682fd05ee0c0417783170c4e15dc01780f3839e15a2071c08b034e06943cd81650bca166c2f185b90bbe179c4c181a30f561ecc4c68309000e0fcc25484ad01c6061c16f80c081c7068c0d2815108b6265c22c899109b610f40d387ab0112023c63f408b836e00343d9808b01c6220c0d381a301161eac0d2879b0f6606dc07181330026001c00282fd05ee070c4da81510f721ccc4ce81a3034a05440d387ab05fa0bbc1ef87cb01e609743dd41c3811606dc00981c3062e18ac2e3824501cd070e0d381a50f360bf417b825681c7004c00687c9034e06943cd86f30386038c48141c385fa0bdc0d381c28fb307cc04147c9834e1bcc49489d70afe168401781cf13c11ee60d381a50f360bf40d182f7021e0f7c399c7c904af038c0e1c24b0f71022e0db800d00261ecc00380050386022c494811b134a095c12281a70346043412682fd05ee092c399865e84af022c0db800d1105022e0028007036e004c00681c30346069c3f680230fb2037c18b862718b2095c48f810d049a1ff404581c9124d095e0db8013001a1fb401189270fb200140db8013001a)))) (q (q (ReplayFast.packedGroup 6 0xb940d187e3034e1e84177842501c6047c07580ed0ace2012071c0bf0182151c22181a503521d7c10f87f302a6203c113853b09c2206c23682e30ba20894071855c823b05ec0bf85bb023d03160d281a90ebe088c3f782fd060200840f240c1834a02fc4078153051204f40d280bf03461f8c0d4875f018202343fc815302fe031440782c1034e1e840cc811d03f215cc13983031316156c27e80b8827b069405f81a30fc6054c407813d0e1a056a060c1a5017e203c0a981a30fc604f438680c102b714cc29a80b90a861642060c1a7034a02fc3d081a90ebe03040128819004213142648350823b069c0d280bf0f421554288850f0ffe14f440f40c1818a03040d280bf101e068c3f182c103521d7c0cc80c302ce056c0fc811d0a2215543ff891705360b9a0adc1a5035202fc3af80c103461f8c0d387a105fa0bbc2cf80eb01da0984402411d834e069405f87a104da14443ff40c58182069405f880f02a6068c3f1813d03521d7c22180c508da11a4468881f01c6056c2a9811d03360574061419b834e06943d081a90ebe1c3401288190d22057e18d8a0482bb038c0d280bf101e110c15085b7044a0cc208ec0bf034a068c3f181a90ebe023c40e808d0ff2054c0ad80b901c6030440784f9023a1b2429d415b834a068c05f87e303521d7c0ae881d02b6023428087f882b702fc0d28443018a11a440f81a302a611b4468880f054215c406087e30582069c3d081a90ebe06640ad415d834a02fc22180c508d2207c0d1815308da234440782a10ae203043f182c1034e1e840d4875f0332023c0adc7c303f209cc0cd859b0186008401284311031041e10c80b0818b110c06280e38a6612dc17781a3034a054c22180bf101e14e424780b8818b069405f880f054215c40d187e30582069c3d081990aba1b0c0da82fe8183069405f880f03521d7c0a983c9077a14ec278881c817f054c0d481a3020e1e6c09a876d0e42056c0ae80e305ba0a2c15f87c303f2109406084430f46108435e86bf0d8607d42cd80c50242060408f8159077a013c05f40c582a6041c09a81a303521db43cd815b02ba038c15f8837057a057c41f40c182a6041c3cd813502b6057407187c303f210940d181a5058602e415f8837057a20fc0d4876d053e066427b853b0792031441784e310ae019423781e70d26059c325859d01820df41ce850110b1079e0d481a30eda05ae1e487b6818b0f2403181f70c06059c062815f8042008c115882c82bb06a40d18153020e04d43b681a50aea15c429d886109ba137c42b808300ca244a0adc1a90346054c08381350eda087411388370a7613dc0d481a302a6041c09a876d044e14ec0d2821f105e138442b806509be110c2a98423008e255a071c153020e1e6c071842502bd038e0a981070f3606d40d481a302a6041c09a876d053e1e6c2628199034a13240cd82ff113e0b9c2de85c50d1e1b0c65b85d504de21540ad80e303ce05ac197846f02ba11ac468812110b60084662416b82a6041c09a81a303521db414f84a70a0a14ec0b584430aba108c27a84f70b0e21620b5c1a90346054c08381350eda0a7c3cd81a509be1374417885700c607ec0b58c5506fd079e0cc8107053e227c0ad819b0d1e166c0d481a302a604d43b681a50182018c032882f11a213843db853a82b706a40d18153020e04d43b6829f034a0f0c1e488d10a76138441780631219041e0a981a9034606640d281a710921f1c3c0815b03ce1f0c0fc8573084a155429a80b9058e041c46d82a509e2234a152c19902a6068c42481a90f02069c3e387c303f215cc21281e702b606942aa853501720b1c08388db09260ef404782a5043e225c26f844308e21674360855e854b066c197859b02c203020f3c1a70f8e06d6139815f8f8607e20adc15305c20b8c154815f054a056c15688971152237c26f88db036a06a43c083c9034e1f1c309841f084a236428981f8836b225c45481a90f02069c3e382fd06020084011887b036a079a2acc55f078622ba2a3c1a503521d7c4078153043e089c3f984df0a75150626e853687e70f0c03285090b460df205dc1530a821e642aa81a9034606640d287590fae14d424480b90ade151c2878511101a1fec22f841f04da03844cb844513220fcc3d8865b0cae24ec2eb8509017604822a3c1a3034a1f5c16384890f1a14dc23185470ab115062aa81530346069409d81410a6a02e42a28487058615043f482a10662151e47786b68a83068c0d381a50f2a143c28887df0faa14f607089968a77068c0d28821026a217229ac4b705de123a0fcc15303f22372221c15303460694412443f840e07aa0fcc1a3034a1eaa0a9c555034606940a989b7034606940a981f902d2257a0fcc4b705de123c0d181a502a6011c4a089d10992021c29a89c303f210fc4df83b507361e3a21fc9c3087e110c0438915098a12dc17e81a9033213240d384b5137e0ed41cd853b0a8a227446b87c50efe13cc21285ff11a914ee0d48199034e22943c887cd11fe13cc21285ff11f914d60d181a502a6274425b82ef091e0dd40f881ef06e60e64107820709c626d44df87bb0a7614d429e8543121114ee2a385410a751e3e0d481a50f1e23e4469881d0a72018c03288f71132138c47a47bb861606a40d388e7193a31740e581cf0e6a25cc49047b98762) (ReplayFast.packedGroup 6 0x18d431584698e6a24043bd42e3848a0b8a232c5ed0bde316464288bf04ae08ea231c30b116902ee44a83b10175117e0e885f10bf6110e0d78249117d052e30785f10c5102ee0a580ba88630744218442580120ec42128374886309440e3441d883a26e2212c1690432251405942bd995a0af2211c3991125108612288e0883f17940734319943a0c621fac1d713610fce0f983dd843207b21e1c58102410e7605682d7032504e61cc813903c507fe19c81d103fe09243be437f80fa02042408cc686af07440e78a3e86a701f43248084866306940d4807c865f16942f8432b856e271a17fc33905cb0c2431242e38472187c30481f318b21b2c0f642e18b2218d431585e685bb0cec0f142db86ea1d6c4a942cf8c560c5a163c49b03210b0611680d2857f233c2f742bd8bba18a2156c5d3195a073c33a824919390aa619d8316854f11cc23d8372854b011c45882a1850e17f214fc05b00050a7621e83728517169c3424289881a0fa2139c41d062d09be0f6820f038909b60068ca684c3073c33a81c5049307cc4654229990a323a112c457120e088e1148374843f016c63e421d841e22c2104ca0d0be6179a0ffc339117e219418b41fb8336174a0fac99b190e079e12b81c88367322c64281b28177079c05d414b808e2254458820d09f2152a05dc38b008e22c43d8820d03ea02ec165814b053107e610489a283eb0bd415882b301770dcc1b880bb0105079e0ff821303d9078e184869083c3015433d41b580b2191a05ec21f017906860d0853083370c2c0014199870a171a0c0c789124500d6185803482bf078c17d81e082bb081c4ff415b80b624f20a9c2db094905061858a2482570f740954115850a045209fc2cf093101de23e8076827b148426c413986ee0dc2090c33f062d047612481b881c70ffc1f480c5800e0c92060c46706f902fe204819e81770f4406980d1001a134404240b9879a0dc2011c1a3034a054c06080b9017e008c0a0813b018a02ec24284fb0fb9031629985348177054c05f8023027605040d181a50176030405c82bf09fa1f4a05ec06703ed02ee0d181a502a602ec05f80230276069c0a08795084a06a43a98573018a1a54071882f053a087c05e84ab08c611843f487db09ba14143f240bd8d86068c0cc81a5095e157405e87e881c706940d481a30ea6066407184af07860f243ed84e10fc9038e0d181a50239031605d8153017e008c09d81a3034e06940a0879504e606a43a985730332038c41780c5023b118c23087e909c61f6a062c153034a068c05f80230282066405d8573027606a43a981a70f2a09cc071882f084a03143f484df0bfe1f92071c29d043e0bfa062c0bb02a602fc011813b0346069c0d281410f2a09cc21281a90ea615cc0cc82a10aba0bfc3608227043e16743f2882f078613843ed40c18176054c05f80230276068c0d381a502821e54139842503521d4c2b981990a8a121c16180c10fd2118c150855d0d821b0c2ce82ff07860f2410f87db0fca138441740c180460b0c05f84870a8a02ec0a9813b0346069c0d281410f2a09cc0d487530ae6066406084610fb6137427187e5105e089c14e87ea8183054c05f80230276050405e82c3090e151405d81a3034e06943ca84250ae6066430b40bd834a06a40d1875307860f243ed84dd0fc9008e05d8573017e054c0d481a3033206943cc842504e6155405e813708ca1d9429a80b9090e008c01283c7018a03042ce82e3043e1b042af882f09be1e32011c0bf034606940a98555017a04dc29a80b9090e1c640d4876508ca02ec3cc84250ae6066401183c307e61674222835706ba1a9c295832b142d008e05f8153017a04dc0d18843034a155429a80b9090e04e423280bb0f32131426488450046038c18783488183068c0d487650332212c3d983c90181038e0d181a502a6155405f80bd026e14d405c81a90eca119405d879904e6109417e82f706020bbc071884706362814222853713f6138c3d8882f00c6252a071c0df02420fd432b85d08047068c42288430e3206a43b28425098a132401080230b1e1a4408e83530d420c6c32b884701be0fd205ec55502a602fc3cc81a9034606943ac87010fae04fc0718025101202f4230845f0882202c348815f101902f605f8153034606943eb81a90eb21e64071813f0e02163c01280230aaa14d405c82c7091202ec13984250ae6066405e811d0d4e1aa42ce82ff07860f24405881109c213743fa411d8d0609cc2128573033214bc2ff84d6817b06940d4875902a602fc3cc80e303461f5c24480bb084a15cc0cc8227043e02f440887f10b3a137c360878d054e04f2071c1a3034a054c2aa8535017202fc3eb848903521d6405d879904e610942b9819902b6057440880e305c6087c3f884e109be202c2ac878c81c706940cc879903521d640d187d70912057440882c7023a0f0c07185411015057611383c90239056e0d28153017e118c230878d1016138c0f7413d834a02fc0a981370e0204fc2c7811f8c1e08ea08ec11d095e16fc06140e3835206943ac819909560f0c40584e109ba1fd43c682ff0d861572062c025078e03060c084ae817702ec0a980bf027604dc0d187c3109902ee05f81530176068c0d287a902821f9a05fc4c505fa02fc25a81f8817f02fc06081a503521d7c06282230fde)) (q (ReplayFast.packedGroup 6 0x31640e380290dde163a1a9c1df13c60a8c495886f098a0bf4264830106a207943bb432d81b20bf40d182ef034e1ef2151c1df04a6284a0efc2fd03460bbc0d381df080a1eca0efc4c9098a0a8c1a487b7065a1e540ef80f30c190cb60d481a70ed5077e15184c509920d240ef802301b20fb4202828705461e541a9837506e60e641968631190a0ed427f81ec876b022c5008c8f13c10d4e1a980d905fa068c17781a7003e1ef21a9c2a30f2a132406c802307d60fbc1f68405061612dc0d28301076a067c316863518ea1edc1fe81e906a615a400143fd8f2a1324262834907fa0c5c4b442a381b20bf40d182ef034e1f2412f82a28c0b181430442bf848a0afa3e5c1a3034a05423e4c4c509920d443e4460d861618322c2c23d0b0a18223e4c0d90346069c3db886f02221f141ef83248f8f0e1419147c587fe0faa3dbc0d905fa068c17781a70f6d0c7e18f83ea8f8703cc2c747bb92b209144b147b7800a1ef23d9c25f0221077e17e81a90602069c00e81de8f5724a44f0826113ad1ea647d823a8f47263412289d68f370c2418689fa8f2b1e5429689f68f330e6c4bc47958a5a27f419e89288ee317842c7476b803a01222dcc1a9034a16e23b3c39b0e691786185830d1411022e10385e1061e022a317c3090352069c0f1857f066a322c317804c8bc31d9c10381f30bc203cc1b6820d0ed60c241bb8795061231ac3b8824513111e5617e81a903460bdc18082ef128618844b180ad003e02c44e986bf13391dae184876a8ee30c24471476b924a31ac122891c8ecf0c3c326c4c9097e228a2f0c20d06ea07cc1d8837507320c241bb85e10c9a18844ba889312d919364978893125517864a8889312990ff60d481a307f914b63b5892f0676283a1fec83507fa1dc404c876687fb06a40d1852c87ab10f4143802287830cf426c8967033d0df6217843307d108c611880d485a70b4c089819085470074086427387aa0e5a0ecc1fd03b206ea110c8f30abd07de1fe83ea820b041400540618616074419c889312d61cd4139862d18ba119c64581b105461c3403081f706be239a0fbc3c104420df432685e103ed1e460ea833d03091dfe0e786c1917206c20a4c0570291128e10b86c0854f0a9c3bf430388ea117214dc0ab094602ba135c29b04d60c0a3c7c00907d200143b2478d8472182462e80be8f07147428b843504fe12d23c0c3ff07d1088e11183728eff10a416d477d867a00da239c4730852125426547658eca0c923b6c3d909c91d96193848d07d51d7e19c85e68eb72bbc0288a988a9701642a547598616163a14fc30d053d1c361858036842b085430a46c9854a2aaa303c1bf0c0e06ea21fc20f087d1b0e1d683748d83084c18346bf841e169a090c6c710ca048235ec33f03ae273a35bcb5f001e2922358c1d111551aa65648bf9040b004c102466b92020c5230fc2390c3e183c0f985f30cd512660bd825109311a9e2b084ec825704ac05746a189e607b234ac2070ac2139a09cc30902711a4e642899b0d0d0b7e16f86348d23147428b823f0a5208e446485268d1f0ce40e881ac8d0f094434342b986120ae22dbcc850d6208ec2db85488d0b0b2414c42cf83360b3a221cc591916110a147c20b051e07ba341c25305c519ee0f982a1854207ba33bc3090949181e11f81cb192909260e8824883cf079c64742498492323c14381ef03e207cc10781af1382209a124c6090c0e31646458249104d175665085d50ba519ae4bb84ec8cb708341c584e88c97158428e4649823603da323c0550b1d18f61bc8abe829305ec0a44629800e081c4f9444f8712113c1b9462596e2136c5b5441f883e06c230bc99b195a110a12ec1c703e609722dec2550b790afe15f84808c27036c5ac460381b22d222fec05702f617f42c54235846a07222adc05702f6156c2c545ff8a5218f22fec5cb01f1179614c80228baf016402a8a888bab266c0f345d1888a0da22a6c9e70a9a2b22102c54d040a0cc22e3c253095d171628e851704fe243a2decb9b04a22f622dbc5570b6d16ee43e851a8b6f08fc28e45a784a231c22cfc0d91685167606c80db1729166e0e884808b0f094432f458184a216322bac33f03c50c661bc831881cf046c073457381b62f921fac33f07e915c60eb84808933126411e444383a2110a124c249035d15ae0298a8e8acf07cc10788bc8abf17ec0e3455d861232ba2adc58902910a8615081ec8ab3074412884310bea17e46458c85035e03ec11e4555859a064a2a9c1d10f05152e1cd866b0c01151e128858f095d151606d80d91721150e14a81f08a8317142b5453d83e60a1c0b1453b81b62d3a29cc30b0736013a29bc0db16ad14d606d80d9173114c606c8b448a5f0864458452b81b6036459e42e18616000c17045218616224218cc319192d145602a84708a27083c28a45118be61dea16fc99b0bba0b7a287c28702d10e761ce80ae890f05ec24345058cee01c2234c46908bd128e25181928a0310c40e885f509fb322c24044f780a22c0a15cc053000505be0b782b30571028e0b482190762028a27ac251095f17ec30782de827304e401b44a7991a08ea252c0530b1d12660a485db0c1d124e22b837488d30ce450685f308d112264538480890f102407c41f583ea174a240c245036111c619c81e288470ddc211446d8672) (q (ReplayFast.packedGroup 6 0x6940338069028a1d5c4a0414581da013a034c067028a013c034837901da270a0a2c0f300aa1e544e14069809e009406e804f00ce01a4184858f0c1e000c32180ed028a008c143883b139505164e1843d06ca0e6c4df40ed83460694419406983460694419895e80cf0c2402780dd03be0bf40d181a505de069c0f5805318f21764012814506f201a4033895902b21f6c3ce80ed04ca200a033c0dd02f6019c103855a828b014c06e899112e205640a1c17b02860f540a240698612014c2bf85a900d225640ac807103e61a9a034c05301ba0c240d181a502f6019c3ed862102b22474317898480cf06a40d181a500ce1f6c031876880cf06a40d181a500d2019c3a941eb809e00940f580dd02620c2418084a90b1e183c41d8954860306a40d2875683d70c2402781a9034a0a1c01180f30afe322c01281eb1272259404184bd03e60ff42dc41eb835206943ab85390612008c079858318b20bf417b830105de250c4a3861b041e07ac0f9855312a1186e06e867112a914e606e81a9034a12f44a781f1041e14e44a641078732041a2dcc9630cea246a2adc1a90346069441887d100ca1d8210fc30b061227da0a2c17b0289013e027821f050e12b210fc21f009e156c3ca80f30b0a0374184858d8b02279a2adc04f034606942ad830581e60c122adc55b043e0c242c681a9034a1d5c06e8251128d156e027821f06120de406e858113e2136c63e81a3034a10f4182c0db02a1087e02780dd043e1e6c4fd89e1060a12b41438580895b068c0d280db029d0c160d181a501e601540a885b91291087e1b98459009f037417b82ef053207c4107804f137628141468ccf13c1013e17782f7053212dc25f802308ba07c40798309041e0dc41cc8363043e03744b2804f136d087e35f80dd843e0ddc0ef82fd095a0c144ad861b0c8e1854193899d002a00444c0893f123e02dc06e87730ab503760ef84ad060a256c10f83770c8e0c9c00a893f0022247c05b89810c2a186c17e877301b9191e1ff84ac8ab709142ad461b843e0ddc35084e8895b077c25689a9043e0ddc0d481a50eba2692182c1df095a26a41ee81f3004a26cc26d89a1061a0bf417b830105de081c4ce887903a20c12256c61b03be12b449f821f06ee0bf417b82ef07fe161448389810c2a266414c899d0496056412286468e97083c2b4461b83be12b449f821f06ee26943b8839903be269c4d2874b05fa0bdc18082ef10f20ce438644ad8e96087c1bb81df035206942568083030626740f989a513020c2430d474b843e0ddc0ef81a9034a1d3c02e807f002a1d2a3a7c0f3043e0ddc0ef893f00aa0dcc4d4421f83be087c4d4874f127e1dd402887508eeb077c3a7893f0eea26941848779043e26a42bf89810b5201c40ac858513311de60f981df0eea269418481ed041e26842c785fb0ef207223bac1df043e26a43ba81f3070a07b41b884f989f213a23bac1df0e9e24fc4d3830b033615fc31a85a900e2077c3a7893f043e26a41ff826708b225ea3a8c36312b51d3e0ef821f135206a40d2805d030626943a7874b8e96269a3a7c1a9034a1d42287c00d0e9e0ff2222c1a9034602b40028330843f1dd40ef821f12b6269c1cd8cdd0c860d54287830d0005087e0ef8025136611143ba830d0eee087c0798c7c843f1dd418681df00121f2c10f8998888b077c21e844513321e5606d87ca8eeb0d540ef84c505fa0bdc26d89b30ac212d428c851707fe092c0d481a5099212fc25e839713dd1dc60ef837906e226a23aec379127e1d5e10680828eab0e64440475180fe1d3e04583308e97077c49f89a5001a06dc48f464783be069401187fb08ae0a344d9458581b611643e5455b835206940d3874b01be1d52261c335098503760d481a5034e1dd43ae80dd0e9d143e0ef895b00b226a20eec1df137625a42ad89a482e7081c0dd40258352068c012801b02e5017e12882a0804f0c3432340258ee2077c26284b7082200942fd860f004e017c128825513d9017e287823c804f077c4d789a10ef2079a012c1a90346161450687570f2a0ccc0cf8399015a00243bc830b05fa06a40d181a50602069c3a8879f004a009c3d687b503ba163c25e80f300be04cc3e589408f2b1de4204825113d91de60ef89af04a626823abca0d05fa0bbc0ef82650eae06a40d387790f7e00940cf4757941a06a40d182fd05de077c132830b096e069441987630eae1cd41cc80ad0f8627723b1c1df133210244e547578616068c0d281a70eae1e5c3d381330b1d1d5e18581a903460694012858f0eae04cc3b147718352068c0ef84b713c6269c128877100460a1c305820f13ba02aa3b8c5850f2a17ec07984570ee11e560ef89a713c609443638a0e8b0b077c48f81a30352249c128892b043207c40588287073216140ef891f081224ca3bbc1a9034605ca3b5c1a9034a0c2c18485e1030627da044c05d098a132400a80888bef07242fb819e8ad30c2c63081c487fb06a40d2800d00fd0ed64df8353931e05644a6432d926e0cf451041b7898a13240db42a39952176463c41b7869606da0efc1df003a0cb211cc245192d077e17e82ef04be0d4c19a81df065a007c4b689e3054624ac06c81a3034e04441fe80f307be263c1da8239048a2764261879487fb068c0d281a70046054414389bf00ae08f41dac6090c1e) (ReplayFast.packedGroup 6 0x55a18fc88908b623b414b807702a90c4e50685f30cd61cd2183c45907da11640c183ea845b08b44614305855e1a12068c22d01a10b2e14c82cb03d90c061fd869885fb016c0298a9a85ef073c177c2530911028619380a106410b6e215808285a70a5403442ab85320b2c45841a1834216ac1554105859a065a07ec0fd02090a9e399825a84f30f4c041406787ae019a0dbc3c9036d09de15782cb00d10226485878501121f1a132c3f7010503761c380dc84bf096420480f682bb0ffc0ae422780a613da054c18d031202a4112c1f1135a0a62111c1890219087e5ae81d516c508561228253149d08460e88a4483f722cc39a41eb861a239c62e81fb06b61cd20efc395064d077613c825e83870b4c0ca41b7844e030a012c10f022e10cc01241a9803e062408741a7839221fc07c41a5828a002a0d1c3ff0025062e19c831280270fa40098764830f004c251418380260a9a0b6c01305b50576009878e829f004c1114149802611ca0a2c0130c51050e00982248267004c200412f80260572083c013042103ce009848c81db004c10a40dd8026223a018c0130061026e00986ba8117004c20c40898026214a041c013099501a6009830680cf01d43c4404f8316221a012c277025d004e009804f00ce0ddc06e80690616000c321858f0c1e00940418287052e022441d8a1a8113009406d87cb087a01a406e836910760222041c4ad004901f61cd8cdc802700940348013034606942c280db029e0a1c033830b0b1e020c307807d0116264411d824507fe18544ed408b81ba009406d87cb087a019c18580690b1e183c0d181a5029e0a1c41980030c8620ec1cd836b0113136c51340838346037401280db00ce0c2c0d2814f050e161403480030c6a1634034802501b61f2c21e806706161ddc00d8c791962068c0d2883301060dac26d832d0e69020e0d181a9020d01f601280db0f9610f403381a3034a053c14388330b0a01a44b8897d0eb2136c30786b3047615243dd855713dd01a601281a3034a0c12033c067080a009406d87810025019e012858500ce28244b680590bc2009406e84ad050e16044f14067804a036c033801301ba263c08d85991255019e01280db0f9603cc06e85e113c609443304025896e0bdc25f82ef004a013c22e85e4809f13140ef84b70822004c1c286aa804b004c0d481a500d2060c0278025137e1d8c03e4025804a004c0d281a900d2060c06e81a3011205ec041808b00ce0d4c37e406780d2004c0d281a90306013c044808300ce022e06e830b081209542fe4083802606940d480690306013c509830b0105022606e8013034a06a40348183009e25b44bc840900fb1e4c1cc849280d3004c03e8015072a01a2041c95512f226540ac814280fb004c1ff84c503be12dc20883e70bc213140ef84b70822004c06e80f307d2001c1928335004a019c2c18c5d017e1cd43cc8a1a80cf26fc1da814312d9013e01284a88093001c18f4023800e0f8c1934013804616140448023009e0e2c041807d00ce004c1bb8049125615d4507404980260c2426281a90992069c00783490092006c4b6835302850226041807d00ce27640098023009e0e2c1bb81a9034e284c04481cb13c6078c0e7897312550226009894d01ba278c33b82590abd020e03e8067009e004c1848377000618ac3bd81e300260c2463c85d9009e0ddc2968caf07de132426283490106008c0278013011603741f5843d06da061c4ba861d0291020e0d481a7000e0024024407d80ce004c0278377137e11c44e24067804603cc03387b90951019e033804f0026022c02e850f03860cc2033c04f0026022c029805700fa143c1988067123606dc4b640678026008c03e804f0116019a03ec02306c612a2011c023009e004c04584bf09920e5c198852d011101e61848377195d008e26484bf009e0e5c28780138046004c03c8585137501e6009804f00a60e2c4a44013802610f44fd807900b626ea03cc04f098a12dc0d481a3034a132425f83970c9a05b4003807c8047087c009843d00460a1c06e858f0c1e20ec500406787621112009c04f06ee020c4a4801312d201e43cd89fb0c9a11141cc809b01e6019a04dc0dd010625240098969009e01e43268331001a24a44c6811b000e11141cc89fb06ee131425b81a3034a13240d3816d0f5e1e844dd8133053e190c1b2407980260d8c4b44013810625240098079066203742c289bb02f6013c0d481a301361c84368836d08ae1c7450280910e2a07a414687188137004c2c289bb010e0774143802308ae0a345024079802616140418949009e021c03c876b0c3a0772009c08312921e6c4fd80590136004c006858f0be217ec3d5409b809e193404183311291020e4fb84bf0992013c02e83970616020c2c282f705de07bc1438299004a0772041c4bf0992013c02e83970b0a26ec029830b0afe16a41bb81f3028a01c2033cc7b06c9013e0338907009d019e02780ed00ce013c01289690106252406e81a3034a26ec0bd809b0fb605160ac898c81370374033804f004a25a44dd817b13f6020c4a480550f36160c2d9814300ca026c1cd89f6828703742c585890285020e033804f01ba0bf40d481a3034a069c04180690026003401280ed131a1dcc3d1892912d226ec08d817b0f4901a60d481a500fd019e02789070352))))) (q (q (q (ReplayFast.packedGroup 6 0x20c2078269022a09f428d402386160c345be807700460c24185830d186e057425f83ff01ca0e3406f84c514ea0f9408d8bb501ee0b540a9810c81ef0c2c1868309186e0e341908c410c2a302c1ec84bb0116140c1e3820f03e622f461340e586160c341848c3707fe018c04183910141037e1c6834500220c8a03bc30906160c3461b8063080a12cc24a8c43081e2ed41ff830906160c3461b84bf07d6087c06d856501420c2c1868c4517ca0a345be8309186e0e5456b84e309060b2c0ac870080470c2c1868b7d06120c2c1868c3700c61014011852900ee0e441c680831886103c5da825501ee0ff42934077804614a4184830b061a30dc03b8321064e185419a8011181629d462081d709b20a2c01740778dea008c294830d0616281c5058309186e018c1fd80e50dee022c24e80df06461ae404180770dc903961dc830d06120c2c20283ef07c20fec1ef86f908c212141bd86450b46193c2c985090742111c0438131026e039437285c302e2109c19a86b8826f04c409b813b0dce063c37840df86120c2c1868c3700c6022c24e86b901062b5c1e880650d9901de03b8483079e13aa011c30906160c3461b815d07fe145c2b180df06421a6401186f5092a327c1de8ad709061b3403286e481bf0c24185830d186e018c1ca838d15ae120c26186e50f8a05642b94063861a0c2418584c1082610ac2168429085e037c19286b9064200441c28ad714ea2df42068bb502361bcc28b84dd09c6120c37d86eb0dca0d0403186e904621b3206fc42f085210b4215841309620c34184830b028210345d9850517ba13b41ba82c7010e0dc461c81930a3a05f406f873b0e720e94328864f0a2e195c34484dd09c60fc439f87270956127a06fc30b06122f740be830b0612050444a8acf17ba27e44fa830d0a2e13742b2878b01be133c1e287490e8a1c441d1864f08d5037e184870f0e861d1c37d816101be0eec336451d8e4a1c6c267872309ba145a0c9c1930aaa086c0f842c7828213b41ba850506120c2c20682c717ba2ecc591817b08561c6c2168725085230e426787230a2e13741b844ed896205042768505828210a406d845907d513b61d8830b06122f742068bb318760954591819102f6098c38b44bf87fe00c2233c0830136103c1f64439897e10e423381d71841139e1ba849188a2139a1c4c3890702020a239c30919c90c56282831488cf073c21c4415870a11cc19342bb89220e7a0bac1750576082c275403b807606021f1c05715110a6e02d80591509032e03481070036032c14d410985b2042433143c183ae0f021b1c4db0fc10ca603481871209098612883390bee199410786310cfa07c2060c62b0c6a0ce439a819f0ef6179c18b848b0772030423384150a81072602c839b0e19069e2028664825b1e043e2840507c503e62f885fb04c102c600f80b280eb01d4096409789160ca420b8362812b147427683ef12ed019e3dc803f076205a410c894503da019c05840938616024c0d380f912c2172c04b858a81270c2c04986350666026404a8c708127266c0cd809303910ebe1d780828a970cd447841e784a6079a29cc3ad010514b6582805b1635143e0e8850e894f0914253848082db0e240b6450f98da1202286c5b50901141e02d88ea89ef094c2ea44ef859607ba273c449010504f619e81d50af204f2272c329082e0d0a235c19d08d6141a269c50b09c9132e02a83790ae9062e19c818b10d6067a16cc1d7036103ae07582d8814f116c053404f8966013a075c0eb0b790f0e18483c2877f122c1df44c980b61742219c01d08650c7e003831e898b0ffc34c41a981ae06a20d2c12f0349076600781d8837711d40dd44a981b60c1a1e4c0d7021d0d3e66a81c4805331740cf8c590b9203dc01481c686830f14269834f0d1a0d02125c24b0a350f1e07983d909d10ef621583db0105068620d81a0855f02b41d982ae869304240d742d99726094c5cd42b781360fb2157c3ab01050a561e383c9077a23a20a6c49b059a05340ca427f803602ca10fc2550d21084610884a9043d00c632582af0ac2145c13f803084030d241e9876c80630adc1008069052a15440f882d90061130e23a849501050d2621a8348855f158415784c30aa10abe32585610a2e139c157827f0a1a0b4a261c56109de139a25fc43914e6074453344bd8cfe11e225bc18703e100de1848036896b1cbc37183d701a112b610c81ed00ce02ba16bc01b018e0a6a0abc30b0ef9029e18f8297007a002c0ab80a705ae264a254c1cf03ae2db2188c46706210efe19483bb073d0c461df831106f510e65308c0503aa2fd2108ca4d0422290a142c439050a12d2161cbf517f60ce45fb426b8ade0b0c477826a8947015445b448d80aa23aa23cc30b099911ce0cc81330752242a151c053054501fe03f8479010111c61e683db01590cb619c832d0cc911161d4837080930ffc1908049064910ce06c840d024a044a20cc2a70f9e0acc0bb4401803e327a1fec5cf0d3d0f8e21e854a87ab125422e41fb867207ea1dac2550f190e5e2608cba871701643ac436b893622321b1c5070cba102a0ddc4970796020a073c0170c2206ec11f81cb01ce26c41f784c282a3055c0a882b313d50d4e12986c68663061c0f6415591da159c01e410582a204140aa432d880a21a418b410b8216) (ReplayFast.packedGroup 6 0x5060e8814082ff05d45f58be517aa101419c86650d1e06b43188bc9039632140de817d801e005c52d8bdf067e07540d6417597aa094c5f6417184a60b8c5aa416f8cf61ac20b0c207054105463248b54828312245aa412988ee1172088c5e3155503be22581f68143094c2028013064a02842a2833504ce1e34318823f0d3616ea069c245083d03460a881ee818b326c0e340b986720722056c49505b502960008c9c81330944529408f8386043a03ac59100030c341848001061601d461b406587f603da021c3a70a710006021837109e20c24185804306e20dcc224808b16e603fc5ee808f187a000432d84e9159e05bc0ac86ff03d20294146806481170ffc355808b0641025e146823a80470ea41d74001861a0c2403a830b186e01d4021829d06120c2c047804301fe083c47d802317ba00fc5918c1d00022ecc0f889ad00ee0a6416484328047008c184830b008603fc5ee808f007e2c8c10788fb06e20dcc24b83a7087a11240f889ad029a0a6417682c901a630740008bb301b2044408b8233000a01fc094400180021262048c0150111023e0218906811b1124180407786e20dcc1d3849080eb008c35580438086036c04680230f01010e03a830d0616008c046809100862df4047813b08ea134422e849b072a01da047c08d011e0c6c048802300ea0c34021830b165a018c1f3845307d20e5c1a3843701b229d45da81910236025a047c02301c6023203bc075061a0c2c5be8be500862cb456b817100ee0564383808f01321b3c06886fe81230c3403a830b011a0e3c56b83d7079612cc25d8be500862cb45be817102b21c1c367808f012201dc44686fe812f010c37b86e702c2026436680970dd9010e03a830d06120c2c61b802301de1e0403a830d0616010c1e583b3015a03640628b7d176a0d1c21b8a751886046c12a80b881df010c0dd813a815b11ec132409b802e0692021c08d07fe008c046804301c5018e04d83e680870c3403a830b011a008c3c080db17ca04ec23a8b7d02ba0c741e98141176a0e540188ad702e2018c22e815909361c2c37e80ad01de010c372406386a212c4666806282830234011813781b21e02059c01f05f1023603a814080f70044462407580f604dc011849311020e1418480b302ea07c44d681ed053201d44bf82c9011a1cac39687310e2a1ca436a8523011e2ca2046c137070a01ec0598175061207b403a830b02fa1b7438e808d164505f61c2807b016605d418481ed00ea0c2c591809901221b420bac0b300f604dc0f88151829a0dd2059c07b026e124c440838506120c2c0a880b10166006c5ee8c3d14e22ecc60e828d04a208f43048c590d8e30e20a8c07b026e124c4408151031a08920a8c0f103e101ee10c807a81e325141ba407b870a04dc011849306120c2c61e888117ba05d41078b23012e01ec1e9834b06ea10dc1b5828d02a205f436680f1030505f6011813702ea025c1c2830906162c8c440807b06ea0dac0a88bdd092630f414683d3069610dc0b0818f01e30c24185824d01e204445d9407b826e01ec228837480f704dc440888d02ea025c03d41618dce023c37b409787ae0b0203dc137112a008c09b838506120c2c591815102ea29c42498c3d11022f744fc89f5041e2b3c05b86d90dba1b441dd817b012e11040b084b50d9e1e2c03d89bc82eb05f41e9813709ce04dc0be84b906ea22540ba417d8042008c09b8881061a0c24185838102fa139c209817f0e821cf41dd83430c6e193c1d182bb010e223438f417f89e605fa0c7c20f06120c2c0c1c60b183905fe1c0817d043205fa0bec4b102f905fe0118137110200841c2830906162f740bf8381112a03420bfc30d06120c2c0c7829502fe122c1cf86530caa16ac2df81830e7e06dc043888d0325063e18683090db21b741dd818f077d064e186830906160a540bf848b011e0e7c38d818f8ca616ac272417f86120c2c3a087390e861b7420b83430c6e18ec32e85bf036e021c446871d02fe05ec2054183877613920bec13709cd05d61c281370046124c44083d308a2124421a812882db0fdc24841518dc21d04047871e82770ffc1f34137875a04da094c30906162dcc61d8c3d159e2f740b88159051a04a450c8700826f008c1b683cb07ce11ec1fc808282531c2c389851f0e2104561c380db02a1040e248830081ef171423f8477098903ce00a83ff0d8a039413c832481cb0fec1c940b984c61bba050c32701e60c9203bc30b061a2f945be8ad702e2056437e4063873a035444282ed105101160e882ee80470c34184830b004601144fa89f900c612ec1db874d07022f742228b2306e20dcc48383cd079e0f441f283df187a267c5678175051a01940c780770db61b4436f86d90d9e11bc0bf841b0a820c4203bc30b061227e405b80770e0a1c2437e870302fe068203bc30b06120282032c7370dae019438040638046018c248816d00ed02860ac8b7280ef008c031849106e501160318385008a12441b7849d0602020a022c385008a0f7c0c1404581720c82011c063061a0c241858c37004601dc1c680df14ea028419083270c2a04a41e683db008a001400a8c0b020631040568ad703ae2cb405b86d281430c2c186830907fe30da03bc30906160c3461b83ff06160c341848c3700c60284011830906160c3461b80630722)) (q (ReplayFast.packedGroup 6 0x17ec09a8225046104060c885fb01d206442f8803107de15741bb86a7048a1fda076c06102ea040402d80ed032217ec1188817026b29041ab887281db016c098817501de03b42b083ef07f2157417f837709a504065788a3d166600741888101070103a6574843115e5037e5788aff0a022cca047c061071601840ba8b2c804b00941f44061873e018402b80030576064431a8c590be2037c1cd81ad0c021d9c20283e907de023c1088b8b038e06c419e821481bf015c1d080df039e0e8c0c885f109022dfa06fc05714ee0c44524409f933617740f34061873e06b4030408f80ae06442f882bb0b660a54642857d048a1204074830d047604d40e0809e80c3015c15d8c5900c20ea45c58bbf048a0be2030c057074a06d420283ed08a6112c1f483ef052a15f4098801d0202023c1be82ff0472018418880df16f108e65c5823915c90ea6218831116910e9602b83a1188e0e8e1888b8087430aec62c825310e60c340e8824516fd0e7e0ba834980ae097e15d8c5904be07444398311170d097e5c2825f18990206122830c80c307441cd833900c20d243b34033841a0e5435c803301010e760c3854300d108b61168080872f0c44578438b80b60124597438180b6015c2b5436d8036019a177c0b7067a075450f82ac80cf019c00f82ee82430914090436b81ae205a1a7c05100050bbe1d884ad007d0b8e0298057150d0b6e19d8312859f02dc1a742bf86760b74480870c84c7283407c412183a2048212fc24504b3094c186423180922c9a0fac55d10ce1e4a060c4090181052e0c8814a824b049404741c384a207d20dec011011104fe09f8502835b015c0c54107870a0062065c0cb020e150a0d0c053031706442e3417d80ae15720bac90708ae0dd427f84fb0a9e138c0f6413d81b2050a088c0530091030612c82da8143015c024c19108bd00a600980c1035a012401480a117a608c45e840a181d6028406c81c281d7136c5ed40a1837a2f4a014c1ad0092030400980a100522fcc5f48b5909b605d2014c013018206b402481d10052136c0d04029802603040d68049014207441b680eb005102860508bf317d22f8c26d81ea814307441778253070205f2024cbc3002606b40608bcf179a2f1c0888bc5169a094c1b680f707fe01245c88263000e028419a8409017e0ed445d863101c2172c12f411189b6044433484090a89044626d800108f209941cd8a0d0be604f4581818b0222295a112c15d126906b65eb80c117de06b45f08bcb17ce094c07b8049066a08920d6c01301822fc426d8bcb17de2f5c0d6825305c5030600982cf0716030415f84bf17a10afe5e98339169e09140e48b05043207b445881f3155a0de42ca41b786c20d7c44940c18716004c16780c103a206dc5f18b590902140418885f1173619cc02a80d906d62c320dbc2ef097e2d42060c01307160b3c06081d1057e05f40e383970bf606dc5f4439783a221cc2fd8a0d0be61d7c5a940c183a2094c4e489cd17d207ac5ac8481062232b402a80c081a70464069438b97ae004c167838b17dd0b8e17185368717094c1718b56835b094c132818f18b206b455942cf859e12fc5e242cf97962f1c5e18bcd0672094c1c5803107de0b3a17fc0d908cd070e07581c2837b0ce413482ff141a0fbc3b383e9080a198c52c81bd1609062e1bc818a8727138c277438b80aa1b220d9c271048a06cc13c420981b209b20bac175041209a452e838b0022319c586438189b62d6a1bdc33d03910dbe21e813a86db036407b436b88022ad2170c33905c103b61f4840f01d90d2e1f484050cc50d0e02c8074868306443074323871611e218ec2550619047e0c8811e86370c5c001862a83f709942218270800300040fd43118002143a151c00105450c36000865e86170004252422180020882184c00111e50c0e0008546860300042d342f98002161a0fac00103e90bb600088ac85b700042fe42d5800231aa164c0010f0d0b1e00088a08583000430c42bb8002160a156c0010afd0a760008c78852b00042c5428b8002174a13cc0010cf109c600087c084d3000426642658002239a001c001000508f600085ea84670004138423197b2004c5ed84db08f228340248335097a02fc20281371725089629b8535048a1e32024c3ff0092038c1908495060503de1ff87810f8a03dc1ea421f80020ab20f5c33903d61482104c00101b2184c075842083870004210853a837b178c0c78aac836f0ce410441ad8d9622c20d0c2ef16b5064e02a8758832300042c7418f86f2128c0c2c8750bbd060e1bc851482ff000427b417d83a200a20b8c3ef0061054608689e502250486232848080831dfc2f7820f190a1ea2014c0010cdd004e0b881210052003c5f68be500262f541298041172e102430383ff0d56138c10f412197aa2fb45f28041172e102412a8bdf02e200a40078beb067219940c28631039632140de404182e200a4007804080532f540b88121002e296c5f68be504a605f45cb84090052182434385fb0b9a05420bec121002604da090cbdf14b62fb40098be517aa094c5f581210f220fbc4458b9682eb00040e7850c82e32fb45e4817117a905061e085ff021104a600088e081db17141f580310251004e0bf8bdf080a2f545f5817502822f245f2817d07fe03b4009826701b218c431a8693172d) (q (ReplayFast.packedGroup 6 0x12208dc1c5023608ea0e0c05900aa2a420ddc35905d22a2a0d6c189003e04320cbc1d5067a0b3a085ca7d189a042c570417d80aa2b6a0bbc1cf14f505c6033842518cd05ae0f881fd052601a2082c349020903d606b80f4827313040dd4035806a2c3c58a813905fa2c4a09cc035162a2c3c12982a50382062a060c21704160ca204ec39b013900d601a80c117ee0b0460781e718150306060803501220e1407f8227070a0dc40cc807707320fdc340870c818300d425f80c117f2305412982a50659030602c83230272136c0c58c1a809310f41b24035806a01246078bf7018206b45e340c188b21ec412b8aba809300d40248c0b17ee3004607804b178e094c1528abb06f205c40be4049806a3044605805906c6300201ac03502ea00d429980c117ea301c6018253054a301455c805917ea094c4ea8315039206d411b825904421a7426a840703a60122060c03502d6012c014805702ee065c06c80c105c22e920cbc04b005205dc1cd804b0052015c16482e10f26190c60b840504a60fb4152843d032e0d920bbc05705c22fea060c05701820b8460b416b97f20be460a413997fe136c5fc4035806a05ac09c8c071812136c0bb413982d60b9460d84db182a305c05d83391582014409c434f9102108c07f432d84ae2af2172c03502d6094c17282f905fb02ec254822703150be61298c1301262e8c06c82a5157a0d3c08442e58736136c60c83390ece21c4316820f18ea22c45088ac28127094c204809284c7015c1314177980602ec0bb84a9178905de55c805104c505ae01a8343051605fc60a84a905922f3201acbff17ea2ff401a84db17f205ac25480d905862f0c5ce828d02ed05ae0a7845917f62f0c1648108806b0a2c01a80db05f100d61328bf5065a2fe401a8b9d05ca09b40b58a5e806b172462e82fd006a1d545e1432d97ea0e6c0008bfa85d3014c58341978c7a304a0bbc4090c0a20ea084c62b0c6a0cb2082c0db08b2220407f83ad02120e0c082819705d205da1acc05700a22aba1a5c33b110203fc1cc837708390cbe35e832f0c6500de1ac803685b30b6419783f486930e1c07f434180a2052a0efc01503bd0c7e02880571561013e24b804e862f0a1c08f431595720c24588431380b605641bc8314861b063414c430181b231ba171c3d10301070602c81c0844f0b8c1138aaa85cb0b9403a42fd84aa121a17cc2c9178508b600a83950d72083411688b0813b014404e42ef83422af2172cb0f00a22ada16ac33905a90b5e19d82d584ca31740cf886b05c90a261fc828881eb03d41f541bb87ae06ec05942a385460b54306409d816e027415d42d5880a0dba160c385011a0b0215bc3f7056d0b1e029829480ef0e2403b42c18116242a0b5c33b062609a205ec33d0c1900b60eb833f0c6627a401684d7017a1a2c0b542a98322183c31382d4854f0114532429b832217c431940a583aa029214bc24503a22e12135c255025217fc1604263851a08da12bc3090b8d08e60288302846f0d046474235848a025a118cc8504f10856146811e83ff2c6c0048b1283f32e8c0048bae83ef003c0d241e78ce6171a0e3c25302c1070602a8a86826b0d5409a41ab862e0b24315417b86f227a20aac20703d904d602c852c81d30de4074411b850e10fa08ac5a90559042e02882ee80670034019403b87b600ea084c459022902361c1808c8203015414d40e989b61322004c1ab0011032e2db82948103095404040a7808e2b2a030c0db089a07da024c26b0a4900260258009009205d4030802901962e1405382531899029e1228489014e073c029810081a731343418b848197001c06c8bb9170a09441228489039e29ec053805315be07e406380cb06fe0bac0f9851305ad01860258049001205d4014805b032217ec307806101d1029e0c880a680c309140f38b8a8097036c02540498212042c06981350ab200240ba8b45009600a402482fd0802178c5ba80611495042608580d302ea2df2069c1350ab200240ba811b02aa007c0e884810bda31740228245091209340698405188604243328a7d0b3230fa069c3e902260fbc0694155808a05d45dd411b82ea046c0aa8028826b15640ba8135021614c209ac55902ea042c02280d91775046e02d83108057046c0154119848a047a020c1cf048a0104240410b82ea01240aa805b0051040656f85e314f5029e2f885fb0c1e029c11b40f5854e11f420c40ed86c20d7c34b40e987e60b52030c0f900c217cc080407980621a9c1f7807881bf064407c40a7850e07bc0f881f3041e08d2030c2630c7100260ba80090052036c03040a180b20144568406182ea0024014804b88b6210418f8297014e042c005400982ea018406c80ed0012001c06f805b032217ec307804b01d201241228b0104a20c0412b8236809702840e4833500b60aec2e48191026a0304128817b058e03d40e581cf0232012c53f41358c1e17ec0f38bbe81bf0d2406f40ed80c205d406c83a501be016c59781d1058e2bf2047c3951162083427984e880c305d4030808f01da070402d8135039e06442f881c70f020ffc202814109022bca0e3caed0ae22c9a0e0cb3303822c940e38381002a068a0e3c3971665070630b81ff0c6a0fbc1a5413580b60cec001860d0c5604062028869055103b603080ed02ea037c02d81010322) (ReplayFast.packedGroup 6 0x49203dc0d9060d017e128825d00bd01a605580a70172304c05580a700d202d405c8ba309ea08644588abd14c60c2c00980c300f6300a061c0a7015601a405c8ba3016a302c1308409182902e6055816907ba07cc03480a7016a0a1c0b18245168a0a5c06240b5814e0f740f98169050e02ac0248bf902ca1892053c169050e0864055804909b601bc5ff88b1159a0154040c1190c4901a61ee81f3043226b40b480ab0092007c05a82930cb217a406b8189045e0e6403480a703a60dac09181a90446101412680b90186136c03780810c462ffa061c0c316d6188c5fc40c38186302c16f83328187188c5c28b7d0d1e2dd205cc0ab009202e426d806f159902e654d86231579029e02e80c7014d02d610c89ad02d202ac0248299031a02d4053805d03a502d60b48049043226b414c804f003e0f740f982870156031c05a80b900de004c0ed806b80d62af205cc0b5015602e426d81db17f102e602480b503b62ffa05ac0ab009218940378013170a2d840888a9a8157012403380a302d208641d889ad02720a640c680f0814f012405384db116228d2053c8b11461023e26d8a6e81032e245b88b6516f62e0c5c683790a7d01ae0ac8053055a08cc2d4817900d602d4055404982ea0122026c1a5037901260268049040e081413d801701dd0136024804d040612da026c049052201340fe8330809b0a4416940498092002401a8219007a00a41ee820d00de0bbc60a4049897e023c2b0804b005200c41f780a700920f7410c8169135624141ce81f3041a0a1c0618163047e091428c8b6b16da2da454a8201050a0a0c19c804d016a0782024c049184e30bc0ff83390355012601a805b00922da46158081048a0c645d68209158d0126024824515d602e45b6404980b6012430f8aeb163e095418c8af904122a22053cc1f17ea2d9c611805b048a0c745d580d902e6046a024c39b023e0b840248287014d030e1618bf517f22adc1898b5c811f297c04781db1489023e5358a6d146e023c25f8a66811f01641708a68810f0adc1f4406180de0024017803506aa086401e806080df01bc043802f001200d426d835501860f7410c8169011e2d7c0f9803d050e2aec6078029191e01540ac860f0b5e176c634835d028d030e0178009006a0d541ee821902d2065c0f9820d007a0a1c55d802900aa0de41818ba101b231bc60685750d6e31a460782290b59021e03784bf005e0d540048035043200f4014805b010e00bc0c58c16810f00bc1aa8009006a086401e802900b6062c1708c0680df088403781e680e3144422f406f89b600bc037825903063062037c1b709b6091411b83dd041a2a7c11b821b07ba07cc04381b70486090426d818300aa0de40c8829d03c617c4257857b066e06bc127807100de07340ce80c302ce288c1734237836e091426d823705c22e3211bc4db00b22bda0dbc4db005e08dc02c8055036e09640e38b3884b300d42978ac2846f00bc1548035062e05a20f3c4db06aa00bc6088b8303ce016402a8b310a5e2b720f3c31103cd088626d825900b2016c02a825b0442094c017823705420a940f986231585088626d8ae7002a0a94128822084b72cac2978ad484b3062c12c84db005e306c1888c5284b3136c5c74237854a2a7a10dc0ed01bd079e62484db188106160e8818483cb014455041db848a071e0b4853d07b906fe12a8648834b004420a4197805e30040048c3c830b073c53b413b805e30340048c4882730ec413f410996d204245b6411d80020d6c290411b84da2b12085c1b316d503d60d98b6881cb2b140288b1681c32b1c0288b18819b033458280511559033602983e281932ac41848b0880c3141c014404f84360b34162401b80c203d40c484550512006c04180cd055d00962cc801f01ea0624027844d004a0f7c2068083027211c4190402f814a00ba046c08d16e5029610381bf03de05140a184a905960bd417981e5023900be102802f014a042c5be40a5840a0292046ca9716ee2bb40cb8a4680ff068c36283ff01ca036c1c7813b064900be10280a5011a2b5c103802f00a207b410c8b2c805f0234052809b186e31040648a75046e0ab403f833f03aa1684070802e8193081c007811a814b026c077809b011a0324052837900aa05140aa84db038e312a0aac185116d029656c8add09b609a43398a8d00ea016c55880db0d4628bc052820f02a903265678055040e01fc0c8823f0bf603220b0c0db02110236046810b840e05840d283dd04a6003c08541d98312074a046c16104a6023410383dd03cd03be0a282070d2a03bc13986a6837f076400781ed03de076c13b81be83970a040dc40a386da028a08ac053022a31a20b8c4510d8505b61808170819306e40e5826e811b081c03f823f0372072c3a581ec80ff081c30e811e804732ac1fb8349011a0e1c011863f02da032403f4257851601d415c8055002505ce0b982c6846f29d41e18c40844f0b0436283ff064a0f4c0d180db044e04ee09d8350844f0e442018326827712c4215845d027508865e08bf304b62cea105c017034507d60e5823f037105ce2be8c96823705cc0df81cb047e046a0f3c05900aa2a4a0b5c18702d5031612880c48217042c59a41018702040400941d381620b8c162416b82d607b208dc2bb052a3164642811a80930de415c81f50c86)))) (q (q (ReplayFast.packedGroup 6 0x2c027862500d2002c01680eb002501a6029800d022a056415681f30b520f7403680b700d1013e56484db159900c661984db185d00161ff803107fe1854005802d064e0054190803b009a00d4002807b001600b41ff861500520c9c00a8321007601340278035000a01a431281910c1e0cd40e48235186101360b483dd05620132002c00d07fe0c9c00a83210076002c01686150052001419a80f9141a010c02d8053009e086405788f115ad013e005802d001a00841168100809b013c14c403d8d5e0032005c02d001a008403380d900160b440b88077032a103401e80050ccd00f600580fd001a0084033808902e201dc168834d07f210340ee843a80170034010806701b2002c00280890176013401a802d007a03e402181bb05b6032418f8677151900f606c800b001a008403380bb009a00b406682ad19160014044803500e207cc319803d184101c6026802d001a008403380bb019a0ab4645800d0042019c05d81ed0426033c0668005011200d41a680930ae20232021c0df0019002e026800d0042019c05d802d001602040f8807102a2049c00c838512160e9c081804281030204005800d0042019c05d804d011e0e9c04e8373029a043408b842f02920d441908018813b00340108106811f07a41b8837509c204fa040c00b009a003401080bb03da023c00c404d801a0084033813d005a0514097820703da07bc10b8081009a20f4068404d821a045c02688768103081c0068021060a08ac0dc404d84fa072a01ec0cd001a029c5638c29065e2c62016c4a9005a00f4006804d039e07cc33a85ed18b2071410781f1050e00340e788ab00de094c0b28b86809b0134040403d809a00f4040c081006900f601681f3007a0834040809d0bae136c006829b1865027601e808100d200b410680a0810300b4106800d004208640ec403d801a013401681f30102083401e8219159207fc028829b185d0206016800d03e6083401e8219041e175c040829b185102062eb81910be218cc58e809d159500b605a804d010200b40f6808f04320bec00680210176033c01a81ef050e0d3404682450476052c253860f01c20b6c21c408d8042057c5758a9516ce08445b680b7067e1dba016c1ed0102023c10c80bb009a00d4107800d0efe03e41228243001a073c0e285f50ada322c010802d0119023e1c284f9121500b62f985a5001a0b6c0168b7e8103035c02681ed03de0a1c04084db0432083c05c800d006a073c0e285f9190a1dfc122808e8173035c02681ed03de0a1c04084db043200d40068b6b094e075c617408183da086401a81ef050e23b418380b900d230c402c8080817300340f6820f11da01bc3bf8245171102d60f6828f030d029e15f800c809b0134147816a809b029c13a8281017202d401780d7025e081c08988ed080a01a4026807a8173029c13a8281016a035c0978207089e043408980d1081a010a05ac0d70359029e1038247037102160178069023e0164028854c80f730b426d8c2680d32c6c26d8b20809b00bc00681b50a9a30bc02880bc80930bdc6294037801a0084019c0670069007619d803705b90036006806f009201ec0fb8069001a136c5908c2d003a30940e481b5066a1014071401d80f607dc0348049001a136c5908059185a0b84619400d80f607dc0348035009a012400e8b1b184e00340428ac9008e0a1c3128245029608ec02b85dd005233340198c1f02c230ba042c01d009a01ec0fb8069163600d40248084801b0074026807b03ee01a458d803500920034050cac9010b0d04312407183de03040f8401d814e0134017807100520a3c034803500f6021405a824d04a2028445881f1003a0a4c19440a1816a094c026802f00d200d41078c4d03a222fc2fa8c8b09022e1a00ec05115be2b5c553845f003a035c1b58123141a044c0d380a0816b01340178069006a021402882a502de2b7a042c04d005e01a4599802f00d2013401a816f04a62cd2038c04d005e01a403d8035009204c4053838100ae011c10682ab001a2cb4159808506ee0e5459280711665029e0178069006a013412f407b809a029c03d802f00d228f405c8051016902e602680a700f600bc03480351462011c1438a4b094e074453d40b5831629f2053c06f00f5023e6478b8680f70134024808f14d5013605d807b009a019c5158a3700a229140a580a5006901360fb8069006a01ec02680a7162e2b14028814b16cd029e0fb803500f6029c06680e1110203fc05a839906ee224c56540b580a20d3c58e40a78006024c236814b16d1024e0a58b6c80f700bc03480350126117c03d80b5009a04841848aef08d22bb2049c02f016a01ec034817100ee12a405380b903422c2c5f38093173102e659b8239177d01ee0178069017602d402680b915b200bc03480b5009a02ec05c8ae5005e01a405a804d017602e403d8093152101ee0178069016a013405d80b9155200bc034807b016902e60178035017211a45698045152d02e6017803504922b6a05ac02f02e201a401a80c308be283405d8077017211a405a890b0a960e141fb8320817300bc06180bb00d200d405c845e818702ec0178069147e030c0288a32818700bc03480350296293205cca2f061228ea05ac1911472014451640ab95060114540407b82e201ec053817100ed029e06c801d081a) (q (ReplayFast.packedGroup 6 0xee1ff85c5002e036c3e28495044a00bc0d180110a660b042b28065080a077c190808b066a10ac1a8803b033e104428580b30c6a00d44cd8617008a0bac2478503041e07140e78357010e29ea022c4c70495005e0088533058203dc00a80070d8900562b28392802312fc00a83ff185a004406c881707d2082c0248a6e8023005400882c10019004600a84bf002229bc61683ff008a001c00b83e900932ffc20281411865011600a84bf185a2ec41ff81a3064a036c19a8bdb053e18d405f8c348023005425f8b71185a0ffc00882250d8a0c9406d8377066a2f6c0268acd00a6045407d82a2807f09145b44015897e00545c1813b005e30440228c4a802b0124160801518a22e240228c4e802b0b040248015005e017400882250d8a036c1bb802900b60ffc15d800318ba190c133843d007d01760558a508093005401783ff14ca089406c8ba9005e306c204808c802b0ffc010804900ba32ac00a807e809301245c78249171901261ff802100c618d40e782f70912012412886631782101409b405d80420ffc02e8635005e089c00383e9080a198c60c405d995a01741ff8063805e018c5c68c5318320bdc5404063933600bc03180d907d2101403e8a51054e2a0a03ec02f06a6050460d4063805e018c5288a650a022952031c99b195a00bc3638251169615c45d4405d805e089406d819b00ba2d6c5e7859b17e10176029805b05822b8a026c011064a0d141a386c506ee089406c815d195603cc02e805b00c60a7c321804d007e01f41cc843d005a0f9c25082f080c72eb46168063080a023461540c398ba013a060c055006102f61bc8c690b6203a205cc1530a05015e1bc8056800b001407a40b7800a123205ac00503f502be002811c814f00140aa40a1800a07aa04ec0050645024e00280ca8123001416b408d800a09aa044c0050365021e002812c810b00140c74001800a000203ec00500f90206002847880f700141764079800a16da03ac005025101c6002859680df001413c404d800a0d9a01fc00506d1008e0028548802700141c280ff002600fc0264013802a008c048400d801a004c5fc406d800a095a006c00d00bb017400986a880d700141184069800a0a2a006cc2f001a002a009c005021500365648053002601a460f80db001a309a034c0db0415019e002817e80bf00141a14057800a11ca027c00504c901360668074809706bc6458047800a09c2021c00504d100f6002821e806f00140e14033800a08f2016cb1900560b040168b1680630014463402b806200ac58280db16322c5c1ff822504161e0451b8035080a050458e403180562c1406d8b19001a2c72015c02b163500b60028b1d0002148403a839906ee0d6c1b88b1a80570014283401d800a19a2006c00505a9002e03a80058056007426d800b185a00ac00e800b001a012c5e9805b185200145fb81910be215c45b44005801600ac00e8c29000a2eb40258bd300b600341028207158e132c14a82ad183a15f42d080e716d100ae00e804d0056007426d800500162ec461a840906aa003401886630c62172c00e84db001630d40028bb106aa00340df86248057002c002802b097e2eaa015c00d003a002c25f804b17a2308414f833d0c6a02fc611401d801600740168bf9040a081c564802b00a20f7458d402b801a0074016800b17f2081c0028baf05760ab42bb85c1005600dc0198c1e8057003400e802d00162fe41028ac9040e0f7458d80b7000a2ebc15d857703de0a1c5b5808503ea00aa01bc20700f100ce0738b6a805b003401080a5006500760058005003a2ebc016814b167d00b60058005001a00840338af90176079200ec00b000a0034010801d006e019c05d814b019a00b408280e4806f00740a582450016003401081c716360144564822d183e0b64617402d801a0084033800b017603841a580cc803b0034005802116d6019c05d8aeb16d22a5402882bf05822d9a005c005001a002c01681cf003a01bc02f8b44803b00340168005004203e401e82db006e011c03380bb003a010a023c00d005a03e401e8a0d121606641c28399074e1cd419a8133064100de01b8287001a00b40e780c4807b00340108067005a010c00580bb0eb500de01681f103de083c0f9803c805b00bc01b800b009e00b401784db00162d92016c02f16c2002e006802f000a0084005803500ce05a4143806f174603140ea8c12803b2bec0288aa2801701040064005805a002c0238005005e00a401a801d00b6010a00ec00b005a00140348047005e00a400e8b8915e2098c5c3401d800a0034023802f006a073c27e8005001a011c0178035039e002c01680290bea0ab40e2821d0701001602380d9000a002c016800d003a004c60f8c2716360cec02b831b10d6183200ec01d008f0364002800d00420f746378207041a006200ec00501b200b400e8b67169e2bac1648108803b00b409a8005001a000c3158047003a307458b837b18410076006801d185205ec5634047808e08141438119006901a6005802d005e013c0048029006a007c1ee8169043207cc106828700de01aa026c01d01da003200ec01d001900160028391071a013406c82ff081a021a027c009005e01845b0404d801a00840028395071a00b40c0804d009e00bc0028395001600b401a81010085013e002839506ee) (ReplayFast.packedGroup 5 0xac0088a668057006c0188001001a00540608ac48037006c01683dd041a010c000800d0056010c000800d03262b2a00dc00100be0032003c007003500ee00380a68067001c0484031800e1662011c0070109005600385e28027001c0874001800e050c00080130046053c183843d08a22f44146807707f20052011c0070286010c2f9802303e607bc18384ef056a0cac04a4023800e008c019823f029e114403b800707f2146c21683e88047029400ec035001f0f741d8808f02d100060038011184a00740068001159a0de402a803100462ffc0078c2d00e20e6c01d400180223094616801d001a0124016839b000230ca01dcc67005900c600e800d185a29bc01d8030803b011400e8acc808b008c0228c2501ba2ffa022c04517fd007600e800a8093001c2f1803b14dd01162548bdb040a2b3433b8081185900a6017802880770cec01d8057159900ee01d88b1043200b402c8157186500ee1cd852f005900c60088c24804702245b8401d80a2014c01680a317b5001e00e8037000d00760038023006205145fd8bfd081200740088bf4806305145fb4023800e02245b48b6f081200445b3801d16d9001e06c8007004500ae0578190800f00ac017800700d20a7c006402b800e00ac5da803100b600ac5d0859f048a2eb40048215176d00c62ce802b802200c401d802b01122d02015c0310076001c02281f9177a14c406d8245005600a2022c03100b6028429a403b800e151402d8ba2805701ac04b4025848a01d2003c0070047008c2a2802f01b62e4a011c0890a55001e0038bad005e05d42cf8ba100462eda003c025000e010c231816d00590096017817500d217740128ba9057a2d2a012c02f051a323c5d3828d191e08d4301402380d608d200bc09d0059005603c806e8023008c1ff82c1001a077c00a85c500ca005c06d809b0f8a12540088321085602b420883c7004a07cc0158035010e00fc0194011802a0ffc2e2801701b61f1421e80110582077c011800d09c60f740f785d7050e024a00ac0110a660ffc00a4023802214cc1ff8023002b038c3c086a50f06036c00a4023802214cc1ff85c500ca005c06d87c5092a008c0b483dd0432286427184df0116140a011c02307fe171400b80db0f8a1254112802f002214cc2b28065006a061401d8083071a142c190808b09d201140f982eb091e140c10788bd188e29dc17b8b7e807710ac21683210a36138c11f81ed041e1b02011c3ff0b8a005c06d87c5087a0894017855700220b0401d84e307ba07b40f78035041e0a1c02480230d5a1ad462c861702ee0712024c02f006a08941ff81df010e0d5c2b480b50381))) (q (ReplayFast.packedGroup 4 0x1c0008005041201a4012825302fa000a00cc0370001001e0028001000e018400c802f006a05a41438219135a0f741aa80111812013c021807b18ba19045cf801f0602006c1cc83ab01520ccc0ad82c5080a00a4039822f01aa00e41e4401b8bd20c340584019800200bc01a8007043222c400280430142009c55f4007800200bc01a852f000200bc00380111801001e000802f006a001455d805500c230441818ba106020f740f98b5f06aa0c3c05e8019000e00a2007c2190162007c09580b8800b00040178021003a0044002800100d2022404f8b78800b0084018801b000211a40218089001e0012018c0bb0043008400080d3005b02d40004021802200040178c0300360004017803502d20a1c03d80331746298c104800700da2af200dc01b000200bc605808916f9006e000802f001e00d4010801b04120224015c03d149100860078001005e00d400580890eb5006e000802f001e00d4000803701122d0a00bc40501860cca006c0a903a5001654e830915e500060088017000200145fb4001802e3074000800d003600b402c8205158e0de401d401b802e006c5fb803f038d006e10383dc802f004400b8021003600040068c2100562fd421c804b03e60f741bd802c8057006c0088001001a081405b8ac4802f000400680170036) (q (ReplayFast.packedGroup 2 0x7c0008009043205a400689ad00360e6405482c50072005c009400d84320034007400b800e00640168089168d000e008800300320004003800516e62d0c0118a99041200aa001c019000e00140008003048a002c023802500b201546458afd154a06c400a81cf0131000e000800700061a0c0208a788007) (ReplayFast.packedGroup 0 0x500be000c00080070112019c57a4003800e000c00583010a5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20671 : (runProg 6 (evenMask 217) (s20671,get4 s20671 0) p20671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h57 h69 h74 h85 h89 h105 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u121 := (R u122 (R u113 (R u105 Z2927 105) 113) 122)
  have u58 := (R u122 Z2946 122)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u115 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117) u121 121)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have good : Claims4 f s20671 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5128,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R Z6562 u123 123),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u122 Z2176 122),(R Z7522 u99 99),(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3531⟩,⟨⟨(R Z296 u69 69),Z5374,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1456 96),(R Z6873 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2389 112),Z3794⟩,⟨⟨Z544,Z5849,Z544,Z544⟩,⟨(R u96 Z1655 96),(R Z7062 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u119 Z2833 119),Z4147⟩,⟨⟨Z740,(R Z6170 u74 74),Z740,Z740⟩,⟨(R u118 Z1953 118),(R (R (R Z7263 u74 74) u99 99) u123 123),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3318,Z4854⟩⟩,⟨⟨⟨Z141,Z5183,Z141,Z141⟩,⟨(R u32 Z1216 32),(R Z6670 u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2259 48),(R (R Z7591 u83 83) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3619⟩,⟨⟨Z332,Z5547,Z332,Z332⟩,⟨(R u32 Z1523 32),(R Z6919 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2434 112),Z3859⟩,⟨⟨Z591,Z5970,Z591,Z591⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7106 u83 83),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z3009,Z4235⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6242 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1999,(R Z7311 u99 99),Z1999,Z1999⟩,Z3351,Z4916⟩⟩,⟨⟨⟨Z184,Z5255,Z184,Z184⟩,⟨(R u25 Z1309 25),(R Z6746 u123 123),(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2305,(R (R Z7770 u99 99) u116 116),Z2305,Z2305⟩,Z3668⟩,⟨⟨Z377,Z5695,Z377,Z377⟩,⟨(R u32 Z1575 32),(R Z6957 u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2481 112),Z3878⟩,⟨⟨Z634,Z6042,Z634,Z634⟩,⟨Z1839,(R Z7178 u74 74),Z1839,Z1839⟩,Z3119,Z4627⟩,⟨⟨Z941,(R Z6316 u99 99),Z941,Z941⟩,⟨(R u48 Z2044 48),(R Z7397 u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3412,Z5001⟩⟩,⟨⟨⟨Z257,Z5305,Z257,Z257⟩,⟨(R (R Z1409 u89 89) u123 123),Z6796,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u48 Z2350 48),Z3733⟩,⟨⟨Z475,Z5746,Z475,Z475⟩,⟨(R u32 Z1632 32),(R Z7014 u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u118 Z2776 118),Z4027⟩,⟨⟨Z680,Z6112,Z680,Z680⟩,⟨Z1887,(R Z7207 u74 74),Z1887,Z1887⟩,(R u122 (R u118 Z3189 118) 122),Z4769⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R Z6410 u83 83),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R u105 Z2113 105),(R Z7447 u116 116),(R u105 Z2113 105),(R u105 Z2113 105)⟩,Z3452,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5138,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1129 85),(R Z6570 u99 99),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2209,Z7530,Z2209,Z2209⟩,Z3555⟩,⟨⟨Z302,Z5393,Z302,Z302⟩,⟨(R u25 Z1472 25),(R Z6888 u83 83),(R u25 Z1472 25),(R u25 Z1472 25)⟩,(R u48 Z2405 48),Z3826⟩,⟨⟨Z548,Z5868,Z548,Z548⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7073 u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2866 u54 54),Z4163⟩,⟨⟨Z761,(R (R Z6182 u74 74) u83 83),Z761,Z761⟩,⟨(R u118 Z1958 118),(R Z7271 u74 74),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3322,Z4863⟩⟩,⟨⟨⟨Z161,Z5189,Z161,Z161⟩,⟨(R u96 Z1229 96),(R Z6712 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z7599 u83 83) u99 99) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3639⟩,⟨⟨Z346,Z5603,Z346,Z346⟩,⟨(R u32 Z1533 32),(R Z6926 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2457 48),Z3864⟩,⟨⟨(R Z613 u74 74),Z5990,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1770,(R Z7135 u123 123),Z1770,Z1770⟩,Z3052,Z4375⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6262,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2007,Z7319,Z2007,Z2007⟩,Z3372,Z4926⟩⟩,⟨⟨⟨Z189,Z5263,Z189,Z189⟩,⟨(R u122 Z1351 122),(R (R Z6755 u74 74) u99 99),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u105 Z2326 105),(R (R Z7786 u99 99) u116 116),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3675⟩,⟨⟨Z383,Z5706,Z383,Z383⟩,⟨(R u96 Z1599 96),(R Z6963 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2485 112),Z3884⟩,⟨⟨(R Z644 u9 9),Z6062,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z7186 u74 74) u123 123),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R Z3130 u57 57),Z4663⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6341 u123 123),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2050 48),Z7403,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3424,Z5014⟩⟩,⟨⟨⟨Z267,Z5336,Z267,Z267⟩,⟨(R u32 Z1420 32),(R (R Z6809 u83 83) u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2360 48),Z3760⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5764,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1643 96),(R Z7037 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4059⟩,⟨⟨Z695,Z6130,Z695,Z695⟩,⟨Z1896,(R (R (R Z7218 u74 74) u83 83) u99 99),Z1896,Z1896⟩,(R Z3236 u55 55),Z4775⟩,⟨⟨(R u85 Z1070 85),(R Z6420 u83 83),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R Z7459 u99 99) u123 123),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,Z3462,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5144,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1177 85),(R (R Z6580 u99 99) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z7538 u99 99),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,Z3561⟩,⟨⟨Z310,Z5413,Z310,Z310⟩,⟨(R u85 Z1501 85),(R Z6895 u116 116),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u48 Z2410 48),Z3830⟩,⟨⟨Z561,Z5875,Z561,Z561⟩,⟨Z1723,Z7085,Z1723,Z1723⟩,(R u122 Z2985 122),Z4179⟩,⟨⟨Z772,(R Z6202 u74 74),Z772,Z772⟩,⟨(R u118 Z1967 118),Z7293,(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3326,Z4882⟩⟩,⟨⟨⟨Z173,Z5213,Z173,Z173⟩,⟨(R u96 Z1244 96),Z6723,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2279 112),(R Z7611 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3647⟩,⟨⟨(R Z350 u69 69),Z5669,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1547 96),(R Z6937 u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2473 112),Z3870⟩,⟨⟨Z618,(R Z6008 u116 116),Z618,Z618⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z7144 u99 99),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z3103 u116 116) u123 123),Z4419⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6288 u123 123),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z2019 119),(R Z7331 u83 83),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3380,Z4940⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5267,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u25 Z1374 25),(R Z6763 u74 74),(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u105 Z2332 105),(R Z7817 u123 123),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3682⟩,⟨⟨Z403,Z5720,Z403,Z403⟩,⟨(R u96 Z1603 96),Z6993,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2646,Z3983⟩,⟨⟨(R Z666 u69 69),(R Z6078 u116 116),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z7192 u74 74),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R (R Z3153 u117 117) u121 121),Z4745⟩,⟨⟨Z993,Z6346,Z993,Z993⟩,⟨(R u112 Z2065 112),(R Z7413 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3433,Z5058⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5357,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1431 32),(R Z6839 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2364 48),Z3764⟩,⟨⟨Z522,Z5785,Z522,Z522⟩,⟨(R u96 Z1647 96),(R Z7045 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u119 (R u115 Z2819 115) 119),Z4079⟩,⟨⟨(R Z719 u74 74),Z6138,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z7226 u74 74) u83 83),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R u48 (R u32 Z3280 32) 48),Z4816⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z6446 u83 83),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2157 u41 41) u58 58),(R Z7478 u116 116),(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,Z3495,Z5091⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5152,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u119 (R u85 Z1190 85) 119),(R Z6608 u116 116),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2248 48),(R Z7556 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3615⟩,⟨⟨Z320,Z5483,Z320,Z320⟩,⟨(R Z1515 u89 89),(R (R Z6908 u74 74) u99 99),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2430 112),Z3854⟩,⟨⟨Z565,Z5954,Z565,Z565⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7098 u83 83) u99 99),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4211⟩,⟨⟨Z777,Z6234,Z777,Z777⟩,⟨Z1977,(R Z7301 u116 116),Z1977,Z1977⟩,Z3333,Z4910⟩⟩,⟨⟨⟨Z178,Z5237,Z178,Z178⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z6738,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2287 112),(R (R Z7735 u99 99) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3654⟩,⟨⟨Z357,Z5684,Z357,Z357⟩,⟨(R u96 Z1559 96),Z6949,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2477 112),Z3874⟩,⟨⟨Z627,Z6030,Z627,Z627⟩,⟨Z1821,(R Z7162 u116 116),Z1821,Z1821⟩,Z3109,Z4559⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6300 u83 83),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u48 Z2032 48),(R Z7371 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3394,Z4981⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5287,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1380,(R Z6780 u83 83),Z1380,Z1380⟩,(R u105 Z2339 105),Z3710⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z5733,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u96 Z1607 96),(R (R Z7003 u99 99) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2652 u50 50) u51 51),Z4011⟩,⟨⟨Z676,(R Z6102 u74 74),Z676,Z676⟩,⟨Z1874,(R (R Z7200 u74 74) u123 123),Z1874,Z1874⟩,(R (R Z3179 u54 54) u58 58),Z4757⟩,⟨⟨Z1027,(R Z6366 u99 99),Z1027,Z1027⟩,⟨(R u112 Z2073 112),(R (R Z7421 u83 83) u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3445,Z5063⟩⟩,⟨⟨⟨Z292,Z5363,Z292,Z292⟩,⟨(R u96 Z1446 96),(R (R Z6854 u99 99) u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2378 112),Z3771⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5831,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1651 96),(R Z7055 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 Z2823 119),Z4103⟩,⟨⟨Z724,(R Z6162 u123 123),Z724,Z724⟩,⟨Z1931,(R (R Z7255 u74 74) u123 123),Z1931,Z1931⟩,(R u112 (R u96 Z3306 96) 112),Z4843⟩,⟨⟨(R (R Z1120 u21 21) u54 54),(R Z6535 u99 99),(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u122 (R u105 Z2165 105) 122),(R Z7493 u83 83),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,Z3503,Z5110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5129,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u85 Z1126 85),(R Z6564 u123 123),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u122 Z2179 122),Z7523,(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3533⟩,⟨⟨(R Z297 u69 69),Z5375,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1457 96),(R Z6883 u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2390 112),Z3799⟩,⟨⟨Z545,Z5859,Z545,Z545⟩,⟨(R u96 Z1656 96),Z7068,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u119 (R Z2837 u117 117) 119),Z4151⟩,⟨⟨Z745,(R Z6174 u74 74),Z745,Z745⟩,⟨Z1955,(R (R Z7264 u74 74) u99 99),Z1955,Z1955⟩,Z3319,Z4860⟩⟩,⟨⟨⟨Z158,Z5184,Z158,Z158⟩,⟨(R u32 Z1218 32),(R Z6671 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2260 48),(R (R Z7595 u83 83) u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3620⟩,⟨⟨Z333,Z5548,Z333,Z333⟩,⟨(R u32 Z1530 32),Z6922,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2436 112),Z3860⟩,⟨⟨Z599,Z5972,Z599,Z599⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7128 u99 99),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z3018,Z4239⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6244 u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z2000 u55 55),Z7312,(R Z2000 u55 55),(R Z2000 u55 55)⟩,Z3352,Z4921⟩⟩,⟨⟨⟨Z185,Z5258,Z185,Z185⟩,⟨(R u25 Z1312 25),(R Z6750 u74 74),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2309,(R (R Z7774 u99 99) u123 123),Z2309,Z2309⟩,Z3670⟩,⟨⟨Z378,Z5697,Z378,Z378⟩,⟨(R u32 Z1576 32),Z6958,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2482 112),Z3879⟩,⟨⟨(R Z639 u9 9),Z6046,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1840,(R (R Z7179 u74 74) u99 99),Z1840,Z1840⟩,Z3120,Z4635⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6318,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u48 Z2045 48),(R Z7398 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3413,Z5002⟩⟩,⟨⟨⟨Z261,Z5306,Z261,Z261⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z6798,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,(R u48 Z2351 48),Z3756⟩,⟨⟨Z478,Z5747,Z478,Z478⟩,⟨(R u32 Z1633 32),Z7015,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u118 Z2780 118),Z4031⟩,⟨⟨Z692,Z6114,Z692,Z692⟩,⟨Z1892,(R (R Z7209 u74 74) u116 116),Z1892,Z1892⟩,(R u122 (R u118 Z3201 118) 122),Z4772⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R (R Z6414 u83 83) u99 99),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R u105 Z2116 105),(R Z7451 u123 123),(R u105 Z2116 105),(R u105 Z2116 105)⟩,Z3454,Z5068⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z5139,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R Z6571 u99 99),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R Z2211 u41 41),(R Z7531 u99 99),(R Z2211 u41 41),(R Z2211 u41 41)⟩,Z3557⟩,⟨⟨Z303,Z5394,Z303,Z303⟩,⟨Z1482,Z6891,Z1482,Z1482⟩,(R u48 Z2406 48),Z3827⟩,⟨⟨Z556,Z5869,Z556,Z556⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7076 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u119 (R u118 Z2869 118) 119),Z4167⟩,⟨⟨Z765,(R (R Z6184 u74 74) u83 83),Z765,Z765⟩,⟨(R u118 Z1960 118),(R (R (R Z7281 u74 74) u116 116) u123 123),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3323,Z4865⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5198,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),(R Z6718 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z7603 u83 83) u99 99) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3641⟩,⟨⟨(R Z347 u69 69),Z5649,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1534 32),Z6932,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2462 48),Z3866⟩,⟨⟨(R Z614 u74 74),(R Z5994 u99 99),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1786 u51 51),Z7136,(R Z1786 u51 51),(R Z1786 u51 51)⟩,(R Z3075 u58 58),Z4391⟩,⟨⟨Z883,(R Z6270 u116 116),Z883,Z883⟩,⟨(R u119 Z2013 119),(R Z7322 u83 83),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3375,Z4927⟩⟩,⟨⟨⟨Z191,Z5264,Z191,Z191⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6756 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u105 Z2327 105),(R (R Z7796 u99 99) u123 123),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3677⟩,⟨⟨Z385,Z5707,Z385,Z385⟩,⟨(R u96 Z1600 96),(R (R Z6965 u83 83) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2487 112),Z3885⟩,⟨⟨Z654,Z6064,Z654,Z654⟩,⟨(R Z1866 u99 99),(R Z7187 u74 74),(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z3141,Z4738⟩,⟨⟨Z989,(R Z6342 u123 123),Z989,Z989⟩,⟨(R u112 Z2058 112),(R Z7405 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3427,Z5015⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5337,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1424 32),(R Z6810 u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2361 48),Z3761⟩,⟨⟨Z512,Z5765,Z512,Z512⟩,⟨(R u96 Z1644 96),(R (R Z7040 u74 74) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 (R Z2784 u117 117) 118),Z4063⟩,⟨⟨Z697,Z6132,Z697,Z697⟩,⟨Z1897,(R (R Z7219 u74 74) u83 83),Z1897,Z1897⟩,(R Z3260 u123 123),Z4778⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z6428 u83 83) u116 116),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R Z7462 u116 116),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,Z3488,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5145,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R (R Z6594 u99 99) u123 123),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2242,(R Z7540 u116 116),Z2242,Z2242⟩,Z3579⟩,⟨⟨Z314,Z5414,Z314,Z314⟩,⟨(R u85 Z1506 85),(R Z6899 u123 123),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u48 Z2411 48),Z3831⟩,⟨⟨Z562,Z5879,Z562,Z562⟩,⟨(R Z1734 u2 2),Z7087,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u122 Z2988 122),Z4187⟩,⟨⟨Z773,(R (R Z6212 u74 74) u116 116),Z773,Z773⟩,⟨Z1968,(R Z7294 u83 83),Z1968,Z1968⟩,Z3327,Z4900⟩⟩,⟨⟨⟨Z174,Z5217,Z174,Z174⟩,⟨(R u96 Z1247 96),(R Z6725 u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2281 112),(R (R Z7622 u83 83) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3649⟩,⟨⟨(R Z352 u69 69),Z5671,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1548 96),(R Z6940 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2474 112),Z3871⟩,⟨⟨Z620,(R Z6022 u123 123),Z620,Z620⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7146 u116 116),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z3105,Z4431⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6290,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z2023 119),(R Z7353 u99 99),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3384,Z4942⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5269,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u25 Z1375 25),(R Z6770 u99 99),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u105 Z2333 105),(R (R Z7842 u116 116) u123 123),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3683⟩,⟨⟨Z404,Z5727,Z404,Z404⟩,⟨(R u96 Z1604 96),(R Z6999 u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2647,Z3987⟩,⟨⟨(R Z668 u69 69),(R Z6080 u116 116),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1870 u116 116),(R (R Z7193 u74 74) u99 99),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R Z3155 u117 117),Z4751⟩,⟨⟨Z996,(R Z6350 u83 83),Z996,Z996⟩,⟨(R u112 Z2067 112),(R (R Z7414 u83 83) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3434,Z5059⟩⟩,⟨⟨⟨Z285,Z5359,Z285,Z285⟩,⟨(R u32 Z1432 32),(R Z6842 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2375 112),Z3765⟩,⟨⟨Z531,Z5787,Z531,Z531⟩,⟨(R u96 Z1648 96),(R (R Z7047 u74 74) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u119 (R u115 Z2820 115) 119),Z4083⟩,⟨⟨(R Z720 u74 74),Z6140,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7248 u74 74) u99 99),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u48 (R u32 Z3283 32) 48),Z4828⟩,⟨⟨Z1095,(R Z6448 u83 83),Z1095,Z1095⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z7488 u123 123),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,Z3496,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5160,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u119 Z1194 119),(R Z6622 u123 123),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2253 48),(R Z7566 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3616⟩,⟨⟨(R Z322 u3 3),Z5505,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1520 32),(R Z6909 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2431 112),Z3855⟩,⟨⟨Z567,Z5958,Z567,Z567⟩,⟨Z1749,(R Z7099 u83 83),Z1749,Z1749⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4215⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6236,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1990,(R Z7305 u123 123),Z1990,Z1990⟩,Z3335,Z4911⟩⟩,⟨⟨⟨Z180,Z5250,Z180,Z180⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R Z6739 u99 99),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2292,(R (R Z7739 u99 99) u123 123),Z2292,Z2292⟩,Z3660⟩,⟨⟨Z366,Z5687,Z366,Z366⟩,⟨(R u96 Z1561 96),(R Z6950 u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2478 112),Z3875⟩,⟨⟨Z628,(R Z6034 u74 74),Z628,Z628⟩,⟨Z1822,(R Z7172 u123 123),Z1822,Z1822⟩,Z3113,Z4563⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6310,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u48 Z2035 48),(R Z7375 u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3395,Z4992⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5293,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1385,Z6785,Z1385,Z1385⟩,(R u105 Z2340 105),Z3715⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z5743,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1608 96),(R (R Z7007 u99 99) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u49 Z2698 49),Z4015⟩,⟨⟨Z677,Z6106,Z677,Z677⟩,⟨Z1875,(R Z7201 u74 74),Z1875,Z1875⟩,(R (R Z3180 u54 54) u58 58),Z4758⟩,⟨⟨Z1029,Z6370,Z1029,Z1029⟩,⟨(R u112 Z2074 112),(R Z7422 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3446,Z5064⟩⟩,⟨⟨⟨Z293,Z5368,Z293,Z293⟩,⟨(R u96 Z1450 96),(R Z6857 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2385 112),Z3773⟩,⟨⟨Z539,Z5832,Z539,Z539⟩,⟨(R u96 Z1652 96),Z7058,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u119 (R u115 Z2830 115) 119),Z4107⟩,⟨⟨Z735,(R Z6164 u123 123),Z735,Z735⟩,⟨(R Z1945 u54 54),(R Z7256 u74 74),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u112 (R u96 Z3309 96) 112),Z4846⟩,⟨⟨(R Z1121 u54 54),Z6538,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u105 Z2167 105),(R (R Z7495 u83 83) u116 116),(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3505,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5133,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1127 85),Z6566,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2189,(R Z7525 u116 116),Z2189,Z2189⟩,Z3534⟩,⟨⟨(R Z298 u69 69),Z5377,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1458 96),Z6886,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2403 48),Z3800⟩,⟨⟨Z546,Z5863,Z546,Z546⟩,⟨(R u96 Z1657 96),(R Z7069 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2864 u54 54) u55 55),Z4155⟩,⟨⟨Z746,(R Z6178 u74 74),Z746,Z746⟩,⟨(R u118 Z1956 118),(R (R Z7266 u74 74) u116 116),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3320,Z4861⟩⟩,⟨⟨⟨Z159,Z5185,Z159,Z159⟩,⟨(R u32 Z1219 32),(R Z6672 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2261 48),(R Z7596 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3632⟩,⟨⟨Z336,Z5565,Z336,Z336⟩,⟨(R u32 Z1531 32),(R Z6923 u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2437 112),Z3861⟩,⟨⟨Z600,Z5974,Z600,Z600⟩,⟨(R (R Z1762 u97 97) u114 114),Z7129,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R (R Z3021 u51 51) u57 57),Z4243⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6254,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2003 u55 55),(R Z7314 u116 116),(R Z2003 u55 55),(R Z2003 u55 55)⟩,Z3357,Z4924⟩⟩,⟨⟨⟨Z187,Z5259,Z187,Z187⟩,⟨(R u25 Z1315 25),(R (R Z6751 u74 74) u83 83),(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2315,(R Z7775 u99 99),Z2315,Z2315⟩,Z3671⟩,⟨⟨Z379,Z5702,Z379,Z379⟩,⟨(R u32 Z1578 32),(R Z6961 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2483 112),Z3880⟩,⟨⟨(R Z640 u9 9),Z6048,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1857,(R Z7180 u74 74),Z1857,Z1857⟩,Z3121,Z4639⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6326 u116 116),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2047 48),Z7401,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3417,Z5004⟩⟩,⟨⟨⟨Z262,Z5309,Z262,Z262⟩,⟨(R (R Z1411 u83 83) u123 123),Z6805,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,(R u48 Z2352 48),Z3758⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5749,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1636 32),(R (R Z7025 u116 116) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4051⟩,⟨⟨Z693,(R Z6118 u83 83),Z693,Z693⟩,⟨Z1893,(R Z7214 u74 74),Z1893,Z1893⟩,(R u122 (R u118 Z3202 118) 122),Z4773⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R (R Z6416 u83 83) u99 99),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u105 Z2122 105),(R Z7453 u99 99),(R u105 Z2122 105),(R u105 Z2122 105)⟩,Z3455,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5141,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z6572 u99 99),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u105 Z2219 105),(R (R Z7533 u99 99) u116 116),(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3559⟩,⟨⟨Z308,Z5408,Z308,Z308⟩,⟨(R u25 Z1485 25),(R Z6892 u99 99),(R u25 Z1485 25),(R u25 Z1485 25)⟩,(R u48 Z2408 48),Z3828⟩,⟨⟨Z559,Z5870,Z559,Z559⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7080 u123 123),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u119 (R u118 Z2870 118) 119),Z4171⟩,⟨⟨Z767,(R Z6194 u74 74),Z767,Z767⟩,⟨(R u118 Z1962 118),(R (R Z7282 u74 74) u116 116),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3324,Z4866⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5203,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z6721,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2274 112),(R (R Z7604 u83 83) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3642⟩,⟨⟨(R Z348 u69 69),Z5664,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1535 32),(R Z6933 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2465 48),Z3867⟩,⟨⟨Z616,Z5998,Z616,Z616⟩,⟨(R Z1787 u3 3),(R Z7137 u99 99),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z3077,Z4399⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6272 u116 116),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u119 Z2017 119),(R (R Z7323 u83 83) u99 99),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3376,Z4931⟩⟩,⟨⟨⟨Z192,Z5265,Z192,Z192⟩,⟨Z1360,(R (R Z6758 u74 74) u116 116),Z1360,Z1360⟩,⟨(R u105 Z2328 105),(R (R Z7806 u116 116) u123 123),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3679⟩,⟨⟨Z386,Z5713,Z386,Z386⟩,⟨(R u96 Z1601 96),(R Z6970 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3975⟩,⟨⟨Z660,(R Z6066 u99 99),Z660,Z660⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z7188 u74 74),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,Z3147,Z4741⟩,⟨⟨Z990,(R Z6343 u123 123),Z990,Z990⟩,⟨(R u112 Z2061 112),(R Z7409 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3428,Z5035⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5342,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1425 32),(R (R Z6812 u83 83) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2362 48),Z3762⟩,⟨⟨Z518,Z5779,Z518,Z518⟩,⟨(R u96 Z1645 96),(R Z7043 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4067⟩,⟨⟨Z706,(R Z6134 u99 99),Z706,Z706⟩,⟨Z1899,(R (R (R Z7221 u74 74) u83 83) u116 116),Z1899,Z1899⟩,Z3264,Z4779⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z6442 u83 83) u123 123),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z7466 u123 123),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,Z3489,Z5078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5146,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1188 85),(R (R Z6596 u99 99) u123 123),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2243 48),(R Z7544 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3613⟩,⟨⟨Z315,Z5416,Z315,Z315⟩,⟨(R u85 Z1507 85),(R (R Z6904 u74 74) u83 83),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2428 112),Z3832⟩,⟨⟨Z563,Z5895,Z563,Z563⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z7093 u123 123),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R u122 Z2991 122),Z4199⟩,⟨⟨Z774,(R (R Z6226 u74 74) u123 123),Z774,Z774⟩,⟨(R u118 Z1969 118),(R Z7298 u99 99),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3328,Z4904⟩⟩,⟨⟨⟨Z175,Z5225,Z175,Z175⟩,⟨(R u25 Z1255 25),Z6730,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2285 112),(R (R Z7632 u83 83) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3651⟩,⟨⟨Z353,Z5681,Z353,Z353⟩,⟨(R u96 Z1549 96),(R Z6944 u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2475 112),Z3872⟩,⟨⟨Z621,(R Z6024 u123 123),Z621,Z621⟩,⟨Z1818,(R Z7150 u123 123),Z1818,Z1818⟩,Z3107,Z4511⟩,⟨⟨Z920,Z6294,Z920,Z920⟩,⟨(R Z2025 u99 99),(R Z7362 u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3385,Z4946⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5272,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u25 Z1376 25),Z6778,(R u25 Z1376 25),(R u25 Z1376 25)⟩,(R u105 Z2334 105),Z3688⟩,⟨⟨Z405,Z5728,Z405,Z405⟩,⟨(R u96 Z1605 96),Z7000,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2648,Z3995⟩,⟨⟨(R Z669 u69 69),(R Z6094 u123 123),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1871,(R Z7194 u74 74),Z1871,Z1871⟩,(R (R Z3156 u117 117) u121 121),Z4755⟩,⟨⟨Z999,Z6361,Z999,Z999⟩,⟨(R u112 Z2070 112),(R Z7415 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3437,Z5060⟩⟩,⟨⟨⟨Z289,Z5360,Z289,Z289⟩,⟨(R u96 Z1444 96),(R Z6848 u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2376 112),Z3767⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5791,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1649 96),(R (R Z7051 u74 74) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u119 Z2821 119),Z4087⟩,⟨⟨Z721,(R Z6146 u116 116),Z721,Z721⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7249 u74 74),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R u48 (R u32 Z3284 32) 48),Z4831⟩,⟨⟨(R Z1116 u21 21),(R Z6533 u99 99),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2162 u58 58),(R Z7491 u83 83),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3498,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5167,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1209 32),(R Z6624 u123 123),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2254 48),(R (R Z7588 u83 83) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3617⟩,⟨⟨(R Z323 u3 3),Z5534,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1521 32),(R (R Z6911 u74 74) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2432 112),Z3856⟩,⟨⟨Z588,(R Z5962 u74 74),Z588,Z588⟩,⟨Z1751,(R (R Z7101 u83 83) u116 116),Z1751,Z1751⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4223⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6238,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1992,(R Z7307 u83 83),Z1992,Z1992⟩,Z3337,Z4912⟩⟩,⟨⟨⟨Z181,Z5252,Z181,Z181⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z6740,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2295,(R Z7740 u99 99),Z2295,Z2295⟩,Z3663⟩,⟨⟨Z372,Z5692,Z372,Z372⟩,⟨(R u32 Z1573 32),Z6951,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2479 112),Z3876⟩,⟨⟨Z632,(R Z6036 u74 74),Z632,Z632⟩,⟨Z1828,(R Z7173 u74 74),Z1828,Z1828⟩,Z3114,Z4567⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6312,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u48 Z2039 48),Z7376,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3397,Z4994⟩⟩,⟨⟨⟨Z247,Z5303,Z247,Z247⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6791 u123 123),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,Z2345,Z3716⟩,⟨⟨Z471,Z5744,Z471,Z471⟩,⟨(R u32 Z1628 32),(R Z7008 u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u118 Z2774 118),Z4019⟩,⟨⟨Z678,Z6108,Z678,Z678⟩,⟨Z1879,(R (R Z7202 u74 74) u83 83),Z1879,Z1879⟩,(R Z3182 u54 54),Z4761⟩,⟨⟨(R Z1036 u83 83),(R Z6380 u116 116),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u112 Z2076 112),(R Z7444 u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3447,Z5065⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5369,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1451 96),(R Z6861 u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2387 112),Z3774⟩,⟨⟨Z541,Z5834,Z541,Z541⟩,⟨(R u96 Z1653 96),(R Z7059 u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 (R u115 Z2831 115) 119),Z4123⟩,⟨⟨Z737,Z6166,Z737,Z737⟩,⟨(R Z1948 u54 54),(R (R Z7257 u74 74) u99 99),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u112 (R u96 Z3310 96) 112),Z4848⟩,⟨⟨(R u85 Z1122 85),(R Z6546 u116 116),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u122 (R u105 Z2168 105) 122),(R (R Z7499 u83 83) u123 123),(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,Z3506,Z5117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5137,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z6569 u99 99),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2206,(R Z7529 u123 123),Z2206,Z2206⟩,Z3553⟩,⟨⟨Z300,Z5381,Z300,Z300⟩,⟨Z1466,Z6887,Z1466,Z1466⟩,(R u48 Z2404 48),Z3823⟩,⟨⟨Z547,Z5865,Z547,Z547⟩,⟨(R u96 Z1658 96),Z7072,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2865 u55 55),Z4159⟩,⟨⟨Z748,(R Z6180 u74 74),Z748,Z748⟩,⟨Z1957,(R (R Z7270 u74 74) u123 123),Z1957,Z1957⟩,Z3321,Z4862⟩⟩,⟨⟨⟨Z160,Z5186,Z160,Z160⟩,⟨(R u32 Z1221 32),(R Z6710 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2266,(R (R Z7597 u83 83) u99 99),Z2266,Z2266⟩,Z3633⟩,⟨⟨Z343,Z5581,Z343,Z343⟩,⟨(R u32 Z1532 32),Z6924,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2456 48),Z3863⟩,⟨⟨Z601,(R Z5978 u83 83),Z601,Z601⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7131 u116 116),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R Z3023 u51 51) u57 57),Z4331⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6258 u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u119 Z2006 119),(R Z7318 u123 123),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3359,Z4925⟩⟩,⟨⟨⟨Z188,Z5261,Z188,Z188⟩,⟨(R u122 Z1348 122),(R Z6754 u74 74),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R Z2317 u41 41),(R (R (R Z7785 u99 99) u116 116) u123 123),(R Z2317 u41 41),(R Z2317 u41 41)⟩,Z3672⟩,⟨⟨Z380,Z5704,Z380,Z380⟩,⟨(R u32 Z1582 32),(R (R Z6962 u83 83) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2484 112),Z3881⟩,⟨⟨(R Z643 u9 9),(R Z6050 u83 83),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1859,(R (R Z7182 u74 74) u116 116),Z1859,Z1859⟩,Z3125,Z4659⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6328 u116 116),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2048 48),(R Z7402 u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3420,Z5007⟩⟩,⟨⟨⟨Z263,Z5330,Z263,Z263⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R Z6808 u83 83),(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,(R u48 Z2359 48),Z3759⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5752,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1642 32),(R Z7036 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4055⟩,⟨⟨Z694,(R Z6120 u83 83),Z694,Z694⟩,⟨Z1894,(R (R Z7217 u74 74) u83 83),Z1894,Z1894⟩,(R Z3235 u55 55),Z4774⟩,⟨⟨(R Z1041 u116 116),(R Z6418 u83 83),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z7455 u99 99) u116 116),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,Z3460,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5143,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R (R Z6578 u99 99) u116 116),Z1148,Z1148⟩,⟨(R u105 Z2228 105),(R (R Z7537 u99 99) u123 123),(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3560⟩,⟨⟨Z309,Z5409,Z309,Z309⟩,⟨(R u85 Z1500 85),Z6893,(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u48 Z2409 48),Z3829⟩,⟨⟨Z560,Z5871,Z560,Z560⟩,⟨Z1712,(R Z7082 u83 83),Z1712,Z1712⟩,(R u122 Z2984 122),Z4175⟩,⟨⟨Z771,(R (R Z6198 u74 74) u99 99),Z771,Z771⟩,⟨Z1963,(R (R Z7292 u74 74) u123 123),Z1963,Z1963⟩,Z3325,Z4878⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5211,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),(R Z6722 u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2275 112),(R (R Z7606 u83 83) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3644⟩,⟨⟨(R Z349 u69 69),Z5668,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1546 96),Z6936,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2471 48),Z3868⟩,⟨⟨(R Z617 u74 74),(R Z6006 u116 116),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7139 u99 99) u116 116),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R Z3078 u58 58),Z4403⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6286 u123 123),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2018,(R Z7324 u83 83),Z2018,Z2018⟩,Z3378,Z4932⟩⟩,⟨⟨⟨Z193,Z5266,Z193,Z193⟩,⟨(R u25 Z1371 25),(R (R Z6762 u74 74) u123 123),(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2330,(R Z7807 u116 116),Z2330,Z2330⟩,Z3680⟩,⟨⟨Z400,Z5714,Z400,Z400⟩,⟨(R u96 Z1602 96),(R Z6992 u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2645,Z3979⟩,⟨⟨(R Z665 u69 69),Z6070,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z7189 u74 74) u83 83),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R (R Z3152 u117 117) u121 121),Z4744⟩,⟨⟨Z992,(R Z6344 u123 123),Z992,Z992⟩,⟨(R u112 Z2064 112),Z7410,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3430,Z5053⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5353,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1430 32),(R Z6817 u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2363 48),Z3763⟩,⟨⟨Z519,Z5784,Z519,Z519⟩,⟨(R u96 Z1646 96),(R (R Z7044 u74 74) u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u119 (R u115 Z2818 115) 119),Z4075⟩,⟨⟨(R Z718 u74 74),(R Z6136 u99 99),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z7225 u74 74) u83 83) u123 123),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u48 (R u32 Z3274 32) 48),Z4789⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z6444 u83 83) u123 123),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2136,(R (R Z7477 u116 116) u123 123),Z2136,Z2136⟩,Z3493,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5147,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z6598 u99 99),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2247 48),(R (R Z7555 u116 116) u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3614⟩,⟨⟨Z316,Z5459,Z316,Z316⟩,⟨(R u85 Z1512 85),(R Z6907 u74 74),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2429 112),Z3852⟩,⟨⟨Z564,Z5951,Z564,Z564⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z7097 u83 83),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4207⟩,⟨⟨Z775,(R Z6230 u74 74),Z775,Z775⟩,⟨Z1972,Z7299,Z1972,Z1972⟩,Z3331,Z4909⟩⟩,⟨⟨⟨Z177,Z5230,Z177,Z177⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R Z6735 u83 83),(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u112 Z2286 112),(R Z7733 u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3652⟩,⟨⟨Z354,Z5683,Z354,Z354⟩,⟨(R u96 Z1556 96),(R Z6946 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2476 112),Z3873⟩,⟨⟨Z622,Z6026,Z622,Z622⟩,⟨Z1819,(R (R Z7161 u116 116) u123 123),Z1819,Z1819⟩,Z3108,Z4519⟩,⟨⟨Z923,(R Z6298 u83 83),Z923,Z923⟩,⟨Z2030,(R Z7369 u99 99),Z2030,Z2030⟩,Z3393,Z4969⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5280,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1377,Z6779,Z1377,Z1377⟩,(R u105 Z2338 105),Z3708⟩,⟨⟨(R u65 Z443 65),Z5729,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1606 96),(R Z7001 u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2651 u50 50) u51 51),Z4007⟩,⟨⟨(R Z670 u69 69),Z6098,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1873,(R (R Z7196 u74 74) u116 116),Z1873,Z1873⟩,Z3158,Z4756⟩,⟨⟨Z1005,Z6362,Z1005,Z1005⟩,⟨(R u112 Z2071 112),(R (R Z7417 u83 83) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3439,Z5062⟩⟩,⟨⟨⟨Z290,Z5362,Z290,Z290⟩,⟨(R u96 Z1445 96),(R (R Z6850 u99 99) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2377 112),Z3769⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5830,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1650 96),(R Z7052 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 Z2822 119),Z4091⟩,⟨⟨(R Z723 u74 74),(R Z6148 u116 116),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1924,(R (R Z7251 u74 74) u116 116),Z1924,Z1924⟩,(R u112 (R u96 Z3300 96) 112),Z4839⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R Z6534 u99 99),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u105 Z2164 105),(R (R Z7492 u83 83) u99 99),(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3500,Z5105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5173,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1215 32),(R (R Z6668 u116 116) u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2255 48),(R Z7589 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3618⟩,⟨⟨(R Z326 u3 3),Z5543,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1522 32),(R Z6916 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2433 112),Z3857⟩,⟨⟨Z590,Z5966,Z590,Z590⟩,⟨Z1756,(R (R Z7105 u83 83) u123 123),Z1756,Z1756⟩,Z3005,Z4231⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6240,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1998 u55 55),Z7310,(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z3339,Z4915⟩⟩,⟨⟨⟨Z182,Z5253,Z182,Z182⟩,⟨Z1307,(R Z6742 u116 116),Z1307,Z1307⟩,⟨Z2303,(R Z7746 u123 123),Z2303,Z2303⟩,Z3665⟩,⟨⟨Z374,Z5694,Z374,Z374⟩,⟨(R u32 Z1574 32),(R Z6953 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2480 112),Z3877⟩,⟨⟨Z633,Z6038,Z633,Z633⟩,⟨Z1834,(R (R Z7175 u74 74) u83 83),Z1834,Z1834⟩,Z3115,Z4575⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6314 u99 99),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u48 Z2041 48),(R (R Z7386 u116 116) u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3399,Z4996⟩⟩,⟨⟨⟨Z249,Z5304,Z249,Z249⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z6793 u83 83),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,(R u48 Z2349 48),Z3726⟩,⟨⟨Z472,Z5745,Z472,Z472⟩,⟨(R u32 Z1629 32),(R Z7010 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u118 Z2775 118),Z4023⟩,⟨⟨Z679,Z6110,Z679,Z679⟩,⟨Z1881,(R (R Z7206 u74 74) u99 99),Z1881,Z1881⟩,(R (R Z3184 u54 54) u58 58),Z4763⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z6398,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u105 Z2110 105),Z7445,(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3451,Z5066⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5370,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1452 96),(R (R Z6872 u116 116) u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2388 112),Z3793⟩,⟨⟨Z542,Z5836,Z542,Z542⟩,⟨(R u96 Z1654 96),Z7060,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 (R u115 Z2832 115) 119),Z4135⟩,⟨⟨Z739,Z6168,Z739,Z739⟩,⟨(R Z1950 u54 54),(R (R (R Z7259 u74 74) u99 99) u116 116),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3317,Z4851⟩,⟨⟨(R u85 Z1124 85),(R Z6548 u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u122 (R u105 Z2170 105) 122),(R Z7500 u83 83),(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,Z3528,Z5122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20671 ok20671)
