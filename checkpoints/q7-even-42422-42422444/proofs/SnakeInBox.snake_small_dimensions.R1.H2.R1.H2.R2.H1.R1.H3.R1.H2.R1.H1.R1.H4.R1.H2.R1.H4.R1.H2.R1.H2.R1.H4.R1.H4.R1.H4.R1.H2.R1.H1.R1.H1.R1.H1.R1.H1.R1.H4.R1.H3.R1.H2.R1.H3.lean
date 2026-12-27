import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s26550 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 981868287690825752) (lf 2113602) (lf 2113602)) (node (lf 3288719377) (lf 9372062984415078187066) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 8560235090792355086362) (lf 14027432081) (lf 14027432081)) (lf 113643749955257345633878072)) (node (node (lf 1207006484530167821) (lf 1144024264971190339) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825655833) (lf 1157515273717448718) (lf 3825655833) (lf 3825655833)) (lf 135804116066455) (lf 3350935)) (node (node (lf 47832447000599) (lf 9371846795140289593372) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564849) (lf 945863679390810145) (lf 1564849) (lf 1564849)) (lf 6241755165) (lf 3309875)) (node (node (lf 160532187643941) (lf 7600959373956556062766) (lf 160532187643941) (lf 160532187643941)) (node (lf 1663051) (lf 9076707888363561631756) (lf 1663051) (lf 1663051)) (lf 16712016041) (lf 3342703))) (node (node (node (lf 11208302727) (lf 1116978477548462108) (lf 11208302727) (lf 11208302727)) (node (lf 16174686353) (lf 9150548944137946316878) (lf 16174686353) (lf 16174686353)) (node (lf 119861130453138) (lf 7748524314949199642662) (lf 119861130453138) (lf 119861130453138)) (lf 1702429936633724986)) (node (node (lf 7527046286980775231620) (lf 1144050653250650179) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1531963) (lf 141302814277652) (lf 1531963) (lf 1531963)) (lf 103972048106303450790821912) (lf 3440913)) (node (node (lf 48929945346069) (lf 8043564134837543878696) (lf 48929945346069) (lf 48929945346069)) (node (lf 1459212463857246274) (lf 945866981079924810) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 6376054863) (lf 3375433)) (node (node (lf 11745435815) (lf 9298122879135705120814) (lf 11745435815) (lf 11745435815)) (node (lf 14027432139) (lf 8560199055398266290190) (lf 14027432139) (lf 14027432139)) (lf 8523751471) (lf 3375481))) (node (node (node (lf 1188989886728962057) (lf 810743594935025710) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 64324987297813) (lf 9372081014206750490710) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 9002902928456405270596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980599029)) (node (node (lf 13892706439) (lf 9372026932528314974224) (lf 13892706439) (lf 13892706439)) (node (lf 8389107765) (lf 1157536165243994138) (lf 8389107765) (lf 8389107765)) (lf 52232909840411) (lf 3490073)) (node (node (lf 14698111123) (lf 8855364989270316662824) (lf 14698111123) (lf 14698111123)) (node (lf 113812943986823) (lf 738665108095533064) (lf 113812943986823) (lf 113812943986823)) (lf 106390194915959185433296928) (lf 3195219)) (node (node (lf 6789194545579406164104) (lf 9371783759039157452854) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302214671) (lf 945866977925742612) (lf 5302214671) (lf 5302214671)) (lf 1675407239156768852) (lf 3441021))) (node (node (node (lf 7379454317793297612932) (lf 918833285130903604) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 65424633258023) (lf 1157552656710696968) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 9076707920249398837318) (lf 65426780905495) (lf 65426780905495)) (lf 1056895)) (node (node (lf 936845489248256136) (lf 8855401009271242670104) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12819325111) (lf 1157536166049300518) (lf 12819325111) (lf 12819325111)) (lf 122610245066907) (lf 3260711)) (node (node (lf 120958896808076) (lf 7600869301964008489006) (lf 120958896808076) (lf 120958896808076)) (node (lf 114912455614661) (lf 9002920909869565952008) (lf 114912455614661) (lf 114912455614661)) (lf 2023623) (lf 3440993)) (node (node (lf 11611185293) (lf 9372062982216054931510) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 8560199059796312801302) (lf 1712209) (lf 1712209)) (lf 1684415537923153974) (lf 954842291477438480)))) (node (node (node (node (lf 1138823) (lf 1143997876692082712) (lf 1138823) (lf 1138823)) (node (lf 3288670225) (lf 9298086864632337252424) (lf 3288670225) (lf 3288670225)) (node (lf 8855378520966094717072) (lf 7748524313849688014884) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9445854497302812360920)) (node (node (lf 112711552835723) (lf 1117005965339246659) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639529) (lf 1157536164438687758) (lf 8120639529) (lf 8120639529)) (lf 9076798002144061472918) (lf 3514795)) (node (node (lf 10268893331) (lf 9371900838335818137628) (lf 10268893331) (lf 10268893331)) (node (lf 2105533) (lf 1157559257807093828) (lf 2105533) (lf 2105533)) (lf 16980353243) (lf 3522871)) (node (node (lf 99517145063557) (lf 9371846805035894243374) (lf 99517145063557) (lf 99517145063557)) (node (lf 120410416455883) (lf 7305658328797149446158) (lf 120410416455883) (lf 120410416455883)) (lf 136904835670185) (lf 3482023))) (node (node (node (lf 13355835527) (lf 810740296400142376) (lf 13355835527) (lf 13355835527)) (node (lf 168229171789875) (lf 9298239990318203011150) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158293) (lf 7453367409167124955186) (lf 64327135158293) (lf 64327135158293)) (lf 139654890217690)) (node (node (lf 1216014783430656015) (lf 8855139796094808195088) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8254873627) (lf 1157522970835828758) (lf 8254873627) (lf 8254873627)) (lf 14564384921) (lf 3178773)) (node (node (lf 84628054252200188107194376) (lf 9371729708147047514152) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117111747289221) (lf 1157562556744679498) (lf 117111747289221) (lf 117111747289221)) (lf 17114587355) (lf 3490121)) (node (node (lf 12282355879) (lf 9150666020136072118318) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 909817289648668692) (lf 112713566560397) (lf 112713566560397)) (lf 201218144714798) (lf 3473785))) (node (node (node (lf 92918464454789) (lf 918829986596020270) (lf 92918464454789) (lf 92918464454789)) (node (lf 134702322573477) (lf 9372081028500401651824) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364932) (lf 8560199085085080240196) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513900345000124)) (node (node (lf 9346855575561) (lf 9371648634557661675544) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 1157560354500165658) (lf 12685107373) (lf 12685107373)) (lf 67626072629275) (lf 3391773)) (node (node (lf 120409073868947) (lf 8855401018067335692328) (lf 120409073868947) (lf 120409073868947)) (node (lf 14430036103) (lf 7453223270889304653832) (lf 14430036103) (lf 14430036103)) (lf 2105567) (lf 3342675)) (node (node (lf 8560118009301034123400) (lf 7896134305132256542774) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858300559) (lf 1044950569250865172) (lf 114912858300559) (lf 114912858300559)) (lf 136905641074869) (lf 3441023))) (node (node (node (lf 10403029131) (lf 1116991671687995444) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 141296639574028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 9224317901636362715206) (lf 135804250415315) (lf 135804250415315)) (lf 2105599)) (node (node (lf 14161207443) (lf 9372062965723380514840) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 1157560355305472038) (lf 12819292335) (lf 12819292335)) (lf 138003407855771) (lf 3457321)) (node (node (lf 14966841487) (lf 7896026214343152943150) (lf 14966841487) (lf 14966841487)) (node (lf 114912455614601) (lf 7231799293808627335180) (lf 114912455614601) (lf 114912455614601)) (lf 1908841) (lf 3539297)) (node (node (lf 3154436111) (lf 8043708259921224646714) (lf 3154436111) (lf 3154436111)) (node (lf 5436465169) (lf 7453232287984164061210) (lf 5436465169) (lf 5436465169)) (lf 16712130775) (lf 1143993478645571600)))) (node (node (node (node (lf 9463472261) (lf 810733699330375708) (lf 9463472261) (lf 9463472261)) (node (lf 11879702697) (lf 8855401035659521736776) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 9002920925262728740900) (lf 120410953392339) (lf 120410953392339)) (lf 9445854496202495295672)) (node (node (lf 112711552868493) (lf 1144030862041055299) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 1157560353694859278) (lf 12416639129) (lf 12416639129)) (lf 8120901719) (lf 3227913)) (node (node (lf 14429659287) (lf 9298239962830412316700) (lf 14429659287) (lf 14429659287)) (node (lf 1153025970829459632) (lf 909835985037639750) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 14832803997) (lf 3547567)) (node (node (lf 98967590576260) (lf 8855364992568851546158) (lf 98967590576260) (lf 98967590576260)) (node (lf 119860593524939) (lf 7305793436785970806798) (lf 119860593524939) (lf 119860593524939)) (lf 16174915757) (lf 3195253))) (node (node (node (lf 7305658333200028598407) (lf 927833887450095656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816619585683) (lf 9371909876321398472788) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400518164) (lf 9224254840246463135794) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139654822838458)) (node (node (lf 96216999387271) (lf 9371756716550672252944) (lf 96216999387271) (lf 96216999387271)) (node (lf 138001260109979) (lf 1157552657650221078) (lf 138001260109979) (lf 138001260109979)) (lf 16711885001) (lf 3162391)) (node (node (lf 972878684850667656) (lf 9297978760649094119464) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 116561924366468) (lf 1157562557281550418) (lf 116561924366468) (lf 116561924366468)) (lf 1827031) (lf 3293515)) (node (node (lf 57727112241189) (lf 9372080992216517935150) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 891810587452260372) (lf 114912724033677) (lf 114912724033677)) (lf 16175145169) (lf 3219847))) (node (node (node (lf 110512261111941) (lf 981880382318731310) (lf 110512261111941) (lf 110512261111941)) (node (lf 1098979476296319140) (lf 141296371138568) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106587159) (lf 8560235113882099269700) (lf 48934106587159) (lf 48934106587159)) (lf 140204578889951)) (node (node (lf 82209907429036952849072140) (lf 8855220865286147522584) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 1157536165915082788) (lf 12685058205) (lf 12685058205)) (lf 104576584825608357357895706) (lf 3195173)) (node (node (lf 15944730714125) (lf 9150666016837537234984) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 7453367386077380771848) (lf 57729259987013) (lf 57729259987013)) (lf 1777873) (lf 3539285)) (node (node (lf 19998818348) (lf 9371873831031705026614) (lf 19998818348) (lf 19998818348)) (node (lf 122609439694991) (lf 7305793441184017317910) (lf 122609439694991) (lf 122609439694991)) (lf 136355885252788) (lf 756683906732064784))) (node (node (node (lf 13624369291) (lf 1144014369366499382) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 1157516373094875148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 9224317903835385970762) (lf 122609976631495) (lf 122609976631495)) (lf 3187075)) (node (node (lf 29139004497941) (lf 9371702679952213475356) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325167) (lf 1157540564901183538) (lf 17114325167) (lf 17114325167)) (lf 9224371956933029675162) (lf 3195179)) (node (node (lf 122058542629006) (lf 7379535394676855488558) (lf 122058542629006) (lf 122058542629006)) (node (lf 114912455598217) (lf 7305793435686459179020) (lf 114912455598217) (lf 114912455598217)) (lf 66527500509225) (lf 3309923)) (node (node (lf 855780697969049742) (lf 8855401027962940342330) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436416017) (lf 7453367395972985421850) (lf 5436416017) (lf 5436416017)) (lf 1144050661371592886) (lf 783709902542848024)))) (node (node (node (node (lf 13221601413) (lf 927827290380328988) (lf 13221601413) (lf 13221601413)) (node (lf 11879686289) (lf 9372062992111659581512) (lf 11879686289) (lf 11879686289)) (node (lf 119861130461395) (lf 7748515307749944885286) (lf 119861130461395) (lf 119861130461395)) (lf 68727731871803)) (node (node (lf 112711552966797) (lf 1117012562409111619) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622837) (lf 141299189956628) (lf 16711622837) (lf 16711622837)) (lf 5973385241) (lf 3293453)) (node (node (lf 14429905047) (lf 6862972514117985091624) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 1157559257941311558) (lf 680003) (lf 680003)) (lf 1826911) (lf 3162439)) (node (node (lf 161631296618535) (lf 8855392014166615818286) (lf 161631296618535) (lf 161631296618535)) (node (lf 1679437) (lf 9224254820455253835790) (lf 1679437) (lf 1679437)) (lf 16107798700) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 1144006672785104936) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 9372081013107238862932) (lf 1482805) (lf 1482805)) (node (lf 134705007206611) (lf 7748542335944778924082) (lf 134705007206611) (lf 134705007206611)) (lf 14020102025499227619420)) (node (node (lf 113811198713999) (lf 9298086833846011674640) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126004373065261210) (lf 1157516374034399258) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1794139) (lf 3375385)) (node (node (lf 1270064576834273307) (lf 7600959370658021179432) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1468220762355195970) (lf 1157560360539963508) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 778329) (lf 3457357)) (node (node (lf 89464347826477860678565896) (lf 9371909858729212428340) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8117504253868195217548) (lf 1107993268392067092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157) (lf 3342715))) (node (node (node (lf 110512261243017) (lf 1144009971319988270) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339772796967) (lf 1157532865501102088) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 9076843027138708570180) (lf 47834326425623) (lf 47834326425623)) (lf 9445881521099733975230)) (node (node (lf 97316511015053) (lf 8855337958876459368472) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091037) (lf 1157562554194542628) (lf 16980091037) (lf 16980091037)) (lf 138003542139083) (lf 3326245)) (node (node (lf 85837127663781805736230924) (lf 9371729710346070769708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99135754527527676485877828) (lf 7453376393276635529224) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2900034) (lf 3359067)) (node (node (lf 3020201997) (lf 8855401025763917086774) (lf 3020201997) (lf 3020201997)) (node (lf 936862535504150670) (lf 9224254824853300346902) (lf 936862535504150670) (lf 936862535504150670)) (lf 69827109511255) (lf 837748700024881168))) (node (node (node (lf 42333143965709) (lf 981886979388497978) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 1157562552583929868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 118211661586583) (lf 3252619)) (node (node (lf 1243039678521868309) (lf 8855256896282189807644) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1056817) (lf 1157562555134066738) (lf 1056817) (lf 1056817)) (lf 6241869853) (lf 3326251)) (node (node (lf 270353) (lf 8855274920576303972398) (lf 270353) (lf 270353)) (node (lf 8560262142083443769540) (lf 7748524300655548481548) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16712081641) (lf 3342697)) (node (node (lf 855780697969049742) (lf 9371927876426256826426) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948559) (lf 7748524308352129875994) (lf 16174948559) (lf 16174948559)) (lf 66528306077785) (lf 900803493190197272))))) (node (node (node (node (node (lf 1106053) (lf 1080947480969371672) (lf 1106053) (lf 1106053)) (node (lf 7583703087) (lf 9372080998813587701818) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 7305712384087305895972) (lf 16174948553) (lf 16174948553)) (lf 136905775554793)) (node (node (lf 95117487743115) (lf 1117004865827602499) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639543) (lf 1157516373229092878) (lf 8120639543) (lf 8120639543)) (lf 9076798002144061571270) (lf 3416479)) (node (node (lf 152837887819799) (lf 8855364982673246896156) (lf 152837887819799) (lf 152837887819799)) (node (lf 2105535) (lf 945863682545041476) (lf 2105535) (lf 2105535)) (lf 8389369885) (lf 3326259)) (node (node (lf 160532187676709) (lf 7896107279136445759534) (lf 160532187676709) (lf 160532187676709)) (node (lf 1486230763086635074) (lf 8560235083095773691916) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 15638012073) (lf 3408241))) (node (node (node (lf 13355786375) (lf 1134992876326379548) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 9371909873022863589454) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 7748542329347709157414) (lf 1744981) (lf 1744981)) (lf 140204713140411)) (node (node (lf 7527046286980976582788) (lf 6420151563962208682000) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3959840795) (lf 141303619682324) (lf 3959840795) (lf 3959840795)) (lf 14564384981) (lf 3457297)) (node (node (lf 48929945329673) (lf 8855220874082240544808) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747322053) (lf 1157552661139882058) (lf 117111747322053) (lf 117111747322053)) (lf 8523604047) (lf 3408201)) (node (node (lf 12282306727) (lf 9371909855430677545006) (lf 12282306727) (lf 12282306727)) (node (lf 114912724082829) (lf 8560235084195285319694) (lf 114912724082829) (lf 114912724082829)) (lf 7583948847) (lf 3408249))) (node (node (node (lf 92918464454791) (lf 819750794189783086) (lf 92918464454791) (lf 92918464454791)) (node (lf 93089501971846011145191444) (lf 9372026973210245202010) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990910679573217476) (lf 9076689904751377694788) (lf 990910679573217476) (lf 990910679573217476)) (lf 16980599005)) (node (node (lf 13892968591) (lf 9372062961325334003728) (lf 13892968591) (lf 13892968591)) (node (lf 4094009373) (lf 1157540563290570778) (lf 4094009373) (lf 4094009373)) (lf 67626072694859) (lf 3522841)) (node (node (lf 12550627467) (lf 9150512894450206359592) (lf 12550627467) (lf 12550627467)) (node (lf 14430052551) (lf 747672307484491784) (lf 14430052551) (lf 14430052551)) (lf 1827037) (lf 3227987)) (node (node (lf 8560118009301034123428) (lf 8855337975369133785142) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302181903) (lf 1044946171204288532) (lf 5302181903) (lf 5302181903)) (lf 1675405039931916340) (lf 3473789))) (node (node (node (lf 7379454317793767399558) (lf 927840484519862324) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 65424633258007) (lf 1157559253780561928) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151174) (lf 9224281872839343685702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1056893)) (node (node (lf 936845489248239752) (lf 9371909843336049639448) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819325103) (lf 1157540564095877158) (lf 12819325103) (lf 12819325103)) (lf 138003676356811) (lf 3309863)) (node (node (lf 10403111055) (lf 9371756733043346669614) (lf 10403111055) (lf 10403111055)) (node (lf 119310502125765) (lf 9076707886164538376200) (lf 119310502125765) (lf 119310502125765)) (lf 2023591) (lf 3473761)) (node (node (lf 846773498580074636) (lf 9372080996614564446262) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465229) (lf 9002920917566147346454) (lf 5436465229) (lf 5436465229)) (lf 1684412239320891446) (lf 963849490866397200)))) (node (node (node (node (lf 1204359) (lf 756690503801831452) (lf 1204359) (lf 1204359)) (node (lf 7583703081) (lf 9371873840927309676616) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 9002902910864219226148) (lf 1728595) (lf 1728595)) (lf 9445854497302812360888)) (node (node (lf 86321394720901) (lf 1144027563506122819) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639513) (lf 1157540562485264398) (lf 8120639513) (lf 8120639513)) (lf 1777753) (lf 3547567)) (node (node (lf 100615582834835) (lf 9298122869240100470812) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515697) (lf 1157560357318737988) (lf 1515697) (lf 1515697)) (lf 14832853149) (lf 3350935)) (node (node (lf 99517413499013) (lf 7822347324439237607470) (lf 99517413499013) (lf 99517413499013)) (node (lf 113813212455051) (lf 7453232281387094294542) (lf 113813212455051) (lf 113813212455051)) (lf 1117024664621220008) (lf 3506545))) (node (node (node (lf 11208417415) (lf 837761894164414504) (lf 11208417415) (lf 11208417415)) (node (lf 168229171806259) (lf 9372026966613175435342) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135043605) (lf 7748515314347014651954) (lf 64327135043605) (lf 64327135043605)) (lf 139654890217658)) (node (node (lf 148439304617999) (lf 8855193839290336739344) (lf 148439304617999) (lf 148439304617999)) (node (lf 138001394393243) (lf 1157533965952270358) (lf 138001394393243) (lf 138001394393243)) (lf 14564368585) (lf 3195157)) (node (node (lf 101165338640520) (lf 7379517376979811090472) (lf 101165338640520) (lf 101165338640520)) (node (lf 116561924391109) (lf 1157552661676752978) (lf 116561924391109) (lf 116561924391109)) (lf 1827035) (lf 3539273)) (node (node (lf 819750800968704134) (lf 9298239972726016966702) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14832738507) (lf 1044925280483049492) (lf 14832738507) (lf 14832738507)) (lf 201219084238894) (lf 3506553))) (node (node (node (lf 110510650499205) (lf 927837185984978990) (lf 110510650499205) (lf 110510650499205)) (node (lf 846777897163571364) (lf 9372081032898448162936) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1098999269854716100) (lf 9002920942854914785348) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 8523833463)) (node (node (lf 26939175854089) (lf 8855193843688383250456) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107357) (lf 1157562553523453978) (lf 12685107357) (lf 12685107357)) (lf 104576584825608357357961290) (lf 3440925)) (node (node (lf 120409073868939) (lf 9150548923247225389096) (lf 120409073868939) (lf 120409073868939)) (node (lf 963883583378350214) (lf 7748371176069194350600) (lf 963883583378350214) (lf 963883583378350214)) (lf 1810649) (lf 3391829)) (node (node (lf 8560118009301034107016) (lf 8855364996966898057270) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858267791) (lf 7453223278585886048278) (lf 114912858267791) (lf 114912858267791)) (lf 139104664330421) (lf 3539327))) (node (node (node (lf 13624254603) (lf 1144013269854871604) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730988573316399126) (lf 1157507577001721868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 8560235117180634153034) (lf 119311441748119) (lf 119311441748119)) (lf 2105597)) (node (node (lf 12013756563) (lf 9372080980121890029592) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 1157562554328760358) (lf 1564855) (lf 1564855)) (lf 138003407790235) (lf 3506473)) (node (node (lf 104463940632718) (lf 8855256906177794457646) (lf 104463940632718) (lf 104463940632718)) (node (lf 119310502125705) (lf 7453223273088327909388) (lf 119310502125705) (lf 119310502125705)) (lf 66528037642313) (lf 3195235)) (node (node (lf 385063) (lf 8855364999165921312826) (lf 385063) (lf 385063)) (node (lf 5436448841) (lf 7231925402294775332890) (lf 5436448841) (lf 5436448841)) (lf 16712130743) (lf 702645109250031640)))) (node (node (node (node (lf 11074084997) (lf 837755297094647836) (lf 11074084997) (lf 11074084997)) (node (lf 11879702673) (lf 9150548940839411433544) (lf 11879702673) (lf 11879702673)) (node (lf 118211795902611) (lf 9076707901557701165092) (lf 118211795902611) (lf 118211795902611)) (lf 2056315)) (node (node (lf 95118293049477) (lf 1080981565829988419) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 1157562552718147598) (lf 16711622839) (lf 16711622839)) (lf 5973401625) (lf 3293449)) (node (node (lf 118209782161559) (lf 9372026939125384740892) (lf 118209782161559) (lf 118209782161559)) (node (lf 565315) (lf 1157536168196784198) (lf 565315) (lf 565315)) (lf 16980353229) (lf 3178821)) (node (node (lf 1368103) (lf 9150512897748741242926) (lf 1368103) (lf 1368103)) (node (lf 113263389532298) (lf 7453367389375915655182) (lf 113263389532298) (lf 113263389532298)) (lf 16980222125) (lf 3277173))) (node (node (node (lf 1122313) (lf 963862685005930536) (lf 1122313) (lf 1122313)) (node (lf 100067639189650) (lf 9298239993616737894484) (lf 100067639189650) (lf 100067639189650)) (node (lf 119311307530437) (lf 7453376416366379712562) (lf 119311307530437) (lf 119311307530437)) (lf 2072701)) (node (node (lf 113809185431687) (lf 9371765723749927010320) (lf 113809185431687) (lf 113809185431687)) (node (lf 855787295844221082) (lf 1157559254720086038) (lf 855787295844221082) (lf 855787295844221082)) (lf 14564270233) (lf 3211543)) (node (node (lf 118759605084296) (lf 9371765736944066543656) (lf 118759605084296) (lf 118759605084296)) (node (lf 1630279) (lf 1157559260223012968) (lf 1630279) (lf 1630279)) (lf 17114587343) (lf 3375437)) (node (node (lf 57727112241161) (lf 9371765743541136310324) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738501) (lf 891820483057057812) (lf 14832738501) (lf 14832738501)) (lf 16175145137) (lf 3244411))) (node (node (node (lf 92919001391241) (lf 1080959575597277230) (lf 92919001391241) (lf 92919001391241)) (node (lf 1098981675319574692) (lf 1157507576733286408) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232641470535) (lf 9002956971651933814852) (lf 52232641470535) (lf 52232641470535)) (lf 140204578889919)) (node (node (lf 82209907429036952849072136) (lf 8855256894083166552088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091061) (lf 1157552658589745188) (lf 16980091061) (lf 16980091061)) (lf 121510733439179) (lf 3227941)) (node (node (lf 51129237020685) (lf 9372026945722454507560) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 7748515291257270468616) (lf 40136939708425) (lf 40136939708425)) (lf 2105561) (lf 3359063)) (node (node (lf 19998916652) (lf 8855392018564662329398) (lf 19998916652) (lf 19998916652)) (node (lf 122609439662223) (lf 7453367393773962166294) (lf 122609439662223) (lf 122609439662223)) (lf 138554908508340) (lf 774698305241579536))) (node (node (node (lf 909811796654784651) (lf 900822184887869498) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 9076653869361651925158) (lf 1157540562351046668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068499) (lf 9003056054142271029322) (lf 135804653068499) (lf 135804653068499)) (lf 3195139)) (node (node (lf 46731190542357) (lf 8855220867485170778140) (lf 46731190542357) (lf 46731190542357)) (node (lf 2089151) (lf 1157552659529269298) (lf 2089151) (lf 2089151)) (lf 9224371956933029609626) (lf 3244331)) (node (node (lf 122058542596238) (lf 7600896323561772761134) (lf 122058542596238) (lf 122058542596238)) (node (lf 128107668906181) (lf 7748515293456293724172) (lf 128107668906181) (lf 128107668906181)) (lf 1621361844068098120) (lf 3342691)) (node (node (lf 104465417232550) (lf 9150548933142830039098) (lf 104465417232550) (lf 104465417232550)) (node (lf 7583965201) (lf 7748515301152875118618) (lf 7583965201) (lf 7583965201)) (lf 2039929) (lf 810731500307120152)))) (node (node (node (node (lf 13221798021) (lf 954848888547205148) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 9372081006510169096264) (lf 16174686381) (lf 16174686381)) (node (lf 981902380739747986) (lf 9076680881059448520742) (lf 981902380739747986) (lf 981902380739747986)) (lf 69827243499579)) (node (node (lf 6346382602072256233604) (lf 1144034160575987779) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416524441) (lf 141300398063636) (lf 12416524441) (lf 12416524441)) (lf 8120901705) (lf 3244303)) (node (node (lf 7896026202252887867526) (lf 7379481348182792060968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1613893) (lf 1157560357452955718) (lf 1613893) (lf 1613893)) (lf 6376087639) (lf 3211591)) (node (node (lf 161631833489447) (lf 9298113871936450363438) (lf 161631833489447) (lf 161631833489447)) (node (lf 12249052440094493458500) (lf 7453376396575170412558) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16913105068) (lf 3277175))) (node (node (node (lf 40134926082057) (lf 783720897659125804) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 9150666042126304673878) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 7453376426261984362564) (lf 134704470319301) (lf 134704470319301)) (lf 114852675792889672658288700)) (node (node (lf 11745222795) (lf 8855391997673941401616) (lf 11745222795) (lf 11745222795)) (node (lf 1126003273486450842) (lf 1157522971104264218) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 67626206978075) (lf 3408153)) (node (node (lf 155037179789339) (lf 8855337967672552390696) (lf 155037179789339) (lf 155037179789339)) (node (lf 1468220762757849154) (lf 1157562559563251828) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 778321) (lf 3490125)) (node (node (lf 92919941079177) (lf 9372026952319524274228) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 909835981346619412) (lf 1695823) (lf 1695823)) (lf 68727597867093) (lf 3375485))) (node (node (node (lf 6198790635083801870468) (lf 819754092724666420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34638307680295) (lf 1157533965012746248) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003799) (lf 7748542346939895201862) (lf 65426781003799) (lf 65426781003799)) (lf 1153061709118423230)) (node (node (lf 792713258540826760) (lf 9298059816646293913624) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4228341815) (lf 1157522971909570598) (lf 4228341815) (lf 4228341815)) (lf 121510733373595) (lf 3162407)) (node (node (lf 120956816408716) (lf 9371765739143089799212) (lf 120956816408716) (lf 120956816408716)) (node (lf 99135164195684672269221896) (lf 7748524298456525225992) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2023657) (lf 3318163)) (node (node (lf 11879686309) (lf 9371909859828724056118) (lf 11879686309) (lf 11879686309)) (node (lf 999913480378728590) (lf 7453376400973216923670) (lf 999913480378728590) (lf 999913480378728590)) (lf 69827109511223) (lf 900799095143686160))) (node (node (node (lf 42334217707533) (lf 1144016568389754938) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653868811560468630) (lf 141296773791758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 135804116164759) (lf 3285391)) (node (node (lf 1243039680132481045) (lf 9371765730346996776988) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 96718788214909369626001440) (lf 891820483057057825) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 6241820749) (lf 3162419)) (node (node (lf 1351717) (lf 9150422825756193669166) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 7748542315054057996300) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175145161) (lf 3211631)) (node (node (lf 104465350049934) (lf 9150666026733141884986) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448465) (lf 9224263834251578359834) (lf 14027448465) (lf 14027448465)) (lf 113643749955258445950943288) (lf 918817891968114712))))) (node (node (node (node (node (lf 1138821) (lf 1116976278525206552) (lf 1138821) (lf 1138821)) (node (lf 3288702993) (lf 8855365006862502707272) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 7453367401470543560740) (lf 14027399313) (lf 14027399313)) (lf 136905775554777)) (node (node (lf 112709673787531) (lf 1144026463994478659) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825639449) (lf 1157522970298957838) (lf 3825639449) (lf 3825639449)) (lf 8191327264458147414166) (lf 3449251)) (node (node (lf 1252047979033067543) (lf 9371873816738053865500) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548473) (lf 1157540566109143108) (lf 1548473) (lf 1548473)) (lf 14832853205) (lf 3391797)) (node (node (lf 99517413531813) (lf 8855337970971087274030) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486237360156401730) (lf 7231799294908138962958) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 136905372803273) (lf 3441009))) (node (node (node (lf 10134610055) (lf 1144000075715338268) (lf 10134610055) (lf 10134610055)) (node (lf 32439284441139) (lf 9371927887421373104206) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 8560199068592405823526) (lf 64327135158341) (lf 64327135158341)) (lf 139105067032763)) (node (node (lf 1171471) (lf 7822104113566684741648) (lf 1171471) (lf 1171471)) (node (lf 8254873651) (lf 141303753916436) (lf 8254873651) (lf 8254873651)) (lf 14564384969) (lf 3490065)) (node (node (lf 84628054252200188107210772) (lf 9150368779262130241576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 112713432342661) (lf 1157559258209747018) (lf 112713432342661) (lf 112713432342661)) (lf 14967070935) (lf 3424585)) (node (node (lf 11342766215) (lf 9298140893534214635566) (lf 11342766215) (lf 11342766215)) (node (lf 121509793849541) (lf 747687700647411732) (lf 121509793849541) (lf 121509793849541)) (lf 8523472943) (lf 3424633))) (node (node (node (lf 110510650499207) (lf 837765192699297838) (lf 110510650499207) (lf 110510650499207)) (node (lf 93091568025198314593222676) (lf 9372081016405773746266) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854716114) (lf 9224263857341322543172) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 16980598973)) (node (node (lf 7600842263877932630150) (lf 9372080975723843518480) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389107741) (lf 1157552657918656538) (lf 8389107741) (lf 8389107741)) (lf 50033349713947) (lf 3277083)) (node (node (lf 14698111115) (lf 9298086847040151207976) (lf 14698111115) (lf 14698111115)) (node (lf 13490512007) (lf 1044909887320129544) (lf 13490512007) (lf 13490512007)) (lf 1827033) (lf 3277139)) (node (node (lf 8560081976655523119240) (lf 9150485880549023481910) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100948774286038799349235726) (lf 1098989367538040852) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1675407238955171892) (lf 3506557))) (node (node (node (lf 7379454317793767399556) (lf 963869282075697204) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 65424633159703) (lf 1157560353292206088) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 8560235114981610897478) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1056889)) (node (node (lf 10403111059) (lf 9298239960631389061144) (lf 10403111059) (lf 10403111059)) (node (lf 1564859) (lf 1157552658723962918) (lf 1564859) (lf 1564859)) (lf 138003407855819) (lf 3326247)) (node (node (lf 12819030159) (lf 6863008546213539004462) (lf 12819030159) (lf 12819030159)) (node (lf 128106595147973) (lf 8560235080896750436360) (lf 128106595147973) (lf 128106595147973)) (lf 1630375) (lf 3490145)) (node (node (lf 1433647) (lf 8855337977568157040698) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 9076707893861119770646) (lf 5436465225) (lf 5436465225)) (lf 1684415537855774774) (lf 1080943082922860560)))) (node (node (node (node (lf 1204363) (lf 774704902311346204) (lf 1204363) (lf 1204363)) (node (lf 7583703057) (lf 8855392028460266979400) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157712302146) (lf 7748542328248197529636) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 9445854497302812229816)) (node (node (lf 112709673787525) (lf 963886874261880899) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639157) (lf 1157552657113350158) (lf 12416639157) (lf 12416639157)) (lf 5973401685) (lf 3383707)) (node (node (lf 118207768879251) (lf 9371909845535072895004) (lf 118207768879251) (lf 118207768879251)) (node (lf 2105529) (lf 1157562556342026308) (lf 2105529) (lf 2105529)) (lf 14832804045) (lf 3408193)) (node (node (lf 94569275629700) (lf 7896134300734210031662) (lf 94569275629700) (lf 94569275629700)) (node (lf 120410282221707) (lf 7748380186566983991310) (lf 120410282221707) (lf 120410282221707)) (lf 16980517069) (lf 3539313))) (node (node (node (lf 13355901063) (lf 900812289283219496) (lf 13355901063) (lf 13355901063)) (node (lf 102816619602099) (lf 9372062995410194464846) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762089264516544363790356) (lf 8560172053591711318066) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1144052860663316666)) (node (node (lf 96216999387275) (lf 9371702673355143708688) (lf 96216999387275) (lf 96216999387275)) (node (lf 138001528610995) (lf 1157536164975558678) (lf 138001528610995) (lf 138001528610995)) (lf 16711885013) (lf 3277077)) (node (node (lf 118757524684936) (lf 8855256902879259574312) (lf 118757524684936) (lf 118757524684936)) (node (lf 112163609419908) (lf 1157559258746617938) (lf 112163609419908) (lf 112163609419908)) (lf 14967038159) (lf 3195211)) (node (node (lf 1384489) (lf 9372026949020989390894) (lf 1384489) (lf 1384489)) (node (lf 13758980237) (lf 909818389160312852) (lf 13758980237) (lf 13758980237)) (lf 1974385) (lf 3187075))) (node (node (node (lf 92919001325701) (lf 954858784151855150) (lf 92919001325701) (lf 92919001325701)) (node (lf 9002857885867424759972) (lf 1157502079175065608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 9076707919149887209540) (lf 1761367) (lf 1761367)) (lf 8523833439)) (node (node (lf 44531361882121) (lf 9297915701458217795608) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091067) (lf 1157516374705487908) (lf 16980091067) (lf 16980091067)) (lf 104575551798932480008470554) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 9298122875837170237480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 7748380183268449107976) (lf 1646665) (lf 1646665)) (lf 1810641) (lf 3424597)) (node (node (lf 3959808045) (lf 9150512902146787754038) (lf 3959808045) (lf 3959808045)) (node (lf 122609439695047) (lf 7231871356900223533078) (lf 122609439695047) (lf 122609439695047)) (lf 138555110105300) (lf 684626312694005776))) (node (node (node (lf 10403045515) (lf 1080963973643788342) (lf 10403045515) (lf 10403045515)) (node (lf 100617327796375) (lf 1157509776025010188) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 9002956974950468698186) (lf 135804250415303) (lf 135804250415303)) (lf 2105593)) (node (node (lf 14161240211) (lf 7822176177757792567324) (lf 14161240211) (lf 14161240211)) (node (lf 17114325175) (lf 1157533967831318578) (lf 17114325175) (lf 17114325175)) (lf 9224371956933029675210) (lf 3522857)) (node (node (lf 122056126677134) (lf 9150404811357684154414) (lf 122056126677134) (lf 122056126677134)) (node (lf 128106595147913) (lf 7453232280287582666764) (lf 128106595147913) (lf 128106595147913)) (lf 66528037642281) (lf 3228003)) (node (node (lf 385039) (lf 9298086856935755857978) (lf 385039) (lf 385039)) (node (lf 7583965261) (lf 7305712378589747757082) (lf 7583965261) (lf 7583965261)) (lf 140204310192311) (lf 756688304778575896)))) (node (node (node (node (lf 13221568645) (lf 900805692213452828) (lf 13221568645) (lf 13221568645)) (node (lf 16174686383) (lf 9298122893429356281928) (lf 16174686383) (lf 16174686383)) (node (lf 120410819158163) (lf 7305793449980110340134) (lf 120410819158163) (lf 120410819158163)) (lf 69827377979483)) (node (node (lf 112710479093893) (lf 1117010363385823299) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416622761) (lf 141297310679060) (lf 12416622761) (lf 12416622761)) (lf 5973385289) (lf 3326217)) (node (node (lf 12282159251) (lf 9372062967922403770396) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 1157540566243360838) (lf 581699) (lf 581699)) (lf 14832738461) (lf 3293509)) (node (node (lf 30239724216359) (lf 9298086850338686091310) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860459298954) (lf 7748515294555805351950) (lf 119860459298954) (lf 119860459298954)) (lf 16913400012) (lf 3342709))) (node (node (node (lf 22541666230281) (lf 1080956277062393896) (lf 22541666230281) (lf 22541666230281)) (node (lf 102266662445202) (lf 9372026969911710318676) (lf 102266662445202) (lf 102266662445202)) (node (lf 134704738771155) (lf 9002902918560800620594) (lf 134704738771155) (lf 134704738771155)) (lf 68727732084797)) (node (node (lf 11745239183) (lf 7822320286348798918672) (lf 11745239183) (lf 11745239183)) (node (lf 1126004373065261234) (lf 1157560354231730198) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16711884953) (lf 3277079)) (node (node (lf 1269787) (lf 7896044225443127574568) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 1157560359734657128) (lf 47834058006599) (lf 47834058006599)) (lf 1827023) (lf 3391821)) (node (node (lf 57727112224777) (lf 9371846808334429126708) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 909834881834975252) (lf 121509793800333) (lf 121509793800333)) (lf 16174948529) (lf 3277179))) (node (node (node (lf 110511187435657) (lf 1116988373153112110) (lf 110511187435657) (lf 110511187435657)) (node (lf 1098981675520925860) (lf 1157516372826439688) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641470487) (lf 9076743947946906239044) (lf 52232641470487) (lf 52232641470487)) (lf 1153061709118619870)) (node (node (lf 82209907429036952849055752) (lf 9371765728147973521432) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12684992669) (lf 1157559255659610148) (lf 12684992669) (lf 12684992669)) (lf 138003542139091) (lf 3260709)) (node (node (lf 85837127663781805736280084) (lf 9372062974519473537064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 8560172030501967134728) (lf 57729259986953) (lf 57729259986953)) (lf 2105553) (lf 3539287)) (node (node (lf 19998916654) (lf 9298113876334496874550) (lf 19998916654) (lf 19998916654)) (node (lf 999913480378728646) (lf 7748515298953851863062) (lf 999913480378728646) (lf 999913480378728646)) (lf 1135043461982617780) (lf 783705504496336912))) (node (node (node (lf 1155085) (lf 927843783054745658) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 1157552656979132428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 9076897073632771997770) (lf 122609976631447) (lf 122609976631447)) (lf 3219847)) (node (node (lf 46732801155093) (lf 9371729701549977747484) (lf 46732801155093) (lf 46732801155093)) (node (lf 466993) (lf 1157559256599134258) (lf 466993) (lf 466993)) (lf 1810525) (lf 3260715)) (node (node (lf 270365) (lf 7896044228741662457902) (lf 270365) (lf 270365)) (node (lf 119310502109321) (lf 8560172032700990390284) (lf 119310502109321) (lf 119310502109321)) (lf 1621361844068098088) (lf 3178857)) (node (node (lf 96768768655502) (lf 9371909862027747311674) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027448525) (lf 9224254827052323602458) (lf 14027448525) (lf 14027448525)) (lf 66528440393833) (lf 819738699561877528)))) (node (node (node (node (lf 9597689991) (lf 963856087936163868) (lf 9597689991) (lf 9597689991)) (node (lf 11879653521) (lf 9372081008709192351820) (lf 11879653521) (lf 11879653521)) (node (lf 117661972979858) (lf 9224254833649393369126) (lf 117661972979858) (lf 117661972979858)) (lf 1702429936701104218)) (node (node (lf 7526974222789667537028) (lf 1117024657037197379) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711622825) (lf 141300532297748) (lf 16711622825) (lf 16711622825)) (lf 5973286937) (lf 3293455)) (node (node (lf 1253401) (lf 7600842277067709333544) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1157562556476244038) (lf 46734412161093) (lf 46734412161093)) (lf 6376087631) (lf 3293511)) (node (node (lf 161631833538599) (lf 8855401021365870575662) (lf 161631833538599) (lf 161631833538599)) (node (lf 100344237589254090412032012) (lf 7748524301755060109326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 138554572898476) (lf 3309943))) (node (node (node (lf 1188972293469110281) (lf 810742495423397932) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 64324987412517) (lf 9372026971011221946454) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 7748524331441874059332) (lf 134704738771141) (lf 134704738771141)) (lf 14020102025499227422780)) (node (node (lf 13892706443) (lf 9298113855443775946768) (lf 13892706443) (lf 13892706443)) (node (lf 1126004372998078618) (lf 1157532866709061658) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 52232909905995) (lf 3424537)) (node (node (lf 10537361555) (lf 9298059825442386935848) (lf 10537361555) (lf 10537361555)) (node (lf 118211393167559) (lf 1157562559697469558) (lf 118211393167559) (lf 118211393167559)) (lf 761937) (lf 3359055)) (node (node (lf 128104447402121) (lf 9372062981116543303732) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214727) (lf 945864778902454292) (lf 5302214727) (lf 5302214727)) (lf 68727597867061) (lf 3391869))) (node (node (node (lf 7379382255801213173892) (lf 837768491234181172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 65425170161715) (lf 1157536164036034568) (lf 65425170161715) (lf 65425170161715)) (node (lf 52232641372183) (lf 8560199086184591867974) (lf 52232641372183) (lf 52232641372183)) (lf 1153061708849987774)) (node (node (lf 936828446616682632) (lf 9371846792941266337816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4228309039) (lf 1157532867514368038) (lf 4228309039) (lf 4228309039)) (lf 122610245066955) (lf 3211559)) (node (node (lf 120958896808090) (lf 9372026947921477763116) (lf 120958896808090) (lf 120958896808090)) (node (lf 99135754527527676485877768) (lf 7748542312855034740744) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1908935) (lf 3375457)) (node (node (lf 11879686285) (lf 9150666024534118629430) (lf 11879686285) (lf 11879686285)) (node (lf 999913480378695822) (lf 7748524306153106620438) (lf 999913480378695822) (lf 999913480378695822)) (lf 66528440148023) (lf 918813493921603600))) (node (node (node (lf 42334217805837) (lf 1080973869248479299) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 1157507577135939598) (lf 3825655861) (lf 3825655861)) (lf 135804653068487) (lf 3293443)) (node (node (lf 1243039680132513813) (lf 9371783744745506291740) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564861) (lf 891820487016497220) (lf 1564861) (lf 1564861)) (lf 8389369941) (lf 3195187)) (node (node (lf 1315079681447624741) (lf 9297996778346138517550) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8560262142083443769480) (lf 8560199054298754662412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175145129) (lf 3244399)) (node (node (lf 1450033) (lf 9298239979323086733370) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 7748542322750639390746) (lf 14027432137) (lf 14027432137)) (lf 113643749955258445950812216) (lf 927825091357073432))))) (node (node (node (node (node (lf 1204357) (lf 1134990677303123992) (lf 1204357) (lf 1204357)) (node (lf 7583703085) (lf 9150512912042392404040) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 7453376408669798318116) (lf 16174948497) (lf 16174948497)) (lf 136905641238745)) (node (node (lf 112710479093899) (lf 1080977167783411779) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639541) (lf 1157533965415399438) (lf 8120639541) (lf 8120639541)) (lf 9076798002144061571222) (lf 3482023)) (node (node (lf 152837888065559) (lf 8855392004271011168284) (lf 152837888065559) (lf 152837888065559)) (node (lf 1548465) (lf 1157552660737228868) (lf 1548465) (lf 1548465)) (lf 14832853197) (lf 3359031)) (node (node (lf 95119098552453) (lf 9150485876150976970798) (lf 95119098552453) (lf 95119098552453)) (node (lf 1486237360290619458) (lf 7231871352502177021966) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 132506789159081) (lf 3457393))) (node (node (node (lf 11208351879) (lf 783718698635870248) (lf 11208351879) (lf 11208351879)) (node (lf 168228903354419) (lf 9150666037728258162766) (lf 168228903354419) (lf 168228903354419)) (node (lf 46734814781461) (lf 7305793456577180106802) (lf 46734814781461) (lf 46734814781461)) (lf 140204578660539)) (node (node (lf 43433863553039) (lf 7822122127965194256400) (lf 43433863553039) (lf 43433863553039)) (node (lf 67623924949019) (lf 1157516373765963798) (lf 67623924949019) (lf 67623924949019)) (lf 16711885015) (lf 3522833)) (node (node (lf 84628054252200188107210760) (lf 9297942731852075089960) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 117111478853765) (lf 1157560357721391178) (lf 117111478853765) (lf 117111478853765)) (lf 14967070927) (lf 3457353)) (node (node (lf 100617059360903) (lf 9371927869829187059758) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980293) (lf 891802890870751252) (lf 13758980293) (lf 13758980293)) (lf 201219084517422) (lf 3449251))) (node (node (node (lf 110512261111943) (lf 900815587818102830) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716973740197) (lf 9372063014101892137072) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070630109380) (lf 7748542345840383574084) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16980549853)) (node (node (lf 1187857) (lf 8855139800492854706200) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 1157559254988521498) (lf 12685107381) (lf 12685107381)) (lf 67626072694811) (lf 3293467)) (node (node (lf 14698373275) (lf 9298113868637915480104) (lf 14698373275) (lf 14698373275)) (node (lf 14430101703) (lf 7231799291609604079624) (lf 14430101703) (lf 14430101703)) (lf 1827025) (lf 3293523)) (node (node (lf 8560118005452542083208) (lf 9371846809433940754486) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858300615) (lf 1107996566926999572) (lf 114912858300615) (lf 114912858300615)) (lf 139104933028053) (lf 3383707))) (node (node (node (lf 9597722763) (lf 1080962874132160564) (lf 9597722763) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 1157503178955145228) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 9002956972751445442630) (lf 119311441748167) (lf 119311441748167)) (lf 1056881)) (node (node (lf 12013723795) (lf 9372026936926361485336) (lf 12013723795) (lf 12013723795)) (node (lf 17114325179) (lf 1157559255793827878) (lf 17114325179) (lf 17114325179)) (lf 120410684874907) (lf 3424553)) (node (node (lf 14966513807) (lf 7600878309163263246382) (lf 14966513807) (lf 14966513807)) (node (lf 110514274869385) (lf 909804095509004300) (lf 110514274869385) (lf 110514274869385)) (lf 135255501095078) (lf 3514795)) (node (node (lf 3288719399) (lf 9371846811632964010042) (lf 3288719399) (lf 3288719399)) (node (lf 7583965263) (lf 7453223280784909303834) (lf 7583965263) (lf 7583965263)) (lf 17114800375) (lf 1116971880478695440)))) (node (node (node (node (lf 80273610948740) (lf 783712101566103580) (lf 80273610948740) (lf 80273610948740)) (node (lf 11879702701) (lf 9298113886230101524552) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846519874) (lf 8560199067492894195748) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 9445854497302006923448)) (node (node (lf 112710479126669) (lf 1117009263874179139) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639145) (lf 1157559254183215118) (lf 12416639145) (lf 12416639145)) (lf 5973401673) (lf 3211529)) (node (node (lf 12282175639) (lf 9371927859933582409756) (lf 12282175639) (lf 12282175639)) (node (lf 2105521) (lf 909835981346619425) (lf 2105521) (lf 2105521)) (lf 16980353237) (lf 3440961)) (node (node (lf 98967322140804) (lf 8043708253324154880046) (lf 98967322140804) (lf 98967322140804)) (node (lf 120410416439435) (lf 7231925395697705566222) (lf 120410416439435) (lf 120410416439435)) (lf 16980517037) (lf 3178869))) (node (node (node (lf 13356032135) (lf 918826688061136936) (lf 13356032135) (lf 13356032135)) (node (lf 102816485367955) (lf 9372081009808703979598) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632852) (lf 9076680887656518287410) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 138555311210682)) (node (node (lf 9731956871) (lf 9371720687753653223440) (lf 9731956871) (lf 9731956871)) (node (lf 138001528610971) (lf 1157540563022135318) (lf 138001528610971) (lf 138001528610971)) (lf 14564368537) (lf 3293461)) (node (node (lf 118759605084310) (lf 9150404808059149271080) (lf 118759605084310) (lf 118759605084310)) (node (lf 116561655931012) (lf 1157560358258262098) (lf 116561655931012) (lf 116561655931012)) (lf 17114587351) (lf 3244363)) (node (node (lf 22542605918217) (lf 9372062977818008420398) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432133) (lf 1044926379994693652) (lf 14027432133) (lf 14027432133)) (lf 13577380161131920359472) (lf 3195259))) (node (node (node (lf 110511187370117) (lf 963865983540813870) (lf 110511187370117) (lf 110511187370117)) (node (lf 1098981675520925874) (lf 1157503178686709768) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48934106587207) (lf 9224281871739832057924) (lf 48934106587207) (lf 48934106587207)) (lf 115457138711704186634616894)) (node (node (lf 82208726765350394861289480) (lf 7600842268271616311320) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058221) (lf 1157533966891794468) (lf 12685058221) (lf 12685058221)) (lf 104576584825608357357961242) (lf 3178789)) (node (node (lf 1286173) (lf 9371909852132142661672) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 7305793433487435923464) (lf 44535120453701) (lf 44535120453701)) (lf 2105565) (lf 3473749)) (node (node (lf 163831125229612) (lf 9298086854736732602422) (lf 163831125229612) (lf 163831125229612)) (node (lf 113813078204559) (lf 7453286328980669349910) (lf 113813078204559) (lf 113813078204559)) (lf 138555110105268) (lf 702640711203520528))) (node (node (node (lf 13624270987) (lf 1116992771199623222) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418967) (lf 1157515273583230988) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 9076743951245441122378) (lf 119311441649815) (lf 119311441649815)) (lf 2105585)) (node (node (lf 14161436819) (lf 9297915703657241051164) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 1157536166854606898) (lf 1564847) (lf 1564847)) (lf 8191345281055680184474) (lf 3162411)) (node (node (lf 122058542629014) (lf 9371765740242601426990) (lf 122058542629014) (lf 122058542629014)) (node (lf 128107132035269) (lf 7748380185467472363532) (lf 128107132035269) (lf 128107132035269)) (lf 62129453998121) (lf 3260771)) (node (node (lf 3154436111) (lf 9371873833230728282170) (lf 3154436111) (lf 3154436111)) (node (lf 7583965257) (lf 7305793443383040573466) (lf 7583965257) (lf 7583965257)) (lf 16577650871) (lf 774702703288090648)))) (node (node (node (node (lf 11074117765) (lf 918820090991370268) (lf 11074117765) (lf 11074117765)) (node (lf 11879686313) (lf 9372026963314640552008) (lf 11879686313) (lf 11879686313)) (node (lf 120410953375891) (lf 7453367402570055188518) (lf 120410953375891) (lf 120410953375891)) (lf 69827377979451)) (node (node (lf 112711552835717) (lf 1144031961552699459) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622745) (lf 141298384551956) (lf 12416622745) (lf 12416622745)) (lf 8120901717) (lf 3260685)) (node (node (lf 14429642899) (lf 9372080982320913285148) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 1157552660871446598) (lf 614467) (lf 614467)) (lf 16980353181) (lf 3342661)) (node (node (lf 1324087980348211239) (lf 9371873826633658515502) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119860593516682) (lf 8560172033800502018062) (lf 119860593516682) (lf 119860593516682)) (lf 16913399980) (lf 3211639))) (node (node (node (lf 40133852274697) (lf 1116985074618228776) (lf 40133852274697) (lf 40133852274697)) (node (lf 102266796662930) (lf 9372062998708729348180) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510330785989) (lf 9224263847445717893170) (lf 121510330785989) (lf 121510330785989)) (lf 68727329235005)) (node (node (lf 13892722831) (lf 9371846788543219826704) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029082) (lf 1157562553255018518) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9150562459341049888920) (lf 3326231)) (node (node (lf 50031738724379) (lf 9371783751342576058408) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468216364308684866) (lf 1157562558757945448) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 2089183) (lf 3440973)) (node (node (lf 89464347826477860678582280) (lf 9371900851529957670964) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13758931085) (lf 945863679390810132) (lf 13758931085) (lf 13758931085)) (lf 1153054011328954544) (lf 3309947))) (node (node (node (lf 110512261177481) (lf 1135002771931029550) (lf 110512261177481) (lf 110512261177481)) (node (lf 1499191) (lf 1157522969896304648) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 9224317900536851087428) (lf 65426781003847) (lf 65426781003847)) (lf 1153061709118619838)) (node (node (lf 79724190736521) (lf 7822320290746845429784) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091053) (lf 1157560355171254308) (lf 16980091053) (lf 16980091053)) (lf 121510733439131) (lf 3309861)) (node (node (lf 85837127663781805736280076) (lf 9372080988917983051816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 9076680864566774104072) (lf 57729259970569) (lf 57729259970569)) (lf 1153043565163249872) (lf 3211609)) (node (node (lf 1417261) (lf 9371900852629469298742) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 8560172038198548529174) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023543) (lf 810727102260609040))) (node (node (node (lf 24740957921293) (lf 963872580610580538) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076626847213796245654) (lf 1157559254048997388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135804116164807) (lf 3227907)) (node (node (lf 46732801187861) (lf 9371756723147742019612) (lf 46732801187861) (lf 46732801187861)) (node (lf 1056825) (lf 1157560356110778418) (lf 1056825) (lf 1056825)) (lf 6241869901) (lf 3309867)) (node (node (lf 270361) (lf 8043618181331607306286) (lf 270361) (lf 270361)) (node (lf 128106595131529) (lf 7453376395475658784780) (lf 128106595131529) (lf 128106595131529)) (lf 1621361843598065704) (lf 3211625)) (node (node (lf 104465417232526) (lf 8855419042361449857082) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448521) (lf 7453376403172240179226) (lf 14027448521) (lf 14027448521)) (lf 66528440393817) (lf 837753098071392280)))) (node (node (node (node (lf 10134560903) (lf 1080949679992627228) (lf 10134560903) (lf 10134560903)) (node (lf 16174686377) (lf 8855401038958056620110) (lf 16174686377) (lf 16174686377)) (node (lf 119860996235410) (lf 7453376409769309945894) (lf 119860996235410) (lf 119860996235410)) (lf 1702428837122097210)) (node (node (lf 7527046280383705464964) (lf 1144046255204073539) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622809) (lf 141301337702420) (lf 16711622809) (lf 16711622809)) (lf 8120901657) (lf 3408145)) (node (node (lf 13745439023113) (lf 7895990182247599030312) (lf 13745439023113) (lf 13745439023113)) (node (lf 1459208065542299714) (lf 945866977925742625) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 8523604059) (lf 3342663)) (node (node (lf 96218610196615) (lf 9150548926545760272430) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912724082885) (lf 7748542316153569624078) (lf 114912724082885) (lf 114912724082885)) (lf 8523751503) (lf 3342711))) (node (node (node (lf 1188989886728896521) (lf 918828887084392492) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64324987412501) (lf 9372062999808240975958) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 8560181070686570725444) (lf 134705007206597) (lf 134705007206597)) (lf 14020102025498824769596)) (node (node (lf 11745222791) (lf 9298239956233342550032) (lf 11745222791) (lf 11745222791)) (node (lf 4094124085) (lf 1157533966220705818) (lf 4094124085) (lf 4094124085)) (lf 52232909905947) (lf 3473689)) (node (node (lf 120409073885339) (lf 9371846801737359360040) (lf 120409073885339) (lf 120409073885339)) (node (lf 13893181639) (lf 7748272096877392019464) (lf 13893181639) (lf 13893181639)) (lf 729169) (lf 3162451)) (node (node (lf 128104447385737) (lf 9372080995515052818484) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 1098987168514752532) (lf 43435743043599) (lf 43435743043599)) (lf 66528305913909) (lf 3416479))) (node (node (node (lf 7379454313395251101828) (lf 900818886352986164) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239992635415) (lf 1157540562082611208) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907479) (lf 9002920943954426413126) (lf 65427317907479) (lf 65427317907479)) (lf 2105473)) (node (node (lf 936845489248256140) (lf 8855364980474223640600) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8523341879) (lf 1157533967026012198) (lf 8523341879) (lf 8523341879)) (lf 138003676356819) (lf 3227943)) (node (node (lf 990895282651873420) (lf 9372080991117006307372) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 99135754527527676485861384) (lf 8560199052099731406856) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1908903) (lf 3408225)) (node (node (lf 12684992677) (lf 9372026953419035902006) (lf 12684992677) (lf 12684992677)) (node (lf 999912930287337614) (lf 7748542320551616135190) (lf 999912930287337614) (lf 999912930287337614)) (lf 69826975031351) (lf 927820693310562320))) (node (node (node (lf 1207006483456327693) (lf 1117002666804314179) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3825655849) (lf 1157509776159227918) (lf 3825655849) (lf 3825655849)) (lf 122609976533143) (lf 3318163)) (node (node (lf 1237015) (lf 8855337961075482624028) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 1157533969039278148) (lf 1564857) (lf 1564857)) (lf 6241820701) (lf 3277107)) (node (node (lf 160531650773029) (lf 9371783754641110941742) (lf 160531650773029) (lf 160531650773029)) (node (lf 8560262142083443753096) (lf 9002920912068589207564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16712016073) (lf 3285391)) (node (node (lf 3288719401) (lf 9372026955618059157562) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 8560199061995336056858) (lf 16174948557) (lf 16174948557)) (lf 113643749955258445145505848) (lf 954846689523949592))))))
set_option maxRecDepth 524288 in
private def p26550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b44f0856b138e15b449985690cd615542a985971ace35ae1bc8d698cda19ac187830d0b9e15940c281c29acf19bc33585950cd2277c33689e10ad6271c6aec3230b99356e0c2824a964b2ac42308b16958f2a942fa8aa093a304dc30c8aca92b72cec1528af48cf319ac337830f061233aa33bc66f0cd6165a000c6690612153c0b088fb0aaa152453b8aa302a22b1c4ad8d5d0002356c0078b1900da01c454783d7164a0efc4e84001954619a4184854f02c223ec4ad8d5d14ee21c42aa830f061a359446a80f11366000412786770cf208dc37982a103a6075c03b818d1166010c0714d658aa60c34097801f0265357e53b86691ac6357c47d4d638a9e0c240b04d6182c223ea6afcd5f0cd2154c186830901d60394127812f154626cc07888d49abf2b1c0a88aa29ab719a42a783091546058447d8d5b001e256c6aec6690aa60c34662801313ae04cc07988d492b729dc334830f0612256c56a4d5b8aca356a4adc1e303b2256a6abcae71aae35646ad80ed001d356e5738669061e0c0c0368a8f03e207a44b74d5986120c0c58282b69aaf19a42a9854f061a0c246ab8013198a005c0998aa302c2275c46a80f311f5355e57a8669061a0c2456a824d1366355611d8aa29aa703ac11b4d51877a2c726a7c66f0cd61652671cce3081d1d0e64987429a9b15542a9801900220dfa64dc66b0cd2326c3144d4b84be33026a4c1d10de619e4650c76d1941351e076806d001d351612081829a8719a4299855682870b940a181709a83085c0c281c08ccb1994248851b0a8134ee1fe8d3a9a7f0c0c2a481709a73142c69c4d3d883a13ba69dc32306f534e629385569a6f12ac2224d3587ee149c6978d270aae0e24699c4ab066134c6191850d077134be28285070661349e1fb8d270aad34b60e0855f039534ae0c281ca9a4f0d8c1eb47658682003a112c2db04491d2e0cf81f08e77145404c815e8d671504216875f0f7e1d2a15fc6890eca150213ec7670e75090e3d886b2844b0afc13e822505f6349c1214d29839200bc1be4d278e0a1efc3864d258962183a537c217059e061453783109a47085c167818503c52b6656c83109a4304c42a983109a3f0614167824c9a3b12ac1fe8d1b86460dfa68cca970621345e17082b29a2b1b14689c77f0de932ae1c18cab03a505ae172816a8063158c2b08031001d1a6e05584558dbe1e6434d445188aa11442a04d118e861ece3cc87b28ea71f1c3a94d0f8f8e1cf2686ccab0709327664e81988d6b1b843bf86b49a1719bc3358669145e168451441418a9e1524181814109e203a40b74d098a9e152407780eb09e133e667c83369a0f1d6c38e47498bea2b1a340c6e5081e1a043a44d0583d20752681cc830db534060338ccc99ff074c67ec1d70b2d32a61dd8ca899e719bc3368cf28e2f1a0438b4cfb870e32ac0ea4ccb8d021b9238fc6e506761a0438f4cc19996067265ac261198232d267cc71d0eb61b8a67bc015065933d600a800e93bb19bc336856f0ae22772678c31919e133ce2b78571147533c622b8cef8676103c38d87b10e812c163358669160a18a2676c44513ad331e379817f0cf21b4a644c6810db12c162a78549193613bc33586690c560a846448c7b0de619e43b68b050cde19ac66c4b05998e2c12644c66b0cd232243154ceb83c6165a673cc830ddd322618c82a119111aa63d686a899bf054409c49cb8b4a16844e5476f8cda19ac18c8cdf081e103422684230b9a339c11586ff0cf61dbc674c3190ab1339e336866904ae09842f88b3899bf0c64336866b0cd2154c2a787410e8e19d433f871b0e0208ac114825704c208e42e78b390ac2156c2f88b191666113419c834d06a20d545848cdf14c5339600f800e99ab0c642de85bb045233542064ce38ab21dbc3bf874499c319bc336866b0cd2291c2de8a4899bf005466ec445065d336e1c48594939b19bc336866913c227742cf89cc99b30e9c2ca4cd78632103c1158cd58e8e1d6c3804cd383de067264dc66b0cd2139464d862a99a3098465c4ccf877a2c6a659c559196608aa666c019001d332e36e86750dfa08aa664c0f51545331e1898558998b154c2a7801b0895330e0a880fc9983067465fcc7d0df932f611386fd197719d436e819a9973097c55a4cb78876173265ac2610455320e3d686ce8e5f320c3974cb38ede32c63bf86fe995f321c0e94c9b8542326a656c5df135d0e1618b83849937326c3b686790de631ea64dcc9b0ac231e42ac4c9b83260c0c18781f30ab20c5c0f58c9a849319b433582490b9d32a664783868ee315641de877119520e1a655c6f719531d6c3984ad195a206c45914ca78de219d436e819892a319bc336866912aa25442d08924991f323c3974ca5846e328e12b819c99430c5c2ac4c9f833a327633986dc9937064c3368669061a0c0c593855918f2216442a8c9b0bb209e423c884e993719b4334884310b2176c42a467d8ab21dc433f867d000132660338c97803a003a64ac067001d19ce33a867300011dae2ac833b0ed61ec438d4c858ab232140ea4c938f321bca640cc8103a932460ce86790dbd323e33c876d0ab13236336866b12c2264c2de8994991711e42104c8998f6321e2ac8c858de6320e3cc876c9903067463fc6f118fb1ec436e4c7b83d6075263cc315062e2c4a63bc1eb15c5) (q (ReplayFast.packedGroup 6 0x5bc0368715040e23dc12480eb046e051c4ac88b108421224014800f136e2994132856514a926de18783090022258e0f1867692b315241818173069a19bc336866b0cd2154c187830d061217c42b0855b0ac612140e1843b11f600740308909802233aa47dca5b14b20d4453048f780da03fc000866d0cd2154c2a4830d0612092c31b88f70be215842b1848501da003c00e8a5704be295247bc06d116203b4007801d004e295c52a826114c922c6337866d0cd2197c2a9854f0a92110c243831b147a28fc2b588af8c020d7c3d487278f121c9a103c66d0cd6173a101c0ff0a920c0c0b9800101fe040426782030cd215241868309060605bc10380eb027a093c456890901e226da456c0f501e623da103c3030a9203fc0b7806d000204042678203069a0c34184820704aa18dc007801d0052009c52d8a5504ca0cbc5328a5906a2156c5304637831619da103c00101fe04042678203060615240b78637050219b43348207146e03d44de420781fe0004334865f0aa615242b588ad040e16bc3c286850e4a1e941af835d0bfe10ac19985d7091228c2456cb330ab608cc59c826315e918de036866f0cda19ac334854f061a0c245248a47146a16ec07a80f314c626ec489801d04aa058409e8017001d133e33786690a920c0c1f783f107ca230451580b702e5080e2a9854f0896111414085490606133c0b985530a9e112c18d84450cde19b43348549060605bc03680ed13660d7c39386870f5218dc5238203041a26bc05a88c28c6f154c2a78445060615240b780ed00da19bc334865f061a0c2430085ff0bae081c51e8ce1091226ec0148255198a003a103c66b0cd2080c103820b041a18dc2de88c5016a26c231bc669061a0c2431b80b5116222bc59688ac8c6f19a4186830912c625645968928899f152418184cf02e518d639287a70f09133e052840b06360a040bb866f0cda19ac334865f0a920c0c0b7813500da03b44d9835f0e421c94393868d0d0a1a1c3ac86a10f0a1ea406985af118229245238a3d11f602dc30084110c6a18dc5158a430a3a133a4d9c66f0cd20c3c1868569138215ac2b889b312a527062b4866f0cda19a4187830d148e15bc4aa89b392de009c007801b002a072a4b7c30f061a070c0e489338026325a47dc0a5050205dc33786690cbe1a8438780d305f6230416e80b513592356337866d030a162a459c68b0dd91ebe2a9830d025e359438bc0e7001d1c56336866b0b991b66072800e8d9f0c8c225467f8aa60c34099417d841a0fcc06a40018cd219b44f0866f0cd6154c2a7859502fa000424b849b13ae271c19184428cf708341f985ae8ceb0b0431f400182fa19bc33585950b2e19a42a783090cea000447d809902c1000600086690cda278433789df0cd6278c32f8553061a140c162863f08821ef417a828905161a0c49988d50f0604cc2d7805907de271a33ac6690cda278433589e30aa6153c2dc85bb19d9110616285030c0218fc3d181e78f7e1ef20bec66f0cd616542cb80010cd219b44f089df13c6197c2a7830902fa24cc144820b0882079c30087a30f4a1a0c34287bd0f0a16bc29e83f30c7e22cc16280911ac1079e0f3817b0cde19ac2ca85970cd219b44f08553061a124424b849b093e276c4eb89c711aa104c0998d65009e003c044867883cf1104334866f13be05f4499820b0cda278414480010cbe154c18681e70c0214fc24f85af11aa1e14099868500661b9c0dc44418cde19ac2cb81d70cd219b44f089e310e20c3418485b90b7a26cc12780ef046e0a8465741e78cd219bc4ef820b0cda2784144866b0b2a165c000865f0aaa0c3c3d287a90d0a1a1c3c286e90b5e06e41f9803311660244071417d8cde19ac2ca83990b2e075c000866910e219b41868309035a079c2e685cf084610ec11c8185049603bc11b82a10882157c2ad817d061e0c341848303159a2b5c64d867515b105f60be86cf0dae19c433f86db0e2a0c840cd8adc88832b4c583867b02f9079e33484410cde19ac2cb830d0612079c59689b28cf71b6438b83208ceb066c36e86e10cea19ec3d7879b0c42179425c844d0841079e334866d13c2271c24d866f13be0fbc335800113c6197c18783030b7a0a1c59986010abe1e9457386850f0a16bc0f381f312dd11062c186690cde19ac2cb85951382000433689e113c60c3459985bd1366347c0778440938319b433585550aa6173419185831ad50006334866d13c219bc4ef866b0aaa154c2b4856d0ad624cc4e380010b2e16542e68d6912b70c8c1bc40018cd219bc4ef866d13c215ac4e3856d126615a42aa8553061e0c3400081c90aca0df2000cd5f0cd219b44f0866b13c619bc4ef856d12660c342cb8d1f136616f457a80010ad6271c0238d5503762b9c6ab8c9b12b627026aac6690cda278433589e3136616f46aa4d6795ea35566aa8ad49abf0004334866f13be19b44f0856b138e15b4499856901de08cc220c66f0cd60c3c18685970b2a06140e5804700a2003c0448d22800319a433789df0cda27842b589c70cd6359c2cb859508820edc191866b0cd2278c33689e113ae16ec6af8000888319a433789df0cda27842b68933061a0c242208b2d830a0952361c68b0d851106334866d13c219ac4f189b30b7a2cb42a9854f08822c244eb84271545359e334866f13be) (ReplayFast.packedGroup 6 0x2b1e334866f0cda291c2ee810f00010436334866d0cde291c086810b147a17740004aa5809e013449f47a1850e05d424f80f102491c3e5638aa28d7b05dc6b642c18cda19ac65b425d81ca033e034800e81971e9c35e40af9ac202bc334866f019605640078019002e35f4473866b149219b452385530a9e0c3418480cf15b105662a48303022b039c6cc40cf81960924187830d0022033c59c81ca819f00640088d7d0aaa154c6ca40cb9ac202bc33786690cd629243368a47061a0c2418180cb019e09d408a800f002e092c4dd85bd040e359a067c563019d045e5848b188197033c2b180011ac2033c05786690cda19bc5238d7d11ce0a2c24f817700ea19ac524854f061a0c2408b800f002e1e8412585dd137628f455280ff01960574489850301e205644e38124819703fc33586690cde29241848d61015e045c007830d002e092c4dd82c10f4200443368a471afa239c145849f02ee197c2aa830f02c603844608ad7024a2a6453d8a510d7a097406586850e1e0bea56bc66f0cd235840578117001e0c241868017049626ec6be88e70cd603c44898093012a1672552c5530a921594244470794c6047c55141178cd219b43378a470aa6152418187070bba28f408b8487115b03b40b747078cd219bc6be88e70aa6152438380e501da2ad42438d9c8e0f1524181870702dd04f62a78309027a05723d0caf70cde19a41868309002e092c56b8aa5047626ea383c0ff019e064c334866d0cde291c6be88e70516127c3358a490cbe153c1848303115a05742dc89130bfa140c16287a10f461a3434187070f7a09a431d82db0c260adc4ff40cf815e19bc334866d148e365c0678d61001e039c0728115022e000451e85f10bba2b245748af7160a356459e82a713fd294e04280830b3922b633586690cde29243368a470aa6153c186830901ce03a4072824f088a05744dd8a35115a16f455140cf9b2e02bc334866f1afa239c2a4830d06120c0c0678a531b0a003c6cd8ae71b3e36641274d9f8cde19b433586690aa615241868303049209c42e68001020228f420984850ac2121a573c66f0cda19ac33489bb0b9e19ac334866f149219b452385bd0a9e0c245734d9b8cd219bc6be88e714a636140578d97001e19ac524866d148e153c1848d9b137616f46cf8ae795462b9c07880eb02ba244a6cfca531b0a02bc6cb800f1b36081a6cec1011479366e2a4830d06120c0c1258d9981d605ba6cbcd7d0aaa154c187830d002e004400c81c11b2b32bc6a68d938aba0dea56cc44b04aa28d456c89ba9b0b19ac334866f1492153c2a483090606019c034806b15062c1415c84f3152627fc30c8a4294a7152418180a502e5160e077824e819f033c181830f03e5033e55386690cde07ac4d640af819e02bc334866d0cde291c2aa830f060603840108045008624fc2c58a8d15ca07c40f489ac819f363c06786690cde23046be88e70eca160c50b803714a6293c52d866f0cd215542a483dd078628aa529c00b00120094013896f14a6156c6c245838b06033a6c1c30f06061d2a3b2c30f061a00bc2ae81c8819f19a433788c1001600240018d7d11ce05dc03a8953006a08246c78caf1b261a1435080d5019e0fa40528a2b0eca360a6c9c209006a19a4336866f148e0a2c24f81770cbe15542a986bd0dce1e9409380ff1b220df42b481b70bfe064c2eb8d849b231524181802902e5363e2a483031b1b007400f81728b07160c5184d8b82ee04a406a8d898d7a1e9c3504d878aaa154c187830d03920df46574d858cde19a42a98549061a0c0c2448279147a04040004d838cd219bc2aa830f01c223042a9854907d20fc45158a171a9e0f5c1d4837a9afb35946bd81091afa36060078d6180ce35826bfc7c70e0d35f62a9830d002204ca6bdc30d0aa604ba6bcc06f1aef01c469f4d7588b228f26b9c7ab0ece1b026b8cadd1aaa0d446abc1eb15c935560f58ade95bb07ac56e4b0994c60d4c5844aff8ade355257acb17077a2c8a47dc989132e0cd44d146758cde19b43348a47145a168c4d74159858a05621abc5bd0ce90d561ab88fb15fe0d545834ae795ea2b9c1868303156609c4532493f8cde19a449f856b1aad24fe3378669127e285a695c30f061a34aa52ac56d14a935be35e87a70ec11a1e34386a29adb04a44e381588dfb1bf43d887969ad7098c0004d6180d234fa65cc30d06061584139435791f60d5c65c4d5f81c623026abc57112a524fe2b6893e9aab00e45304d2991d217744714d1f8cd619a43368a4b0cde29242aa855306fe286c2b5803714c133b6336866b0cd2292c2ee8a4099c315241818172999326c42d18a2e998b0c3c1868309060600840158d2099730d4c58b4caf8cde19b42c58669148e239c4a98a170ae200ec5304c9795ee32e45744b39861e0c342af81c095b316f46644acd86ee0cb2532c25f0001295e024804b0b151a2e34586a694ab00d45304a37804a0382050c555061e028c050806701c128c62aa8553061e0c340238d2893c3098400049df8c562cda4edc4910c011cbe2ac872f0705275e076844491ef19ac33788f70b39271e36487bf0d7527063378594937b1a1c3c349b78b7209524acc49f088123de187830903c522c6337866d16662b540df858a8407080c2dc80ff0002133c0808281023a154c2a4830302e6))) (q (ReplayFast.packedGroup 6 0x5d41f88157021202bc2aa830f0646285c1438203118208b406f89ff003a003c03080ad030a26b40e6895c87e319a43378033040228d41ab88e70cd6292428182c5048a19b4523849f0516055407889bb029e042407f865f0aa6153c2a4830d06120c0c36486cd0d061a2439187c507e216e4222844b049e0c6c0778d4f0646285c101863d045a184c4ff8619148613cc2678173028a26cc1af43f18d9a1a243e286690cde2b5a0aac17502a9091608480ff0a920c0c1224201821203fc2a483030402091609a816e840319a4336866f148e19ac524810901fe0b142818553061a09120a7c10901fe19ac334866f14920b14281866d148e154c18686cf026a0804019814f146a0916122849702ea0a2c07981558252271c0aa414f84021b3c3378669029e290c27380710212154c2a783f1088603fc2a48303002a003c00e817287e313ac0a042018d9e19bc334814f148613ac0a08200840b09c400042018cde19a43678135040a080451a42058cd219b43378a47061e0c0c184830d021203fc69088e70516127c2aa80af01c623043358a49058a140c0ba865f0aa616ec079895302aa1a0c36586bb0f461a1409486010e9a00dc2b48431142e0c6c1bf42018cd219bc08486cf029e290c27380710402003c102810901fe154c6c883219a76353a102c6690cde0c3c1818309061a03fc69088e70aaa02bc07188c10aa6152450b8caf006e1d9452f84851aea296a100c4230cd219bc187830306120c3408480ff1a42239c2aa80af01c62304367814f1486139c44f8201142e00dc5268a5f00f210346a7873f040a19c452c8713064108062a9854f064e110a0a7c6cf00e2042407f86690cde154c2a4830f061a0c2418184b9029e14e429d851d0a3628ac51e8173014a02dc06180c1079e23044d684850912080407685d7001e107c2b183f11a42156c6c343f1821203fc0ba86690cda19bc523865f0aa6153c1868033002a034c097844b0d42239c2dc868505161e942fe414f89721b3c038814f0cd619a43378a4907e227fc0a6861901d613421f8c4b90d9e01c409a810901fe02bc33786690cd6154c2a7830f061a0c24382870d025e0fc447380f3146a0e541d3844b049233aa386c30906060ad21f8c10901fe02bc33786690aa60c340978a6907e2239a138c30d060609c42b1827489a31b3c09a83810cd619a43378a49058a140c3368a470cbe0c3418484d10eb21a343dd863b0b7216f412789ba8e0b12e433586690c511b3e08480ff0a920c0c0b7469f845a0ada1f8c6690cda19bc523828b093e19ac52482c50a0605d4057865f0aaa0c3c0aa86c90d061aec3af81290a8200cc0668d5e86af042407f8d7a848b04bc47342058cde19a400a83250652285c51a83f115490436337866b0b39042633586690cde292416285030cda291c32f830d0612042434187bd021a0d5c31f89b7137504366a7866f0cd219ac524866d148e0b1408486830f7a140c32f863f0b7628d42dc810d0aa6153c367410d82121a0c3de866b0cd219bc52482c50a0619b4523865f021a1c3451a410d82121a0c3de866b0cd219bc52485030cda291c32f8245040a1a7c0864205840a004c057866f0cd219b45238555061e24fc2c58ab114ea007c0a8805f158a037c03686d88d3f061433b4245840a05ec08486830e0a19ac334866f14920b143368a47048a26ec56c85b90d3e06fc33686690aa6153c1868309152a093c222870f08f609bc2f8469f8cde19b449f858b15410a1e3378669018e01dc17d895c848b16f4143824485f7004c0c2805f1aca0192102c1090d0619a43378ad90b72081456386690cde155408486831a9e254c51a855305f6346a102c66f0cd2254c51a85530a9e1a7c102844a95b319bc33481090d061ef456bc66b14920b14281865f0c7d1a7e334866f061a154c09988e701e226ec2aa830f015e038c4608a17195e1a7c0c2807712b92b1e50b8aa58cd219bc2aa830f015e038c4608553061a04cc528803711cd254e334866f0f7a19ac52482c50a0619b4523865f0e1b16ec31f43f18cde19a42a9830d01e60fc234fc6690cde155418780af01c623042a9830d149a00dc1f8c13311cd0bee10285550aa6364a086c35713750426334866f02ea02bc3368a470cbe15542a9854f061e1aec3d1810911ce127c1458127024a00cc07980e3146a230401b8a17040a0dfc086844a840b0c8c6a7410d8b7215a430041098aa60c3409787a3015e19a4336866f148e197c2aa830f022228f424881091182038c56c805312a60a2456385fe821319a4336866f148e044451e8ad71376081408682890212254a086c6690cde2b5c4dd8111147a1c340ba866b0cd219bc52482c50cbe1e8c3368a470922081417d8553061a0c24099810d00262a9412a85b90c0104366b2830d0cd219b43378a470922197c18483f1001e1ebc086824f0b7217f21f8c66f0cd21524087800105b60b744ff89ad0176050a084c30d0aa604cc0198d650cd219b43378a470ebe1a7c3358a490a0605d402c804d142e0fc433280d3148602940848d3f028a003a102c0af0cde19a4104820512a6348c4ae4ad78d7619a4337866d148e1e844738ad7092228f40888d7a95b3014c02a893e95af0c34334866f0cda291c35d87a111ce154c09782870cd629242de865f0f4617f456381111479) (q (ReplayFast.packedGroup 6 0x19a43368a4b0ad62cac55085550aa6153c2a4830f061a04cc53088eb007600dc08f8957118a2ac40e58d2b01c603840c480a11a020ea40728b2309de2b142628a4481070b0418d86690cd6081c4df891702ea16e43368a4b015a197c2aa85530a9e1524186845102660df447580af0516127c03a80190bf6287405083ed0a0234ac4ab856d14aa2a845308b2b0c02231408f87a30f4a020c55887bf0f4e003c39a876101ca0e742a08ac5070212fc2778a448bf719b43358d5c88a319ac334866d1496114422fc2890516255c02c88ea88a30d9c01982c10b7219ac334866d149602b432f85530a9217ec475849f08a215b44ab8057118a08341f986850bfa175c2418a4108be28741918a3901e62a7c3418a9c88bf05d4280807901aa1a9c35187110f121da435f854108be049a342c0ad07e6083433586690cda292c24f81750f4a1eac3d387670d421b0406a812900f203cc50e83231471114633586690cda292c2fd88eb093e0d9c01982c102ea16e4056865f0aa615245508b2b0c0203cc3d287ab14721e9c3b383230ec21b0450e812707da140407f8451090a29022fdc36700660b040ba85b90cd619a43368a4b015a197c02a8059118a255c10683f30ada2cac58b86830bf61e942e687a706461a8450e807901a91a0e33586690aa615242eb84570906290233cc3ef0ad6126c45742078472081a31dc2750921109e5508b07084e2caa316c5f1031512460c589e287e32bfc50d43e78cda19ac186830907ce003c194801b049617521f3c66d0cd603ac2e68329001d081600a8367065902be0578676831719ac3348ced07e22902057c3e7015e16e4336866b0cd2197c2a9854f0a920c3c186830903c605840c5800f01ca03b4102812f0c76232447488eb0a060b1431f87bd0d061e8c33c80010ac20a0c24388e30c5a12442fe4679815e0f9c184830f03c6062c00780e50d0908161f380af06120c3c0f1818b001e0394124820506120c3c0f18249155215846688565154d18ee184830f03c6092405783e70316003c07280ed0cf2153c0b085b9015a19b433586690cbe154c2a48689000215840808487148228fc486863b01e215b44dc8d23129d1a26184830f03c61a1612482708cf32a542b28a991972299454b467182ee0a2c24f81251ae6180231dc28b12b118de2ae837e8c5b19b43348d288317062c10343f182022ad21f3c30906060f9c15c8677160a15942ae8ae50ad202b4582866d0c5a153c184815f0cd20c3c18683030aca35a45388d1902a20fc2316c62d160a159455c462d86060c2415c83e68b7b29d4562815115410f9e2a780af0cda19ac2a483e70b7a13c433c85cf0b9a105431b800e8b7b19ac334862a8a77012c0714441861e258a1f3c54f015e154c2a4830308820f9c12488f702de056438a840d001e0ca4221453986520ee21f3c3e71a7d10c62b281f087cf19a40a789f90a9e0c240af8431015e152418183e71596133c56084c3158610340b744cf879e0e5a1f3c0a50cd219ac50182c50a0627e42dc8333015a197c2a4830302de10342678b310c76131425f87bb16521a341e7873d13de0f9c1e244cf898e29cc0a88a9e881b03a4645414f881a0aa40a744318cd619a448b890f11fa1864206814f85462be2057c54f061e0c2418180af02be053c037867703c609241598431088202f426780bb0449133e1848303056602b433484cf09a3168c4f744cf8a9e0c240af84cf0cd202b420681370b462892267c669015a168c48244418cd619a431644318cd619a42a785490c5613ca206cacb054a2aea0a7c66f0cd6053c2cb43f1922a15b4478435786ce017a17dc0ad0cda19a4500856d126d053e0a78206844b19a411288f4850f2bac55c82018552074a0a7c30f06060c2405780730cde19ac2ca838b0cd20e340f18249056618b4691814f0aca32e20a7c54f0612057c187830d060607dc0d5814f040208940f58ab9048b054468c42258cd619a44d889a713a225fa101c137159508063348a6714e229e453681e902ab0aa44bf40af815e353a0a7c0ad0cd224142d188f4815f01c42aa830f00da037c337866d0cd61c546988597015e173a084c0ad0cd2197c45b890111ba279c4da8179041a03c411240af861e0c240f18d230492235417d85610aca32e400080af127e03365728b3504c22bca057c0ad0cda19a450c88c315fe2552056c66f0cd2153c18480af015a058448940ad9a9e19a4336866f148e0c3c1818309061a042407f80ad1a42239c2aa80af01c623040a7866b149203340aa85bb0b7a28d44dd8d31142e32bc01b8a4d00ee2cb44ae4155819a19a4337830f06060c24186810901fe02b4690870711cd03362aa80af029e153c1dc86690cda19bc523830f06060c24186810901fe02b469088e70516127c07188c10cd62924162850302ea197c2a985490b720b0431f87bd0d061d7c3d185fd0bae121c51e845b08be29cc52f80cd0a8102b60a7810901fe19ac334866f14920b1428180af0cda291c32f8555061a0c0c0198201146a09141ab88e7093e0a2c0aa80ad0b72353c6988a17040618fc22087bd127e1a0c3d185fd0bae068c13c415784e206aa056cd4f0cd619a43378a490a060b140198201146a09141ab88e70cda291c24f828b02aa154c2a7844501e226ec1868309049e03bc225801504aa) (ReplayFast.packedGroup 6 0x16e40268d6511d60a2c02985690cbe127c30087a50f4e1a840bb80ad0aa6153c186830902c2245c02788c5041a0fcc043809b014a00a401380d101a601dc03c8037006a257c50e8a1b12ae350469d85d4813702b4334866b009a013c4628d6511d615542a4830f0606062c0dc802d0056026a0dcc1b9019229ec08f8a7c837329a408f8a6a831719a4335804d0cda292c2dc8d6511d60a2c02985690cbe127c30087ab0ece1b040bb85490606043e09380ff02e5021e6c7804c809f155418780e3003a037a026c0530ad216e433586690cda292c32f85530a9e152418683090606021c019855f009e0db40878161122e05d402688eb0516127c30087ab0ece1b0409380ff0ab6122413c8490809b19ac33483090a9e043c0b0891702ea014c043804f06ee013401985690cda15542a9830d025e015446285cd088603a4007818b00f228746bc8d30831702b41f9820d0cbe0354352817d8ece1e2c33d410f80a6021c0278377009a157c01985690cd619a43368a4b015a154c2a7830f061a0c0c03a810f11d604bc02a8059118a255c2e68179041a0fcc144844301aa03a4352800f0ece019c37581f1036e07ac4d8410f80ea021c01980530ad216e433586690cda292c056865f02ee0a2c24f86010f4a1e9c350810f02fa2312087c66b0cd219b4525849f0516021c01981770b72014c2b4865f0c021eac3b386c1024e03fc2a4830301ae05ca027c04d00a6021c2af866b0cd219b4056866f0aaa1524187830d06120c0c2c581bf0aba173c125804f021e017406b809b87ba026a087c66b0cd202b42aa8549061e0c0c3d7806b00ce0f5404dc1f11991013e1848053010e19bc336858b037e1102026c08700a615a42dc866b0cd219b452580ad0cde197c0278a1b0b16126c026804911d62314145809a809f19ac33480530ad216e43368a4b015a197c027804b11d62314145849f013718043d287a70f0a19ea043c0530aaa154c04d80871b250286334866b11d6154c2a7830904ba057448b80f31472110c0748d80810f19ac334866d14960c342a9813311d6127c14585b900a615a432f86010f561d9c3608177014203fc093809b0f4a1e9c3b087a30f7e1cd42aa854f061e0c2418d82c1021e021c1918a1d031605840718917118a1e8401a89bf12ae348c086418b815a0fb433586690cbe153c2a4830900ea09740ae89170a0215041ce838109de291425e84c11585021e33586690136043c32f85b900a615a41868553026623ac3368a4b014203fc338854f061228e419880f3122e05740b0808701ca0f9a087c3270e290286029855d013619ac334830d0aa604cc47580530aaa1524181837b058212142ad818b13c6157c13c409d8cd619a418683030c75026e335866d061a014c337858b0abe173c6a08676811712240c540538cd619a43368a4b015a154c2a7830d0612014c0ae816100d2026c050813311d6027450d856b1542298401b811f118a2ac404586d8813b026c184854f00a605840ae80691a9a0272050c09b0612153c029816102ba01a4008809d827a003a04dc54906063634334866b1aca23ac3368a4b015a15542a9830f0136286c518837d12ae00a452a80e11189014e33586690cda292c0568555061e014c6b288eb0142026c04e8a1b01c628c446280af94aa255a050cd8f00a50276334866b00a635944758003001215542a9830f0106026c50d837d0bf600a4070809c813719a43358d6511d6020c18d866d14960a2c2dc80ad0cbe1554187856b0cf22a8401b811f118a28dc55840838cd619a42aa8553061e0dfc68f8a1b118a0d5401480e080a719a43358207137e19b452580ad0aaa154c187830d0106014c099837f11d6286c68f856b06aa231455080a114c202bc070803b023e019c4ab8ab1039603a40c4800e80a7020c334866b040e26fc48b866d149602b42aa85530a9e00cc029828b093e043c2b5856d1436255c1bc805100ae02bc4628075041a0fcc6c580f31472110c04d8d8082a7168c4d8409b861a0c2400680ef1ab6026a087c66b0cd219b45258053093e0a2c0198083122e05d42dc865f0a920c0c05086010f561d9c360812701fe043c0088d61115a003a087c10f0cd619a43368a4b00a6127c1458033122e05d42dc865f0c021eac3b386c1024e03fc3d287a70ec2020c0508b07154215542a98549015e16f453a8379162e03b40a98a1b069e1504670845d00da25bc52085630911043e33586690cda292c2dc80530516127c32f86010f521e2437487a50f4e1e1404180a1160e04740198207137e02b42aa8553061a0c244ab820b037205ec12580ef021e02bc1bc8b1714360d3c2d7410f8cd619bc008805b14a6003a029c033010619ac334891702ea16e43368a4b015a197c2aa8553061a23ac097805306f2015402c80af118a255c03a820d07e615b414480d501421a9423c876714821eac4ed4053861a154c334866b11d604bc0418207122e16e43368a4b015a197c50d83ef0ad6126c05080e900a6255c10582890c021e943d387850b5d014e334866b11d626fc0268053001e23140878d610b79043e335866900d229d4691807712bd028633586690aa6153c22184271471020e334866b040e26fc2dc866d149602b432f8553061a0c6c160808314360284019867905060a2c4f188eb021e04ba050c0ad0cd6)))) (q (q (ReplayFast.packedGroup 6 0xbc01480430aa6153c05180b100360cbc00789d7015a19ac334866d1496286c2b58ac515e619ac334830906060212059c02f00520d9c3358669061e0c3405989570aca0722058caf3005e19ac3348309060601b405840858566021206ac24f15e608fc4df40b3808a006c01780430cd619a43368a4b015a15542a7830f061a0c240d6818f031a19fc4758a55118a038c0488d010662160c69b40b185662b14042c2a31405011633586690cda292c056830f061a072c4ab856d014100be0178045010a02c41b68365015f010c33586690aa6153c186830904aa04cc04d844b137e23ac0578aa2816302140178045008619ac334866d149602b42a9854f061e0c341848255014226fc2b689570396070c1b380590162112c47580af81ea28e2051c04316662b4c3358669061a0c241268af3047a26fa042c02f0cd619a43368a4b015a286c2b580850143010c5998ad30cd619a4186830902a502162ae8044809b2a3c54685f5152100be0bd8045005e010c33586690cda292c05685550aa6153c187830d0612013446280e101be004c0508a1b0ad622c4042855d01450216197832d088a0214048800f0b060642050c0430cd619a43368a4b015a0d9c1b680570146255c2b68b32809b0114021866b0cd219b452580ad0aa6153c184804d002602840b08917015e0d9c1b6844b014628e45998aa314ee03dc2b68077137e255c0c2895e815f19ac334804d006602b41f98045066619b4525865f143615ac24d835d02fa1ca2050c033015a0fcc1068179008a0ccc33586690cda292c03a80d50d4e1c4439580a1143615ac24d835c8143011401780430cd619a43368a4b015a1524181836706da02bc0518b330ada255c02c80a102e5028e33586690cda292c02180af01662c1c2fa856116150136022802f008619ac334866d1496154c2a78549061a0c240268075002e045c50d80a31546064c2af8365152e112c54d8a39084a16fc54f89bf049e03bc007841f00d201ac58284f28327010c33586690cda292c057c5610e1d028e335866900ea045c50d830d0aa604cc47580c7008a00bc021866d149602b42a7810f122e03cc51c844b06ca028c05741178cd219ac1868553026623ac021866d149602b401b819314c602cc528404d8cd219ac1868553026623ac0bd8045008602b42a7830902c2069c48b80f301e228e44df844b009a01dc03c895f143a061419189570aba0fc2026c31b0cd619a43368a4b015a0c341818a4d032600d450d8957064629bc08640458cd619a42aa85530a9e0c3c1868309009a03844628117026605844758917034e03cc51c8321022e19a43358555061e013407088c50cda292c0568a1b0ad601145468a61019229d2022c55f0089069e5348a51019229ea08bc04d005e1524181817302e2045c12e4193893e0fcc10681790ad600dc06a835f0d4e1c443954117808619ac33485550aa6006400b837b0136045c50d410f808619ac33485530a9e0c34184813302ba23ac034800f01da03ac69b824f147203d44df404d8cd619a43368a4b015a15241818033009a15ac2b68a1b12ae034402c805711d623140bb828b093e0fcc0c980d50d461e2435f810e8147010c3358669061a0c2448b80f301e228e44df832304aa061405141938cd219ac056866d149601342b68957032606ec022419380ea02b4334866b0cda292c026856b143615b44ab805911d615a4187830d0386013c058c0430cd619a43368a4b0ac61c3a027c0430cd619a42a7830d0612058412a891701e226fa026c66b0cd219b452580b108be02c4068804f06ee0134334866b0066069c3c687110dda1e1c3c487a90cda292c32f819312ae01640df88eb093e026c30041a7815a197c2d74193836e064c022418b8cd619bc0eb859c809b00cc021866b0cd219b452580ad0aaa154c2a7830f0a7e14f41f983ed118a287406f805700aa0244047807512ae23ac4af891705120b0c35e80f30099054e5508255048226fa068c0ad0cd619a4105820d12ae015c46240b18162013e5468b170cd619a42aa85490786013a059c0430cd619a42a9854f063610ac02640b18cda19bc2c581bd008b15542a4830f0606011204dc0430cd619a43368a4b0aa6153c186830904aa112c045c9bf0b7e28e2029c4e70905013e1ee8a2e809b112c51c402f8a920c0c017802100461554187804587ba07e4026402f8a920c0c017802d02e500be056866b0cd219b4525802f143615ac2aa8549009e2a3458b804516460f5c1df8a2e809f1554187802f0cde19b42a483030b160f743a5804d8cd619a4517815301590116334866b0aaa0c3c07088c5015a19b4525802f143615ac0018a8d14c20d54064832d075229d2017c0450cd219ac0178a2e80631d9c352402f8016000c004866b0cd202b42a98549061e0c0c2d189b103f233140d3802b004200bc47589e30062022a021c66b0cd219b452580ad0cbe16e40298569009a359447581770516127c30087a50f4e1a8402780750136010c462820d07e6035401b80351436255c0228a2f1b06054a022c5550a920d041ee40438cde19b42aa830f01c20114021858a8137013c03a866b0cd219b452585b9009a3594475828b00a615a432f849f0c021e943d386a102ee02b40528087118a02c40598cc8810f08341f980d0809f19ac334866d1496) (q (ReplayFast.packedGroup 6 0x15845918c7916260f0c19b89910ad6264a0dec669005e269c30c897e837321642ac41a780da05f60528d3e82bb0e342ca40bd862e19bc335859507321cbc1e0806c817715542a4856507a901b60ae80bd00d901ce2aa854907b501b6337866b00e605742cb806f00da19ac33481d701762c143158ae1054215940e98c79190d02ee037806d0a9e0c24033815f06060ae405d8ac116520aa42a7854909e619ac0be864b164e158c57081eb032f25dc30a897c82fb19a405684d1044905760398d77151102261a8831e80e719bc33585970cde19ac03980890b2901ce0eb83810cde19ac33485550a9e16541cc83b900e605743158629054212e468681d282bb075c0ae854f00da152418483030572057c337866b0b2a0e640eb818b0e621d6c37b817d02dd062e1c0854f0a9213cc18b83850706062c0c9c5a50b4602b20c5c66f044a167c4bc88f30c36080a0bec30906060ae400681d103a6053c11b826d03d60a1a039c317070219b4334830f060601cc0fb814b152605f41c2838309860ef45458a87058215742b2856115062a4402681eb0c9626ba0bec317191d05760f28d4882a7192c593414b8cd619a4315814b0c5104f6337866b076e1652032c31719f5018e032800300c5045e16a8160821f199c105856f0b5d0436294865c81ab25b4656899e81a31b743bd8797032e169c2b685e0816731fc0e740b1880e088407040af87fa141c2ab40a3880a037a050c5cb0a1e192204ec0ef0841026e162863c811f14dc179855b0cb9022e00a8acc810f044c1488044810b129429683f70aad020e18582ff086101d611e82411761013e2a08d6f02490116254812e8087007c38b402f809e021c01780670cd619a4021801d001e021409e8916808719ac33480430aa601142a7844b1472021c01780670aaa0c3409988eb00ea245c04280f3001e2a6c528802906f62a741a98a1a80eb010c18683090cd219ac2a980450a9e112c51c866d1496022c2df89bf049e04cc47580af010e00bc03380750aaa0574075800f0052020c1bd8a1b11aa045c4af88c5011e062a045c6690cd60c342a9813311d6010c022854f089628e4043802f0612298c55180f3023e245c559815d004a0972043c0450022005c057404f808a010c3358669061e0c2402780870026078c04d895f15aa076453b40878a9e15540228d4f077200bc037804f003a19ac334800f1ac6245c042c045008619ac33485530a9e0c34184844b1472021407b80f3137e23ac3d7824e810b19ac33480430aa601142a7844b147219b4525830d06122a8c54d85bf084a26fc2c18a9e809f19ac4e08555061e038c022802f0a9e0c0c1dc806f009e00a41e780c500a315940f9404f815a19a43358555061e038c46283f3041a05e4022802f014a19b4525865f0aa60c0c1bd8a1b0ad60d5433d855f0f1607cc3b389b10d4a2b746aa835301a5011601780a50cd619a4056866f0cda197c2aa85530a9e0c3c1868309008a15a42ae8051009e019c036815f122e05d404580e3118a08341f9867b0f161d9c35280d3010e01e450e8085026623ac01b80f3143634ec51c408b86ee162c0df8cea810b00bc028804f00ce29a40218aa30cd619a42a7806d0612057c48b80450aba19b452585550aa60c3c18680e30266294446288eb006a00dc03c807712ae286c50e895f1a76348c0454051808619ac334866d149615542a9854f061e0c3418480150032006c0b080e304aa04cc48b88c5137e23ac0788aa314a216fc01b8a39064e286a027c04f001e0c340178025004e011418180510ab609e2028c6690cd60c3401780250aa6007409888eb008a157433689e30c5a154c2a4855b0911013e0428045008619ac334866d1496154c1868309009e2a8c1bb813311d6014451c85bf137e056412740858016011433586690aa6153c1868309009e0ddc09988eb00a228e40798917021e0582028c0430aa6153c22280ef082603a42ad809c809f0114021866b0cd2154c2a7830d065e11142ad80ef082603a404e812f11d5011601780a5008619ac334866d149602b42aa85530a9e0c341848045009e021451c8497014215ac2b68a1b12ae0df4023805700a2016401980d1001e2314475817907e6034c14586a30f121afc09480f501e626fc48b824f01d60572050caa10cd219ac0428a390cda292c0218b330b7e26fc0278045005e15542a9830d061210a4050824f1656006c19780ef001e00741be4085809e00bc3358669010a028c0508aa10036003c00e80251aca2984558811f11d5028e5508043166619ac33485530a9e0c34184844501de0352042c04f008a00bc05280430cd619a43368a4b015a15542a9854f0ad615b450d895706fa0c8c193804700ae00cc0688a1d001e23141f6817901a61a9c3888769088a104c20a8a41148a13dc332404f808a00bc052866b0cd219b452580ad0aaa154c2a7830900ce01b40af891702ea02142b5856d1436255c1be80570066034402c88c511d60fcc145849f01a61a8c3c486bf025203cc078804f147226fc19181850219021633586690a9e00bc033830901450116017866b0cd219b452580ad0a9e0c2401480b3143615ac02280851a02003c051c06d02be16f448b4085808a021405980430aa6153c0778cdc808b005400d8044810b02b433586690cda292c0598a1b0ad6) (ReplayFast.packedGroup 6 0xc8659b8ac505523202103c1d5062a321a101cc9704c2099455441a7967a32d457c41458cde19b4496892f0ad624aa05dc06d036206cc5408a4f0087004c021405184ae327a026c0510cde19ac0268a891652069c2b28563017631e4593864b0b2e075c0a28203035215643b687990de6073c15082a51aa62bba101cb27162619a42a9854902c62ab42448461134505165938b130cd2154c2a4819302c62ab42448144834f01b4337866d061e0c0c0f98ae103d6080c2ad85611646058c10380eb12de05740d3891b124615ac4924207955a2ca41848303056a2bbc13882a504be2592101cae103d60c3c18181f3165201b43368669164e192c05689af012e157459183210ada03ac4b78928812f154c2a4830d0606058c244827901a90136028806d0aaa154c2a4830f061a0c0c026855b0ac615840f983d5012e058c101838501d625bc0ae8341073a2bd41de8adf06ba0a840ea86f10f621b740cc81b103662b3c1038a5a86bb19bc335835d0b3e25e430b89aa873b0c5c3358669132e265430b861519f50e1618783030ac607cc2aa85490ac20f540b1855b0cda19a42a98309056a09c42f8848501da05741a0838306360ef456f8aab15da0a946a543838aaa15241ea8af505872bcc15289728407156c2b18561012e01b4337866d1aae080c075896f02ba064c161836d8b422504513857114090d4e4a089430ad624e2112c66d0cd224fc4aa4207803a004c09780608407158c0a9855b1aae01b418181630ac219bc33686690aa6152418482b504e217c424280ed12de05740f5819315b60b0c15285a113d5054e0f58aea812f0c3c18181f3062e19ac3348a9315062a1c0f583bd132e265430b8152809b0c5c028804d012e157c2b280bb040608941a981a903420db40758207046d0e0632585aa86db19a42a9854906120c0c15a816309120db41a7864b05f60a945768aa9077a05121b6cd5115f22c742a9854909122adc230826313910d4e05d85650abe19a42a98549061a0c0c0b1848901aa09d40d180eb02ba0d04325899706ba2bd21a0cb371aa20c6a06ac66d0cd20352112c2030aca157c18b8b3d166a333c11280eb02ba0c6c0d48341046d0c6e337866d132626442b58980840715942af866d0cd2154c2a481630912080c18d835301d605740c9864b145a02b45118a0b0ad62c921afc66b129a33cc50a435d927e19d21a9c66d0cd209c40c9864b000228b42ee8a22869f2ac4579864b1ad50c6e2b281630406157c18b8b35199e0894075815d06360d0615081528637342c337823703460b0c2d0861713d50b0e3368669127e28b2112c31705862bda101c5490aa612243378669167a2c746a88ab708c202f651185a1143d025e028804d0cda19a42aa85530a920c3c186830303e6080c04b855d07aa058c2448279044a02f406ac0d50636176c2ec8968863719a433680d5000217744d140bd861a0c0c0b182790cd619a46678967132e265464b861501d602f40a3898e844b058c2a48553091219a41608d5503d6064c3258aa7028b11845114097861e0c0c0f98203062e051404b831b044a0c86187830303e601b433686690a9e152418482b50c9602b44d781bd0ada13b449480ed12dd0c6e187830303e6080c0a28317044a0c5c337866906120c0c15a8af7054a25fc4bc859f02a5025e2b3802900da19bc33586690aaa153c59a864b063603ac0078321134e130c59585950b2e107c04b853886671ec43bd431b861a0c0c13980cd0001051618d866f0cd632843cc86f3028a0a8467f432181d60a1a18dc203062e07ac56d819305870a940a942c183d62ba2145c71f0339080e57581eb062e089459e8aeb062e080c57c428999fa0742143c14701790136337866d0cd619a42aa8553061e0c0c5498073152207dc32580ad050607ac0c98a83145a157c2b28a8d009a15ac2e68a0b12b61652141c0ad0cde19b43358669135e265c1de8a870aba2a34026856d125235a42cb425d8aa615240768421049b058c2444225828a081e1508c84817b0c3418180bc8407098464f41a7964601b456881b3126629720cbc013001d062e226833a82bb01b42aa855306f20df400e8cf482a719bc33585950b2e0e640eb8caa8297115c578402f8c3618640174145861a0c0c07580bd846e058c13c4051817a153c2a484f306120c0c15c866b00a22ca456082a9028a2c8c0a581970379052e187830303e606842b1815305f5051618783030abe156c0f98145164d01461848303057219bc335830f062e01442ca859707321cec0eb81d10dee1d6c3988383070a062c26481f3077a159455f41458c9606f2028c31706120c0c15c866f0cd60c3c2ca859707321cec0eb81d10dee1d6c3988383031601446a840bd83ca0c2418182b90cde19ac05e83170b2a165c1cc873b191e062a05ec54f0a9213cc5948ac1055207ac0c98ae1017602f20a1c019065902f6335866913d227bc30a89ec80db19bc3358669028618a40ae814302962c14334866b0c560a84187806d014a0c0c0fb80bd0cde19b40398ae103da157c2b281d5164631e458986f107861ec44c889930e3615ac19b41438cde19ac2cb80bd034e01c403681ed16520294187830303ee15240eb81d10de21ec438d814504062c9c32581430379080e03680bd03da0294039830f060607dc337866d0ab6))) (q (q (ReplayFast.packedGroup 6 0x11644f841098abe19bc33585550aa6153c187830d061200042ca8597074e0eb41bc81e31a4605ec0dd812f02c2038c1aa8108869f0d3c59a425d8aaa15241ee8a85054a0fb2103c563061a0c0c5498af9040e058c13a4207963a158c59e81a71662115c2a985490906157c59b820701aa06841eb8163011209721ebc66d0cd202b451f856d129d081e59e82070b42058c12ecb3d163a19bc2a9854909122adc230826313b1081e00082630849062e1848303056a0144026866f0cd215542a4830f03e6062c103827102c62a0c1ee8a8503d60a941eb4207809a01441848303056a0c3c0f9818b040e156c1f8806d0cde19b433586690aaa154c2a485f1084e00bc4bf897d12f625e430a856d0b3e25dc48c897309ce0f7424280e512dd00be337866b005e097430b89ab134a167c66d8994884f19a433682070be20134028830906060ad418781f30316156c1f8866f0cd6154c2a481eb15062b6c15284270b4227f430a89f709ce058c24243f18cda19ac3348af315ca355c152897f12fa25ec30a897709ce2cac66a876e840f0134028830906060ad418781f303160c341398207037a2bdc15283f107cd06f62a985490c96035402981bc840f0c0c186827300a20b040f5864b15062b6c000826302c62a9a0c5ca9315d6054c58e8af9040e156c1a8818b0ab62cdc337866d0cd217c4226808912d6097c212c163156d022618a866f0cd6167c19d87190b2a0e9c3d68399161a1c4c0444351966e0976337866d0cd619a42aa8553015a26bc2b584251311081e2a98549061a0c0c1398b3d01aa120c0d3c4e704b9062e0b1827080a301341848303057201440c585650ac610ac1038351055210a432582fb0346069a214c5650ac60aa4214866f0cda10c40ea86f70eb61d1c22082370352068c4bd89790ada2462220c31501ce03bc55a8b2f098e116420744318aca10c21a8c5690cde19b433586690aaa154c187830915922afc32585950b2e0e9c1d68379157a078c1a882490e922862103c42b0316158c2b2805106120c0c15c804d029e110410384288883062c215814f0aca01441848303057210c402644298ad219bc336866b0cd215542a98b1b0c9610a2218c3ed0cde19ac21385a113fa185466d89f68857062c028830906060ae4026842b0aca2c742b18b3d0cde19b42a98549088210c40d4826d0346122455b846108a3267c48f856d133910c62b28b1d0ac62cf403682371a12039c1cb8ab7077610c2220c565163a158c59e819302b208dc1368ab7086311841f9442b8aca2c7418a8563167a0c2418182b9029e2be4213842b0b423212215c66f0cda27ec2ed8cb2885302b4500856b13ce109621285948643070c0e48047032d062e0c5832106120c0c15c83850a9209bc0b7432180a2062c190830f060607cc2b48309057201b4337866d0cd619a42a78549061a053c214897d12f625e44bf86150ada15ac4bb891912e213c40e181c9008e004c007841701d209c42f84429829e062c2b08d55062a10a412b81eb19662b6a214c18b0ac2053c02883210ad20c2418182b9009a19bc336866b0cd2153c2a485f103d62a0c1f684270b4227f430a89f7071213c420b841102ba0cac6b889e4884f15a433686690aaa154c0568a011a9e15ac4f38425874e0de21f6c1930cde19a44f585a113dd0c86187830303e60c2415c866f0cd62bac0a98321029e0e141dfc257033a0a2636e87b10de20a221c2c5610cda19a42a985490be20fb411b43218cde19b44bd897918f615b4653418b861e0c0c0f980510ad20c2415c804d0cd2159c0c58a93070a29fa0c5c06d0aaa153c2a4830f06060f3c014839707260314278816f028211e4066c00f0696023429d405186120c0c15c804d0cd2154c2a480510abe15942b18b37158a2cd458b864b0552062c06681a704da1224558846113e9069e334866d1402154c2a48001046e1774073848913e9033658b8315158a0aa457980cd04ae32ca0c5c2a900da0eec0c9839703aa12e40aac6f90c421c2c3dc40cd8cd219b459a864b1402109458b405186120c0c15c866f0cda19a418781f300a2156c2b08b37158a355c5728b1705520754190831512fe25e437882570b3e1ec42f8871b03150146187830303e60efc18482b9009a19a40668051085215740d3842b084e2ae40aa8ae8884f0eec218842704ae192c2d58c910ef910c6335866915920aa40ea897f12fa1bc430a87b112ee1b746848ca488570c2418182b90cd2154c2a482c103d62ae432582a91a9e0e244fc84c715c603bc210823702321222214c669158a355c59a81558c960552028caeb167a2cdc0a9855d163a0c5402884278aa6152411b80d507db039c0778484834f01b4337866d0aaa0c3c1868303072e0e4c684823704f20094062800f011a295c07140cd861e0c0c0f98309057201343368669061a09cc0a780cd0aba069c1f683bb07e20b046aa864b1402109600085dd07e70c543b543f18cde19ac334897f12fa185466d897687db19a41f382c10c96064c4f743e78cde19a41ebc97312fe167c4bc41a795d6054c0d340cd86060c341398d57019a25921dfc30906060ae4334830f152607dc5468a7f0abe156c1c2c2a915062a440f5864b12fd0d7622b8ce2839f1ec43788cfd039d0516337866d028a27744e1856d13890d063ad8747081d) (ReplayFast.packedGroup 6 0x14458b8b2b062a115c0ea8743081d0346334866b0c5618a415881cf0a92153c277866f19b619a4335862b0562159458d8315054203420e7c6690cd618ac15885650c520a842aa854909ca03bc63c83d501a30344075415396462bd403240eb804e01b40078549061e0c3418180c502de09b411981ab0312012469640d183ca321205dc6690cd618a425c8a91150e0c5405d8a8909ca0d7454540bb862a19a4335862909721dc2044c6690cd600bc31480bb0c5501460a282250bbe176c51d859f1441012e334866b005e18a425c862b054201b42a78549061e0c34184830300a207cc044802901760ac45828ab9009613bc1e78393018a0e640ac80c70276003c362808d0efe29c434b824500fd012e334866b0c560ac45828629097213940778ae1062e32a4014806d001e15742aa85530a920c0c062816f08f210741a5804b064e0dfa05dc3030612051c159409781aa2cd2044c6690cd618ac31484b9054202241588b0515d22b7c18a809715c213945718457081e1d143bf86f503aa064c6784097862a1dc2044c30f060607cc33785550a920c341848273056613ac1ea816300a600044e5809712ce333c593405384062a9c64b826315b50146334866b005e18a425c862b05420c3c186830303e22a0c5488b05193613ac1588a8b151201cc1398a8504c2335c0f582830bb22732026c06d0cde05744b781cf044a16840a5402f809a154c2a48051005e03ac029855f0aca158c05d8257035209b40d18489028203440ae808902a609d411286150c960a1c1af424d965e116455a41538a92154c2448669162e2cd455883150c96118405689a30bca168c3ce8d07067502262a48553091219bc58e8b37167a2adc11284610112052e4a48cf3142103462a4855309122a4c5468a91150e29f4325846107ad02ee02985630aca157c028802f01d6013411b82a10176057406881a1029605040b1815304ba12e4126827584ea08943258287965e2ad422c8b1a844b19b433480ad127e08942b78a1884eb19bc1eb864b16362cbc18a840f0e821ec438d833b0672167c6798948849b2c5c59a8ab116560c5432584610499097603680c3072d09363108d11081d05ee2ed894b19e6284a0a9c5630aca157c337866d163a2cdc59e81451662115c1eb80890bb628ea0a5c5530a920932068c0eb00da009c00782330ac61594336866b0aa6153c2a4830f061a0c240b181ab091206240a080cd9a5a005422185cd04a902ee02985630aca0144026806d0cd215542a98549061e0c0c54981f715220f74543864b072e139c545848308ae03540c98a2280a700bc028804d0cd20c3c18181f300a615742b080cd15262a345418a91017607ac325825710b219cc06840cd8ac203ac03683cf050e0e5a05dc5610aba19b43348a8d15062a440f5864b01aa02b44d783430ad62622029c30f060607cc028802f01d6013403680530ab602ec4b7815d019a095c13785ef0282054c0a5817b039e2b7c58a8319193d073e0c5866f0cd2081c0e783bb066a23ec2cf8984840f2a9c22c8ae2839f0c540ce86e30dca1d6c385871d0f020cdc2d4856b0ade25420c5c66f0cda11420bdc66f0cd619a458b8ab1165611644d1899d1342167c30b81a682972c7455b814b08b22cc20a9c55b02ba01b44b78d571aaa054c63b831503d6064c553845906760f5c1af871b0c2a1ec43a0840e819b03ac2ad815d00da25bc187830303e619bc33686690aa615242f8823702c61134150848509ce0e5c1ca841f0776052c0bd818b034e06f406689a8837b15b42b78986834f19bc3358b17062a0cec0e7871a831719ac3348929124e1854490417b877603ac0368d55062a0cec38c87ad0e2605ec060800e82f7355418a839906522b746b8831e829719bc3368153163a2cdc1a88089021326a449180cd8ae2261205dc06d0aaa152454183dd150e07ac1cb83150972139c54580bb04ae09bc0ce8a7d0dc611641a040bb95162a1c18a855b151a19b433485530a9217c422684850d0202ec0cc4053861e0c0c0f98051009a0c34029827902c601b433485550aa615245498a8315220f7454381eb0c960e5c2738a8b0906115c4d14053861e0c0c0f98051005e03ac026866f0cd619a42a98549019a014c0b184890212035458d8ab5062a05045978459134626744d0859f0c2a33ba0a0c4e7084104261608d55032607ac18a8aa708c21daa029c06d0aaa154c2a48a8315220f740f580d500a60e5a066c5530a922a4c0a98b3d049a0352017c051009a01b42aa85530a920c3c1868303005e15942b081f304e604240a583cf00520e5c1c98163018a139c0a084870199052e181830d04e62a0c5488a850c962782084c5610aca01b42a985491526054c59e83cf01aa0e5c0b184e7090d00be1848303056a01440268669061a062c2b18207005e06a413a816315222a1412e864b054a25fa017c04d00a20c2418182b50316081c2b1855f0aa61524084817b034e120c0b1834f005e06840de864b05f60f5c152814b15d906f62a98549090619bc3368b1b15ee2cbc55a82a508b227cc49a856d13e100be2a98549090603540178b1b165e2ad422c897482f70c3c18181f7037a2a42084c04d00a20c2418182b50316081c2b1866f0aa615240f2825d004e069c0d5848302c6042432585a116362bdc5978ab5054a)) (q (ReplayFast.packedGroup 6 0x1cc01780430aca07b40528303061e07e42b0855d00da19bc33585550aa60c240688159166a02f41a2815d07822c9c1c983971a12003c6a6832503170dfc0098cea82bb19bc336891d132615b44c8415980e600bc021856503da012c22680a506060c3c0fc866901aa095c66986e50e161dcc07281b9027b19bc33685d90b3e26a2072c66d0cd2265c2ec899281a319b43348ae515d22bac32580ad815a26bc2b6892880e700bc021856503da012c22680a506060c3c0fc85610aba19ac33483bb067e02f45728b3501aa095c0ce86e50dba1c2c3d887810de216ac682864b0542277a025c02f014a010c2b28303061e07e42b0855d00da19ac33485530a920c3418481ed0096070c0e480230026003c0398347090e052c07282b30c5602ee0a783e680e700bc2b281ed014a0c0c18781f902ba00bc052856506060c3c0fc866903da268c336899f0cde26742b0855d0cd601cc19f89830ad62b9459a864b166e18a4026c4eb1609012e01780430aca07b40528303061e07e42b0855d00da19ac33485530a9e152402683470686121c05e8ae5166a012c1e08b23072e02ec3158b3709e203941f88119046d02ee25c82a1039e341427586f9166e1c2c32587b90c41012e2b0855d166a1594572802f014a0c0c18781f90cda19ac334830d132e264c32585db166e012c4b3404d805e02942b28303061e07e42b0855d0cd619a418689a303162b9459a864b01aa2cdc025c1a904e5010e01780a500da15542a98549061e0c0c021855f0ac60f7424181f70096034402681ed005604f408483c307262c6c06a81a3017a0de405d83a901bd04f601780430ac6012c0f6855f01a20c3c18180a503ee15242aa83dd0cde19b43358553061226444c9831b0ada0de41be891d0376165c09e81e2821719a4335862b1a1208da025c02f008615242aa80a507ba154c2b18483061e0c0c0fb804b0326057205dc5550aa60df40ac80bb0216016a0bdc3c3162d02ee2aa8553064a0de2021c02f014a19b433586690aaa152418783090606010c0bd855b01760f740fc81ed048a18ac31482a1056608940a4810902b2081c0d3831b089a2b9457985f104ae3302122c02f02f607b40528303061e07e402180bb0ab60c2415a824501ca056410380bd166e0fc41c1424586120c0c02182b5005e07b4052830f03f215242aa83dd00da153c0a784f112e60e5c08440bd8cda02f2118c66f0cda0d4a0bdc043005e029433686690cbe15542a98549061e0c34181848304e6159c1ee81f90ad207b406a8b1b15d22bdc5978315078626344b389971326113c229825904b605ec2ff86130f4a193c3d387c8844b19ac334830906060ad415984eb0c51081e036830f061a070c0e4801319c9056603685550aa60de41be801519c9034658b8b3508ae2caa021c02f0aa615240ac855b03da034422685ef090a0e140a582a1034e010c0dec3c315bd010e2a48555005e02941ee806d02120e5c25c81bd162e2c5418c8681033206cc0d88a5b00862b3a0dec3c3005d069e01781ed014a0c0c18781f90a9215541ee866f0cda26444c9891d0ada069a068c02f02b207b40528303061e07e42a4855507ba156c336866b0cd217c412b826f02ba06f40ce86e50dba1c2c3d887730de2081c31580d1078633a458a40d18cde19b433586691322265c4c9899512e6185c58e8b370ad60342103c02f05423412101c5490aaa00bc05283dd00da19ac33483970212265c4ca898f191a185459d41cf86120c0c58282b8837b081c56f4159805e029433586690aaa1524187830302b22c6c574831503e20f741e1817b035318ac1588b0482f719ac01781e9132a19a44cb8b3d0c2e321c68240bd817a06f4492856b123505662a98549090600bc052866f0cd60c3c18181f103da035412b817b02b20a24669417b8a92155401780a507ba05763378669131a26742cf89a282b32b7c22b8ae2829701b4187830d0386010c0e441458cde19ac187830903c60eb42ca410987820f0c58940898ac20c0c18682730aba0d0c23c8053011205141a740018c9600041128ae504ca2ac2075c3150515034618a8cf9033903363cc877c817719b433485530a9202ea05ec66f0cda0422044caeb166e0514028caf904be2ada026c04d048a2c6a026c2030499012e3378669017a2632017c6690cd600bc315866d0aa6152418783030096156c2b1856103e602241588b0515060334026823101ce0142026c55b0ac6158406686690cd618ac1588b0515be2b9411180d104ae09bc2f78207009903462ad856102ba158c572806d12de089456f85d70cd2184c336865f0aa615242f88145089a121416f80ff04d61c2438887cb0c9e148c1f940cd8cd219ac31582b1160a2b7c572862909720a84036866f0cda15542a484e501de0f54570896f02ba0ef4112836d00c902ee1388051890a17c2025c02f0096159404480bb02b215942a98549039e120c013855f0cda05740688051077603ac06681a9034208940a285df02f503362b280cd04da068c0a58203048b2c5422d8aaa829708940c585a10295080e22b8461155d052e337814a819b01b4007866d0cd6154c2a7830f061a0c2411981ab03120332075c6690cd615942af862909722c5c6788b2a80a3157c2b2815d0cd219ac31582b10c5212e4150866f0cda03ac0f281a90342) (ReplayFast.packedGroup 6 0x92600d8190848b039c11b408f8cd2023a09ec071027908c600a83568137198c04d42258cce16ba094c177025104960bb8124824f05dc09342078cc618fa101c6630c7107ee331863c83f31c2c38141f58e161ada0e7c70b0d29072e3ad86c683871d6c35741bd8eb61a620ddc75b0d2506e63c48738834f1e9c3a641a58f4e1c920d1c7bf0e69065e3e3875883271dfc3c9418b8efe1ab208bc7b1022d06263d88776830f1ec434741858f5a1e3a0bec7ad0ee905ee3b1854082bb1d842a041598ebe15020abc75d0a81045e3ab84a081a705e4069410f87de043a049c093022d0436334810c814319ac05041538cda34920a7c01b065d05162558d3a82830ff469841138cde16da085c66d0c210426334865c81d719b430740e58cda183206ac66d0c1503463368608817b19a432d40bb8cd21962056c6690cad025e3348654811319ac324406d85aa1cea032c7a70dcd014e11581d51a261bfa028c3df0a8e0f62023c1f5060207ea021c01506f900be3ad869c80030c3c1868309060601b401780a50086000402380510aba15942b081f90386072403282730046004c029800f01da03440f682b3029e2592028c001008601b4337866b00a2069404480ed001e025c0c38596812f15242aa802f014a01441ee800100da010c044813d034a03b4007855f0cde19ac2a7830f061a072c00a801107721652044c3090606011c06882b50a92155401780a500a20f7400081a1029e0fb41f34051808e00040d68043005e029403685550a920c3c184830303e2034415a80bb0ad2019413883dd03da014408481bd027a05640cc40518cd619a44b98997132a259c30b805115d501ce076814080cb000402180e9040d011e000804300da19bc335830f061a0c2407780470abe06940d1800f0466062448481ca808f010c077800100da0c3c18680470aba070c0e48023032d011e021802f014a01b42aa854907ba011c08481bd072e01cc09e81cf0216095c0ae4047805e07b42a48555014a0f74181830f03f2010c077800100da0c34023813d00ca02b42b48321063501963358669056218aa023c66b0cde165c02180ef06120c0c01781ed00ca0ae411a85490aaa02941ee8001008e15a4056818502890196021866b0cd218ac3148c9b00e60192023c02f014a0c0c18781f9008603bc000806d061a070c0e48249030a061c646800f1666011c18d4001805e02942aa8549061e0c2418180010abe15941ee81f7012e034415a808901aa06e405e817b05862cda06ac097061e0c0c01780a5000207dc021800b02ad025e00085650a92155401780a507ba157c021866b0cd203bc0dc80970c5618a403982a1097204240d381ed02a5025e000804301de06e41878303005e02940fb85650a9215541ee85630abe19a404480bd02f62cd459b864b132d02260f6802e8003010c01780a5061e0c3418181f101aa000406880bb0aba158404481ed04e6025a068c0430cd619a418483030c5618a427482b2817700bc0f685490aaa02941ee830f060607c4021806d0cd619a41868309056a02ec09e8109132e26544b980eb0c2e156c59e827301a102ee1848303056a00bc0f685490aaa02941ee830f03e202ea000c0d5061e0c0c01780a503e2010c337866b01ca15742b081ed15ca2cd464d83bf0001039606a8043005e0294036866b0cd215542a483dd02fa04f405684e90c5102b62a48555005e02941ee8669061e0c0c0f881ed0212265c335899501d6156c05680e481d7064c57240e5964e0e7459e40ad8a92155401780a507ba19b44c980430cd6197c18683030bae034405680e504f203ac4c680ff045a044c2e78203191a258446784110ce203d44c5415d805e07b40de819d02b31b743d886f102b20f0c58e415982960aa41e18abe829707b40ea40eb8cd619a44cb899512e6039430b8aeb01d62c72032c2a10972019457040d5861e0c0c01780a503e2010c18480d502ba07b405e814b067e15845748af719360ad40ac8b3c82bb15a41878303005e02940f8804300da15542a9830901de052c0f680bd068a0d0c007841d1a9a0c9c1bf801312c5052e021830f060600bc05281f100da15542a4817d07ba07b40a5815c81ab0c3c181802f014a07c418685d7031609cc0dd81ed017a0d0c06a41bb8bae15a42b3418b8bae15a41878303005e02940f8804300da19bc33585550aa60c2407781ed0ace02f41a28343001e10746a683270315055e0748156837315942af806d0aaa154c1bc837d004233d20d4c5f50bc5069e3378231034e15c42b68a04834f19bc3368a270ade281a0c9c02f021231e40218c9b0cda19a42b38b17166e2c8c30a83870e5a1ec438d86dd0676334c22682570be105f60be802e8003157402180d5068611e405e8001166d052e084813d89ce0e5a068c967015b19b433489970bb6264a039c0430cd619a42728628809b1dfc3cd404b8efe1ed2021c02f014a0c3c18180430aca15840fc804b089a07b402681ad00e603545748b2f06323272039c04d008615842b2855d061a0c0c139814b04f1013601780430aca07b402580a506060c3c0fc85610aba01b403980ad027a2cd40ae83c1164e0e5c02680d1167a089457b8159854a0f9a09ec0430aba15942b0802f014a0c0c18781f9009607b40398159015b19b43348ae515d2057409e80ac81a3))))) (q (q (q (ReplayFast.packedGroup 6 0x6440d681d70166066207ec23901f9180e30185cc8d5b32c402582290d5a187a30ec64b0c39038610e80e08d9714bc04b45c18c6617d42e046c98c82173c3158497021b0c0408646c78c96055233bc6770c41160e2c18611047206b465e46c585e6042235cc6410d72173a360c6410ba51afe1308cd282630a6c09846bd878e0f3415e83ab09b60e52349c25f054a1a4a35dc2a504511a1615186848d7318a435bc2e702111abe2e985cd08b70a6422d46ad8c6608e42e946a78546097c0f58c808d4b08fc60545a9877616a2351c11f01f51a760768bf687970f4c1e582bc8d3313ac1ca469783ca0f0a34ac25f19a51a4e0f58cc08d070b940b741b9837205ea0cdc19b03621b6c64186828d1f07646a2468d8d521bea31ec05d00c2087431e4689836e22cc3c645e1847e17821dac3b50d051a160f6802e8d0708ec0c04681835e0ed40c0467f97ea0a8c618419b8362097c0cd467b823a031c02e4679847e03ea33bc1f90f7119d664483d68ce712a409646718a8615341ea466f8cbe0f5a30bc5a90c2e0f62336c1b1036a2d32335c2ef02dd19a62518442813f086c110809e89e30e5c1c985250a0e13c2332c2990215197e0dd86d683531bf40d446258c4a0b3404445e1854608a2230c3970bc21182225c54d0aa2112a32ec52b02d9196e148812e8cb30bbc0b946578426038232ac2f10179193e14e810a8c3709b430d464981de08ca31dc5050a1a0e522e2c1b10b5709940cd804d0351073e0e78778890b12141cb444989720272223c4490a96111a0c9c5c503261b521aac1eb06a910c610a8430875301ac1d444bf86c212fa29ec53d07250a161fa863a838f0e9c2d54125850a049206bc01101ad07160e3830b0389116629284588137140c04d460f85ce183a08cc2eb0231026616a80988bfb12b42fe40ad85e602b22abc3150aad10ae14f842a889f101c227463f81de1072220c29f08811506173854081271444049463d87f6037a31dc3f7065918e621d8637883a18b6003832e8c37039c1194617819a1b7a30ac509011115f610f857d0b79184600b81e1031909a609382691afe1ae2307c6270a5202f2103c503040d18360f581d087bf01ac1d6839486a307ac1a843a9875200641ef83950a9e1094196460b86320c4c5a9460983b205fa300c319062631422ffc2970a7712bc0994119823214c40b74099813214ea2fec2990b92042a21fc21901c510f621e843f057917ee1d383948bdf04b425484af083117b6167824a83ab0b5c10781e2805f00bc0ea45e1872a0fd41cb45d5874202aa2e7c6410c5d172e0c486d08b7b0fe4089449f8b32127c2cd425b8032096a2dbc5450a8e18dc1a5448587ea0ce42108485083d16be0088c988b57114c293839481730fec05c4583802e07840c845758a16058202dc06100b6159e2528405057915666c480d28aaf0c4c18b8c3a897b03bc25e82370aab05ac172817108ea155225ec0ef05d612f40b885558a5610822a9c5430a9a0f6a0efc1df03b60aea176c2ed0a5e17b408440a185a602822a7c06f079e0e4a2a4c2f30a6e05c205cc2130172037a2a0c5290c4e02ea29fc2e7017514f600d8331072a0e0c25585270a0a0fdc15e44c18a4a130229dc51502c114e6288816089d3100c08944d18a1a0af2264c18d059e063a263c3f507b5131608f804080b312cc02c44c389ca1082260c4a5015d12fe1d28363057912f617581190a6205ca250c21705920aea24fc01b05a616340508330892f166c2cb83ff02251246298816c890b128c230c52d0579117e272839488bb0b94295814702dd116e25380ea88b3128c2088486824b03c4249812488af14bc17685ed0175114e1d3839288a312d414f8132889f08840714441896a04ba218c57b022510ae25a810a885313941ca800d083d109e1db81428673141c286841e8003000419c42d980020b62135c00104d502be00080ae810b00040424425800234d2188c0011a710c160008d26857b00042ab42bb80020c42129c2bb05fa0af2128c253060a0942207c019013d035e06b805c87e706cc0cc43f1803606321f6c2a903a90f9e00e8d46815701c42738394805f00bc05543df80d60ea41c94231804608c21ecc1b103310f5e1208180878706c40bf8d03033105560aa81d4878307bc0cc43bf83d606620e9ccc703a50ef60f38158876b32ec368439d80d60eb41c942f5852603aa0aec17902f6057434380cb01a60bd409443878596057a1c2c06f001d0e0e00d832c86ff0bbc0b8405980b20a6c099436d887a0d8c00c832e86bf03a420e435d89d203b420f43578bea15d21aac23504660a8412b8c8086a7084c0714351854632d21a7c53307a90d1605380d2868309940cd433b89d203b4210422b84c608aa19cc2cf041e0c4219bc2451855013602686e086430a540e4431f802e325218dc0ef046d0a261bb828884f718bc31582ed021909de13d82ff04ed0c3e1508630861b06cc0cd430986ca0cb2181c43b06610bee393817a855f0abc20f42d989aa137c2ab42c3983207a45ca42c188760ad620e82af800e0cc2017c02f0ded0aae00a8367065d0a2e0d7817e85130054197428784ca0672141cce703a109d62fa85c284d70aac1354271847e089a135c2af0621097628b82d902c1096e1da833084b306d40bf406980d23332126c01b0661) (q (ReplayFast.packedGroup 6 0x26f4112893b119622ac093892c845f092c08a86410b2a023c31586e5045e0d7c22e42738ece09ec170827280030b8c000424b822a19042e686070b2a0e841d582bd09c6023c37241158c821b042e68299049603ac2a286c5022909ae46d80f3141d08b645480f31175077604d80f3146504fe13186ce822b1b0432085cd0532005c2ca824b08b603ac31586e50ba604fc14f82cf022a0b9415d411586020acc1168114827f1b94320862b0d82005c16785cd053213ac158826b0b9e07742d9406d827e01b2125c6410b2a1b0400b82cf0b9a0a6430285e904960aec32982e50c55083610682ac8bd30e841d582bd09c61944372424b8c821734302859504960ecc1d782bd0ca2179e29586e48a871d5c3c48758849719042e6824b0bce18aa277c48d0a85092e00b81db0c8217342ca86c1059e0a642f484ef0562092a101c4fd0405150e33184fd0a8513be00b81dd060219042e682b30c7e13bc2f386e48b67152c2a883b88b2f086c08944ef8a0e13bc2a383b88a8705640f38202896b150c28386b885cf09fc0ca82dd04cd0ab613f81950d0d08be320862b0dca141c295814709dd052628386ea802f19042cb85cd0af21b3417386e50a0e19042cb83ff0f1e1b3417386e50d82190431582c70b2e0ffc00b822f02921b2200bc6410b9a129c25a854505ce18ac3608017045a0ac415687128a8307ac08340178c82173425886cd05ce1b94360862b058e0a642a080170b66173e0a7824a8b671b3428386410b2e0ffc3c9454189620b1c2cb8299065e184412542e78d9a19042cb83ff0b9a1b0417385070a520af430386050a810b9e36686410b2e0ffc14c85cf058e0b9c15d85b30f0e179c35c47878a8a1e1a086c10d0225184628383ff0226087c3088793877213ac364478f8a560af236cc4ff09fa242a364c6d9022515062a086c88e0b08b41638d168cef149c26c83c7057904562958114845719dc115429b89ca0e42100c3a71a6611520f0c14b03da1c14378413984020aa409c412b853604aa0dfc611076e109c0f085870b3103960df837701c9005e00b824a8f1b0efc63f860c8cd719ac0624789835e06d45d7431d89f60fac18e839a8f0f1944075830b02250d160ff803506891d5e5a2875716810a7e25a829f01d51cb63c3872d11691e1e01c803511ad19d61208275036219d43ca4785873e0af23bfc4ad0bfa0bd4119441f8876107a3a2c3c70e890f26067806f087a0f24229477d88e21dee21b82bc8ef30f241c941f583ea1e7a3bbc4010b31041e13281068eeb14ac1bf44cf80de133a3b9c1570ea611923b8c52707ea0af23b7c0970a5214bc20d476d8a5a1342250c2e10322063c14784a08d1b089c34686a28e531ca4257865b0e3d1096003800d0e7e10923b5c41f083a134c23482bc8bd701c4273848482a70a4c2f5857f02a51da61ef839d0a4e0eb400c8455050a0cc42558d2f057907c610881f105fe07223b3c22d04f51d963b3814c8b97172c2bb46a18d3e2f9423c8c608d3f11dc23d8bda8d130bcc3b24177858e0b8434f404f82ee13fc079804e8d0f043c01c856f0d110bf614d81c0824f00dc140849d024d07de17e830703ed156610980de876b149c1ed42f9886e0aba17bc59503aa16620aec2610769010e1988043065504a60ae82f705f2156409445b78d421a1c065817b05ee049a103c2c5040d0afe29183e5057d0ef60ba8503077a026a2c3c21f0b0e13a21bdc37b07a616da3b3c2e502e51d9629b816e8ec714341fe82bc8ec307b45c644c78a6a131a212c4530bf6109422a475f88660af2260c43b09811d761fd871a8eb72f8c5e5823d179d1d665d281b317551d5e0d88b428e2f1c5c0b841398dee072c09c42c98592078a3a6c1a70e6d1d2e1108112852312bc14846b58a5614c404e4107833a1ad408341558c960aa40f5815483d307a40174749801a002c0624745873e1d143a3c00507251d161b0839f06591d061e682bd0a1e1d023a1c3a706620cac002836506c60d840e385fb057a14243a0c5950b36086c274473f879e114a2e4c091087d039600d818d0e120e0c19785910b16156c25685c90532039239ec1db043e0632067c06f038d004600880ce85230a44099473b874e114c002832c8e73130c272800d072d1056003841506611cd606487d48e6305443e7472f8e5e341222ac3a7065902a6054845503311cbe63f8cd28e5b00ec4524385803a0e12395c4af02591c0e07782e50e051ca638e812e8e4b027438384a30a5a122238fc2970c911c7625484af08391c6e10e80e28e33128c28782bc8e2f0bac08d816c8e2b0b4c0444115822a1c4e0b781710e23009408d470f8432078a0fdc1970f7607ea168c2d102c11c36282852905791c2e2af81128e13006c0c7470781de107a379c63b0de51c1619983808e070bac11b45178a2e057a260c00b083a000c26046ff85d2085415d46fd896203422e9c5d30b9a12c414c80ea8df716642ca82d70a1e022237cc43b0839121624283948de7128c23046ed8a0a128c375c5250579130619783310982107a374c11b095e1b9e29a82bc89a30cbc19684a309a11af603886bc8863100c21840d7803a035a34cc0710d310ace16482b28dcb1904314458384be160a36ec3bb07211b6618082b28d9f174c2e682390be6089c37e85e28d9b19042cd40b3831e) (ReplayFast.packedGroup 6 0xc5c61d84c1057e10ec2e68647034a0cac15784150ff6149427980690ace2ddc12e87cd00f21faa0d2c313062a0c5c61d8119076e0ebc5bb825d02921fac20f81510d39046618b831306320c542a8848b094a129c25184a902320cbc213814f065600541d381a516ee2d645dd8c5b08d611a45ed8c61023e1ffc3fc823b0b9a16342c9825d10061fbc3f5809100ee1fb438d87cc8477201418b83150632316c62f85f50b7616fc62e88070fe6163416982510b1608ec12a41a5894e12a418c8119094a128c197832b074e0c5c2338bc108de2f7c00a8b5d023e20142368c6f034a31b40008c71015a069e3258808834b0c5c18c85f50aba31aa08cc31906260464233846f17aa11b462a844d0aca150460c41958aba314208cc5450a960c4c18c83150aae30f40ca81a500b6139418a8313188a0c6461e8469188611ac5e885450d96192c08c816f10e21c0c1318c26834b06542ab8545059e0c541898557063230f42518429188a11a4621846b17a212a4252848b062e1b2c32588851122220440483eb063a13ec39b81a5034e0d6c08f842c832b0c4c18a8319187a06542ab42cf86260c5418c8c3d08d611a462183890e4a309c1d68bef059e310416e835118290b7618a8313063230f42348c43094e152c18a831317de2dc40ad8bb30abe054461f82d98bea2082167c31506262fbc18c8c3d08d62f442348c4304c6128c25386b9188a1b2c2e882a70c9621c40bb887a80b70f7c1898315072e0e44002800900de01c414c83a1074e016c25284a900ba056c16782d916e22fbc5c88bb301921cc216cc313063211342b2846708de11b408342cf86260c543058467169d0b1e637847118c10b0e1b0836302ce0af215fc43b00010aee00d84a085670ecc21b84d5055d0ac62d68598855b08dc163823284071374101425999ce096214cc3ab07420af2140c67f05520a945f5404d84ca0a1c02685e4820f2f5462a8c190586041a13fc06f074e08042fd83311a5e0f24222427b86320c5c62342738c7612ac15e426b8d6a1a0a134c69b0d29067e0cf80290aba008c04181c884cf12a40a4424b872e0502099c297026508f62908335091e1dca11dc28f052a1922117c40101b908b611c82410ba2319a03fc00b000e06f40e1807f0cf603e20f0c2a903c108960d983be84370c6418b8c38841b1d4c231420b84c21a02104c1b30781081e0f681eb170d080e26982bc8023008c00841ff89561c320fec1290646051401481fc830306d40c041fd8a8e0dea0f3c0e9090907761408268836f127c124419581da17aa0bcc43b055d05d6037873e828f006c39e412989561d8a093c5090c49038629b86c480af101402b80e0822b039c015826d0235043e1a6842681a7101406e40998aca0712048c3ef0ade043c31a8358811f09742cd4075880e1dda036c1eb1711016e15e84a901be037410e805a80cb0bbc0f9404f803e30d403a8c02806308440f9401f803e08ec11e8bbe803f1a945d3401785b21082000c6c1002e000410d86410b9a0a6416782bb05ca190431586530af2044c2a880ea8003190408a8001011e18aa000c115011e049c36086410b9a0a6400b806d0b2a0b3c08a86070c0612d406580010122157c139857f0b02013c2b485b90dca007c01883e1049500c604c82990002184c032820b00620294069406580ca08240ff822d1145007e2208451003e017c00280c501a714ac172814702e10196094806502ea23ca032c27f032a019448185a51225019606987c100ca06dc39680f311c2239446f852104f504a646989d301e623e2093c6c10c82173414c801700da165404c82cf022a181c30184b501960004048855f04e615fc2ae8581009e15a42dc861301361b940a4852507c2120c244835d082e03fc17281df057617b40fe8223022215540528031024e034c3dd8d7f02ea04a446980f313a504a613f8129032a099a0bac99901e62342094c2dd05be26b2093c9031222244c47f88a9120e23cc46384fd0a4612540bc80390b6e0d12069c1dd040e2392018c66700620a7c0ba878b0f06079c1038127025209ac10180f309fe0afc475409b8a5e1ada036c1150c82180c117806d0dca14bc35c406d845e19042e686c10532005c1678595022a181c30184b501960004048855f04e615fc2ae8581009e15a42dc861302921494313806d07c2120c244840b06ba105c069809b024e04a427f8111040610bc3a8874f0d1626f414f88bf13560d1447242038932125446d4129941e28cc4ea88bd041a266a04dc50301361eec3e087c31afe069c4de80ff02220b9415d81fd044a0acc111812913320b9c4e94129885e126424a88d881a716e408882e50aaa0aec05281fd0062240c488891311fe22a448388c70a46125401c84fd025100c6112878b0f0600c40f380d304060ab409340d3914e1cb406942ad8b3e245a14fc20b0449092e12582bc84f705d433183bd09de123c506424b811e179a048c4010432024406f82bd02d20aea093ca09139e265445c820d1451032e1fa87711a861b92027c6410b9a045430386030ad216543608017059e0a642dc8613045e15742af857f04e6023c31586e500da052429283e10802122407f811105ca0aec0fe80cb024e251c4ab893d126223bc4668661092a0a044a28523009d049e101820711d9032e3e087c30196))) (q (q (ReplayFast.packedGroup 6 0x45c09b806503ca024409a80750fa21f6c2b887e680eb01d420382190b2a0b5c0f1409188221d940a680c500ea0864164406581a20c4c18a81330eca01940628827108e2154203849b0122214a09bc313062a1f3c40587eb102a101c24e8091103d01963b280b5081216d40324133862e04d409b813317d205445d6413797ce05445d44135978605445ff413383620f0c03e882e822f2d9c5b58b7d16da2e0433a8b7e8127046400f8471057a11e42b280c7081216d403287650921023e049808e80cb01940624111838a0c5c18c8b7b181a2f046358c2318de06c40ae882f105a30e43bf88370ad620d422787d1008601ec34b80c4815b0d1c00f406980d201dc03c883e80d3205c03d880c80870c5c18c8b7b16ba03245cf40418e860e9c3a286ed0bf60e44002833d08a9007e08c831706260c6418a801f187a316c1d3805b09061da45bc804317f201c42fd845309b60af4042810f0082021c1fc83fb16b611145ce8cd90192156c2e387e50fb61f9c2b58c648087007c18a8319062630f418b8c5b074e016c3b48b790232120c021873b07260e44002806f066234bc5ce86ed0ac6159c087804703da1cd45ad4043803e0c4c18a8319187a0c5c62d83a700b6010c002806f050a0f72021c01f062a0c641898c3d062e316c1d3805b0ed22de45de8151026a17ec29e84b91812076409c8c6909b2056c021405b8a4a14b41c840438232007c24183150632302418b8c5b062630f41d3855b0ac6319461081b1101615f40e28cd9002a043c38c8330803f0c4c18a801f008601a41d0808700b62e42043c06f0ef1016e189801f00860c5403485d517de021c5e8805b05420aa41518c45184e139431882ed0489016e00f804306260c5423d8c4300d217545f783a10a8e1534056805b0776078462284290d72112a056c315003e010c18984b909ca31140a586f50096192c3104087814a007c03485d501fe1242034c01f023201a4298829880d3007c08c8203072a0e44037852d07b9010e08c83a70086080c1c8852d008b0be415e4043874e15342a3804108221bcc02d8005010a1152020c32b06620fdc3a3401f82320c5c18983151876010400f810f022204b200fc04106260c5418b8c3b02320c64226801f082610dc21d82bd08e60b1c23a87290e5601a4619401f8082021c18a831717760c4c61d8119008a010c1268289180e04b45ac813301fe11d4324855f0d4204dc6198c1f003e082a022c04106260c5418b8c3b02320c6422683b304ce0af43838473058e11d46198045088219cc14b85d100d1010618a8317177614c40208313062a0c5c61d8117057e10ec6318137021e2d6408f86a10d3e02b418a8317062630ec1d783310032153432580f5912203d4079886b05a2209209bc315062e0c4c61d82bf18c610ec08c82bd04b60ecc3238b77008605e430184170a16135c630876f17ee192c0a88824822f14c40208313062a0c5c61d811918be045c09b82bd04b60acc1d98c6300860cc41268289000e301c5ac8241023e1a845ed869f02b2095c22b8681183e09b4325825110d5056618b831518be301c1208c63015a192c448886b01e609444128707055a15d209bc313062a0c5c61d83af021e0cac1268b59069a0dbc603811f18ba06d412081810d42048e2fa85ca822f0c5c18a8c5f0a6201041898c3b0232108c21b8411057a0f841d7810f16b2047c09186a10d3e045c1b785b10706301c2af85990b2a090460f81d70c66064c1454117862e0c5462f8b0f162204641898c5d0bea034444c888309ee0e6c0d181590a3e0384450410f875e0dc467b40e582a2203a034c315062e2eec62f8bdb062630ec1118263047e01a462e855f01ca09dc128885a820b05444094069835209c2020c315062e2eec1898315062e30ec08c8319089a01a42f9804107660ebc15e814908e60b1c23a8bdb01f209941318c1f18661c1c077855f0efd03e608281f50bc5010603485f306260c5418b8c3b0ff603e43ff832b0662093427d834d002a301c5ac810f0ffa0f8c1cd827d0f16045c62e81b50aee073c02041178ad216242c287ed053e200a087c671010903e63fd80690be60c5c18a8b0f16220c4c61d8119086e03e43fe80850a5a0b3c1968427057a0abc3f54103812609742ce40f987c60c5c1898319062a11342118413086e104440084f70a3a0e6c39981a31a1e065c0ac83c5099a029409a810301f21fac355815b021e045a081c135026e15543fb4069862e0c545878b11062630ec18c880500d2317c11b8423086e1044400823b0ff613dc12182cf0ffa14741f1810307361ac439986a91a1e065c33c83c5099a30cc052813509790b3e1898315062e30ec08c80850a5a109c15e8b7707f601e43e642438ff6104440084370846046407c87eb0d56090c08187fd010a14b41968427057a0abe049825d07f21672081c4f7062e0c4c18a844d0a3a0f8c1cd81a302b217dc08186a0847720140348237082220042118317062a317c1898c3b161e2c4418c844d06520ebc19184d10eda1fe428c84730a5e0b1c23a87fd093620242fa8bdb07ca176c1ac81050e4e1ac40bd86a909f203e211bc317062a317c1898c3b0ffe16ec2df88070fe6069428983b70e2a2ddc12e835d0fd605445fb41a585a60cc4126800704a20954383828d024e08da034c313062a) (ReplayFast.packedGroup 6 0xfd400f808f057a143420c408f83720e241c581a903ce052c18983bb003e073c0478b470aca2f340f780a907be2da20e9c5f51009023e04e83cd0aca106425684af0ac2184c189809704ee074c60d8b57177230bc12f808e83a7192c0c988970bba21c207ac0f51011073e1c4838b0352079c00f809d02960f3c1898b85171e1a4c2b28b86837306a400f8023079e0f341c58389075a0a641b584850832001c257863c835315940a58613079e0f3418c8313074e2e5460c81ef0ac231543258047012e2162054c0c9036602a20d3c60b034b037406480470fa9068e1068720832f1f943ed856b0fcd052e1d3814a832b03240d780a88327228444a85df10dd061e45088550b4222720bfc43302f318b420d414b879e0c4c1c583890776007c0a5809d03ce05740bc8b9918622f641348565183905e60f383cf079a0cec0b6415d879e05662b2820682970e240a5414d903a20942ec882082970c4c1e78319172a315c1dd85650ac230640708631054207a20a4c3fd06f104fe04d858b187d04e60d981378aca308a090c59f024104d62338471008204cc238846700820f1c19e877d065504ce3a28203072104be0f5876082470d841cf83828243168c42c41198c962162088c0030659041e5f18b61023e2f1207cc1bb098a2f02056c319062e07ac611409b8136227443f856f106d026e04d882d0ad620d204dc5710ada21f2047c11f0fe9019633580e3060205ba020c3a50f09007e020801100ca007c05680010dca139426c8668803f019400f8011023214bc14c808f08ee0a6c272842901360f1c38c862e811f007c2b08119003e0044297829900820c4c18c854f172a07b40478bf305da121c084809b05e2091442282a3185502b608c801f002201041898319089a02b414c83a1029211f4238847f099e159408340ad815a004402d8065003e03e414d84e5078e1c6431440f98082111a056c011003e046403280410ac20c4c18c84290a9e2e540f68c5318aa06542b485f501a22154049c565008d019608c801f0022023c032847108f20a642a78490811f01c404780ac80cb0104189831918ae007c00880650c96175c365856518320d1c0f584f110b201bc023406586320104189801f0022046403282990a9e2e540f680ad17e60aa4049802f09721b72056c0710d7a0e4a049c2a901230fb468a813a811f0eac1d0814908c10196020801f06260c6423e847118a901862ae8bd6809b094c4224011889a007c0208313062e09ec23c8bd308ee3134008804d18960c4c18b855d189217d407c826500c1013600f8313008209ec23b847108f2013400084590d710136189804104f6004418b801f08ee313423c8119189e023c02686cb034d013632d871f025d00460208313062e007c13d8477189a11e45e9844d0022013421c8647000204fc3658c4f1852192c3838bb51122142c0798824809b01041898317003e01342ae8c48809b0c4c18b8041189604740208313062e013400f4011823a01041898317003e0044625855d1892013602680618aca305a026c06500820c4c18b801f04f611dc626847917a611342e285ab180a06b40d98b510692004c03040118232007c189804104f611c415e83e100ca0c5c23b8c4d08f22f4c18a844d002211645da811f02421ae462786cb0c96226c440835b0e421c8c68781a3009a221427b839a809b0f8418b8313062a0fd4200856511161fa460b851d078a029c02640118626010413d8317003e11dc626847917a611c40008c4f011e1c1c07784f3176a1b2c08f864b16a2004407a408f8626010418b801f04f611e45e98477189a30a41318c4f0aca09dc365864b10e1010608c804107660ebc29882bc80cb0d0c00f4041803e010408c8205015a0194195836506c2023c23c847108ee0af404886470d5d024627a867306560c5c18983190dfa02445e28bc7178617d44448883111e20141f1849907361d34216409186561bf4339833100320d341268317012204440498317036a31cc5f08241023e1ffc40287f30b7606944034111862e2d245b18b6116be09042fa888f100a21a407982511042142c3834091862e02445a48b6316c204445af4091862e0244049cc11181e2f2c60985f5023e2012048c3170122024c5f18be10223048c1eb4093862e047c26287fb0fda061c38d86d10f9a05fc1eb807b16fd024618b83150d4231d433784c4811f007c032832b06ca0d34126820500820c5c18c8b5d18d62f0460681b5011e31b41eb86d1030e0624262857717be17d42408c6e811f007c0208319062e08145ae806506560d94635824d181a06d4198801916f62f041b0834d000231c4047852509da142c0488c6f0d96192c4428839104a1c6c03c87e88123007c18b831909022f7c262865f0c11023e00f804106320c5c032800118e208145ae832b06ca31ac1268c0d036a0cc400c8b7b17820d8408c808f090211f45ef8673057a047c32381d903a6200430c8806811f007c0208319062e01940008c71040a2d74195836518d6093460681b516422c7c056831318de1b2c3258885111620e444d889107c6016427b851d10120e6c24c81b880cb007c0328343065901d60f5882680cb108c056801f040a010408c8317000a000c0038019064e006c2ae85650ac20714088847908e210dc208843b0bde0af4068808f0126)) (q (ReplayFast.packedGroup 6 0x4f40198061013a18fc1c684dd010602942008203095a007c020805500c2027426e863f0252020c04883a7027a00cc1c680a5080203bc0078095003a0e141ce871a803b0874200808d0092038a007c04100aa007c09e803300c202741c684dd010602941d38313062a18fc094809117de03bc19c873907fe080c38e8bb3003a003c381808d02de1c4c5b8815b04de054462180bb0299007600e839d089d029606280250e0605ba04ac313062a04fa048c0290695020e030804100aa04f425e40758b4a168c44f406180ea00cc020801f00aa1ce409e83a70626094c140854900c101d60198041003e015439c813d074e01d40b3816504a60c4c140884510ea169405e887a80eb0c4c344825305020186422887b0b4a21d2019c083016a020c01983a7062a0c4c0308b4f0082007c02a8739188a04f45f78095014a01d404e863f0972051404882a910e600dc3fb409183ca0a8404840bf839604ea03ac313062a31145f78c27054e01d412b80bf182a097c5e880e90e2102fe1898315184e2fbc62282a700ea095c013825310ee1fdc0808bd101d2046a052c095010602941d38041003e015439c8313062a0184622813d17de2bf457d803303ca0c5c0758c27017e0a9c43a88770a420fa41e28d0f07da1bdc0e5813b097212ec20c8157028a123c43940eb81de18fc2ff8291046502fe39c813d04a502561d38041003e015439c8313062a0184622813d17de02fc12983a700aa018400f8041027a0c4c18a8bef0e72311405f809501de027438e84dd053102fe15487d8812b010400f80550e7204f404a80ff04d6094a04ac08300820e9c030806f003e1f8c3e680bf09261f7c29080550e7204f41898319062a2f4423280e902361d5400781770d861f5c09287cf0a2a02541c340838082007c02a8061027a00cc04181450eea1062041c03301060e9c18a831300c22d3c020801f00aa1ce4622813d17de2bf457d831901d6151426e809d00fe094c43a887910ee21cc3ec83e9097600e401b823d10561fdc07f813081d7010402a813d06fd020e200865680c300cc020801f00aa1ce41d3831300c2137432a817b0aa20ff41ff840107460d2c2b0855d0052067c04180eb01362d545cb8b75019203d20bdc055003e010403084dd071a00cc09e8093005215741a58d1d083a03a41ce806480c3159403040a9801a108203ac1e500a500ce0198041003e01d40a583a10151052e011834a82930c6418a852108c502a61d38041003e015439c8313062a311409e8bef15fa2bec1d683ab015215142458655029218fc20c8c2709720a9c0a5825310e9052e0a5825310e5052e189831507ca0d6c39087270ea6052c44b888d10ee193417182b702f60b2c16686d882970c6418a852108ca118c325822a8293122c189831516e22fbc18c84ad1766056c0a88819103a20540a6852107ca068c1ad40a9874e010400f80550e720c4c18a8c45027a2fbc57e8afb0532080c28c809d00fe094c439887510f221dc24783e506b612ec17d407583ca010400f8055074e0ff403a83ad075602a420c824b095601bc0a4855f008d02a61d38041003e015439c8313062a311409e8bef07fa13741018129096218fc61382a7029603a40548bd10ac6352c60a414b86260c5431f8c270ed602a203ac56506d6080c030c4cf008d0156020839d02fe0ff40a5831306320e9c18a8c3d0082159460c81a5172a133c2b0855d0a0e3154300817d00aa182c38d8353036601d202ac041074e0c4c18c8315187a159460c814b02fe0ff40d28b95099e141c2b08c550aba18040be836b00aa0a6429484e318ae01845db417d897201bc1898315063230f4014834d018a14ac0f282bd06d612c430581b307e61b6c36f817d0f6615dc2fa8c530002173462b86330c39069618983a706320c5461e8565014a05fc0d28b5306d60a642b08c55008e0c4c1d38319003e0c5461e8565183207bc427852b0a6e21642ef864b0e5e0c3c62b41a586260e9c18c8315187a159460c81ef014a2dcc0bf83fd006606920bfc31306320e9c18a8c3d0082007c2b28c190696157401180290c02182c5ca81b303de0e841d68b7301ba03243ea819f0fa1052e0bf83a1029505fe1d38313062a0c6461e8041003e00a41a5817f0aba34720a5c041073a052a0cfc211033d05fe28683a706260c5418c8c3d0082007c0bf414b874e0c4c18c850d062a30f4020801f029605fe011834b0956110a0a5c313074e0c645b98315187a159460c8b9503de069a07ac7df0fca167c3f440c18866080a03fc07f05460aa461b407f97da0a945fd404180820e2c0e3807e816f10ec20c404180fe0f4402083890776007c1898319062a30f45c8809d184e1084076868517dd01fe020838b0712007c1898319062a0e9c61e83ad07560a6403f848481530c4c18a8bb3188631145b88bef02b60544153814d0a7e204a03fc313062a2dc418c8c3d013a309c0768bb302b62fbc0a8881d08320c4c18a8319187a2ecc0768bef02a203a45e88399084604a425784350fd6310408f810104e22d3c03f870080bb02dc060805c811f200c40485a10fe1018632580f480830e2400f83cd0352018425f817f008101861c4838b0352079c00f814b079a0c4c047856100c215743098097013a0c4c6168c590c96098c438856504ed023e0d483cd0712) (ReplayFast.packedGroup 6 0x8bc02180810106087c2c8856500ca0712040c00f062e0c6418a80290102316a041c029001e020c18b8319062a316c2b281ad0052003c18b831918d60d345ae8001008600fc0dd86e3173e08246114083800208bc014800f00861f9418b831918d60c5462d801d0aca1f6c0cb856f0fa2071414e801b029e07242fe82170321020609c87d080670ebc00e4029803e00a40768421003e00a4076841d0052138400e83af006500a60078317062a00a400f801d1776020c0408c5f016e141c04a4081801e0c5c18a8029003e007404083230c7e30cc5fb808318c60a9c11f82290e02072c04684b90831023600e800f062e0c5466f808c810700740408323003e000420c84df083a03a40b640818102007c18b800f062a00a45fb8001003a18e462f8bbb010602746198179084602940198c63084203a429b816b0c61029611f801d001e0c5c18a82a704521c040e18cc3011b0edc5bb4083803a007c040800f0a56141c019862d1a7902060148317001e0c5400e83b116ee10041fa85470a9a2fdc0008b9b1776056c0a888190f9e029c1bf880e8053007c0144077862e2f9401e819280ab17d402a405d96be047c5e1403d97ca2f842fa8be2805300a40078001098d00a60078001003a00a401e834b00161974210405596c6047c5e3403d803a003c00080290646197420c402988f203a4016802906960c8c20e402987ea00f200ec00f00020c5c189831518760c64623802907ea00745e9803d876a1032014c01f001e0c4c18b8319188e0c5461d801d17a603a4016840d069614ac094841c803b003c1898317062a30ec2b08313001e000418b8b93062a30ec2b28c1703de03fc18c8c47189a099400e86b504ee011c421401d8cb205cc17588428003007c00083170626003c18a801d18760cfc18b8313001e0c5400e8c3b007a00041fa8565182e15842ae8c4d189200a431f841d083230a45da80e90a0e2f4c1dc819b0b063012014c001062e0c4c0078315003a30ec1e98029007a0fd4211850d07720af421a84ad095e2ed462580d70bea19d45a88805180a047c18f80e917a5007601e800107ea0154007801d007a00041fa83d50a5a149c20c401d8aba0072019c50d0ebd0076000805d003a00041fa801f007a0174191863f001e0c5c18a83d50ce230cc2a2852706fa02dc0198c5f076e029202ec00107ea007c01e863700ab143421986e6807b00041fa83bb001e0c5c1898319062a316c13d83d300aa15942ae8c6b0ac231bc01e805d057a02040a782ab00ee30340e285ad0cda026c22887ec81030c4c13d8317063210f425684af03a631b203bc317063231ac611831304f6053c60681eb0c2d0176189800f076609ea01ec00f062609ec1d9800f062e0c6418a8c5b062609ec00083f500aa157463585651846047402e8b5d036600f40b18bfd07a62f0415e8077087a0db40a78b7b02b607140a8880a80ef047401e800f062e0c6418a8c5b00520154189827b003e15842ae8c6d00ee18b425b811b0526035203bc00f062e0c6418a8c5b062609ec00083f500aa1574635856118de17d42b28c23023a01745ae81b31782108c256867510fe20dc60680370fce1d742e480d900cb0c84124405d801e0c5c18c803d062609ec00083f500aa058c5fe831518b60f4c5e0856118de157463582ab01ae143421e8b7b057a056c6368151095a0b6201ec00f06320c5c18a8c5b00aa0c4c13d800107ea0f4c01e80150556143415e84af00b900f618b800f06320c5462d831304f61594611855d076e003c18b831918d62d740d98bc117be047c18a8c5b0ac231bc132830d0dc606ec01e86df192606f4189827b07322dec1d98065010201dc0eb825d02c20c1c24b40778fd604ac405406580ee183202ac00f062e0c64000831518b60c4c13d801d86c60ecc1e54001801e0c5c1898319062a000462d827b00521574635801d069a0d9c5ae8565184615840d98c6f00aa2f7c1a080f90dc50156000800f062e0c64189827b062a316c014801d07660b0a00ec00f062e0c6418a8c5b0023007c1a54001801e004402a8083011a00041db8317062a30cc21d8c5f177608fc2118bdb16ee019418b8315003a097c057c563183d007611f8317062a0072032c315062e2f6c6198c6104c60076346822716b21c0401981c319862fda000c01f00aa18dc041800f062a0c5c0468bdb003e01541fe800106e60ddc5ac83b707662ddc15e852b08362eec09680ed023e00745fb4001862e003c046831500aa007c0328c5f0df203b405b85070002025629584f280cb02340078317062a015419283fd002230cc041801f012a0edc1d9806506ea351c052c317062a2fdc5bb85b918ba2eec0ad8151047e206c4088665104216ec2fa82a31046318440987150c461c142f8406586fa15146a3841d001a019204ac00b0839023600f805501220d8c19184190a5602ba041c16700aa007c074808d075e020a046c5070a1a106a041c0e9057a10cc20e4061823e1fb202ac01f062e0c4c00783151876004461480910aca305c02a80e901da2f4c3538bf080ab0ff419c841d00aa0ee2008c00f062e0c4c18a80ef002230ec00f863f0122050402ac4ab0b5e07f2008c3af01de0ce400780110c7e10cc024c6b50579010604e863f09c21d7a019c01507cd00760ad81510fd5003e00f804100aa)))) (q (q (ReplayFast.packedGroup 6 0x2f6c08a808080ab000c0138317062a301c0008073002e0b0462f8bbb0482001c02a886704a2027431f843708660af4386852700ea221a02ac003004e0c5c18a8c07000201cc00b82c118be2eec12085a30b420154431888b04a2027431f84330e1901560018027062e0c54603800100e6005c1608c5f177609041a783d510d6149c04e8250804f005c001800700e6000418b831500360e0c1268437095601545dd81bf16ee07ac0f68c1f1736009c6a38bf702b6054440f85a30b42206441283f71a8501560398001049a005c00d8303000e023437d401780060c5418c831718b6001c0398cd9002e000c18b8319062a316c00380730002166416b81ed173a01bc067853d0ed209fc60481e3002a0c0410b8b5b0abe158c6328109036a20d42d08838802f005c001c0730632159400180b100061594056400380e6000c1b080010046007c02d8331086e0af40308537000201cc00f8205000e008c001836100b60cc421b82bd008a07942b2855d00ca158404e8277025a0b040078317011e015402e807680c30004039801f0046000c1b0805b066210dc3c7405b864e0ad200cc2d70c29000e0008073003e003c0118565062e0cb41958003086e0d2c1e5801880ab001c0f28317011e061c03b8055020d014618b8c251786303c5af8be1035e0182015cb8d167e06cc5d1401d80d21f743e7807d0fa500660f681eb171500462ae81c5067e0e0a003c073000200ac003858707060044102855d038900460158317062a02040008073000e161c04a8383043e007c0158319062a029c02d8087072a022c1fc8527065a0cac17e81c1000610f4060828f052a319c5ad8c09177a046c1208bdd023e1fca003c02b0022001c00bc319062a0142003c02b002e00140018073002a00642278011000e100c00e806d064e00040528085056900760f28317062a307c0f78b9b01120312008c073002e001c193802b0002007c3a182b50159001e00b8001003a001c3a383cf005601cc0008319001e04ba003c01d002e000c0088017000e00ac18b831907f2027c1da83db03d614b42108c22813f0074039802b000202b41958023086e0f2a00ec073002e005400c844f0006001401581e5062e0c5400e8c1f03de2e6c06283f9011314d41ea401d80e6005c00a8019089e000c002802b00020c6418a832b00da0fe400e406d83ca0c54062806c80b716f439d401d8bf60304028401780e60004196802b00e6000418b84030662108c255805b06ca0d9c2748597003e0c1c1858221028e0074056843b086e095429d8017013e05842b0811700d21f443e787cd0fae03c42a14017801a005c044859a803b01cc0008319003a02c60ba812e80b700ac18b831500b602060f58c1e80b700040398331080600ac18a80a70102016a053c06f00db07b40364081838e01ca02dc4ab00e60c6418a82bd086e01460f58c208057007c039800106320c542b2802b00a2001400c80150036113c2af839507260fe42de85270b2e0c1c185859b0aea142415e805b0656030421e8b79177a302412a8c670482076441e405b80360064003800106320c54193841d16f2302403480b480a300ac2b2807300020c6418a845508060cc4255855f00b6165c2cd850f057a033c0f68b9c805702dc2b2807300020c5c18c831518b60b0462f802b07060204603832d03ca15940398317062a000c00a81ab16b2157c2b18c5d05ea31840da85f5106d00ae0008073016e159418b8319062a316c16082b508060c5c18a81e50aca317c0398bbb005606ac2af856302a631740898c61060e0c2c0a385f504aa301c120886880570c5c18a8bbb004e00840158b9b00a22d640588bdb0e56047c3fe80a70f9902de0398001062e0c6418a8565016e316c1608317062a317c03980010b0e0e0c60381ad17760f5c3688189017606b42d68317062a16c462e83570ac6318205dc21f0e1502de039857d010f161c39d407386260c5406580b7017603340f58c15003e0c4c18a8319187a0234622806f0002157c0398563010e0e540898bef1886043418083070552192c15c887a817702ec06540b781960c4c05b85a10b4a221c0ae80b701960c4c18c8315187a02340f58c45182a192c2b18c42816f02fc05b80cd86260c540f68b90817f032c000831306320c54037854f072a30f425c84e7011a2fbc62282a90c4202fc3db40cb86260c5c06581eb182d032e1898317062a159461d40bb8002153c05bc31302b102d63f08319062a2ef42a584b1096608b43e687d701e60b443e740a98002007c16040a589a60be204ac007065902360008083803e117c00684c280b710dc10182bd072a016c0544081862e0c6418a8c5b0866000419540658582158437e40458a561032019c0010053007c15a402388660d8c195401d8e8a04cc10183cd0089003e09a8745056a030421284208003003c18b8319062a00a462d855d0066007c18b800f063200040148b9f062a316c00e8065002a0d9c01185650ac20cbc0a58553184631bc0f78081033a1afc143825704362f7c07386e88103003c18b8319062a00a462d801f00ca00741b3814b006600041ed85330a8a15946118b9f03de0ed41dd8015065e108c2b08c6f0aa631ac36d86df030a03341c08c71019618a42e08c6c80cb00741db8317001e0c640148b5d18d60c5462d801d0002) (q (ReplayFast.packedGroup 6 0x9640e8400f800a0c5c18c831518b60004189827b0706003c0d685870b32075c3c68136801f001418b8319062a316c189827b00021574635820516ba0fc42b2813903ae1e346114009862e001418c831304f60c5462d800904622d74001855d18d604e4049882680130c5c002831900020c4c13d831518b608140018009037e010c04987d48013001418b831900020c5462d831304f615741028098800b003c18983150632002461e801919b2001400b820f03ae0044001800103a21bc4199801d0036078c2188382803b003c18983150632002461e801919b216b4001806f0b52114a00dc1f700090066004800f062a0c6400c86410c86005c0028011062630f400081d50036093410084448033005c0078313062a0c640048c3d00322fe400280110006000463481d50552006c12680a10166063c0d08c20803300040078313062a0c640048c3d0022005c00280710b1e14f417b4017801e002418a831900222de400b801904ba00042cd40198002007200bc0050022003c18983150632002461e8213002e01bc2ac810f01b5005e0078319062a0024002801101720c4c2298c3c800b003c0048315063200445bc8313187a000c0008849002e022c0028019107601ec3ea844f0b3100160048319062a003c1898c3d0002005c0458b5b00222de4001800500de0cb45ce80d30e6900660078313062a0c640048c3d0002005c0458003109200445bc80190faa01e440782d50aea17ea00cc43f07f6114a00bc001000621240078009062a0c640088b79062630f400b8cd90b3200641c9825d101e01e43ea821907f610fc06f801504fd0066013800f06260c5418c8009187a000400b859919b20b5c001884900222de403885170e1e0062013c00f06260c5418c8009187a000400b859919b20b5c001884900222de41c1824d0a7a076c287807100de028c0af80198faa01e44074017801e0c4c18a8319001230f40008003109200445bc80170706093429e814700de028c3ea807900f6203c41d82d50a71005e0078009062a0c640088b7918120764004800f06320c541898c3d002e000c2cb883a8023003c1898315063200243b48c3c801300042a780090e8a012c00883a901b9004600080110032159402380030012157402581c50706161c429824d10961d141c881ff024100660258319001e000c2b28019008e1f5441380270aba00aa013c3a9001100462b280090096009c0008010804f15940238565003200242ae804b00021d1418c800f00061f544138027006a00e43f888470e8612bc3a0404b80120004102402f8ada2282015c02b004e03245b781b31705009e5a68b6503622d2a00cc00904620c6400780030002006c12683f102461c2418480470b2e17f42ff88270faa214c42a87f10ada00d45b240098aca003c18983190012315c00c83cd008e1584189831918ae000c62a80970231006618c8313001e00042b28c190ac20e4c1c88c5500e212e40aa8bf280130c64189800f0006000400f8699001200641c885650726011c26c800500d62124426884b109e0f8c290848d06622c045818bf316e6009c0a8815b101d00660048743079a0eec000869906320c4c0078003172a2fcc0b68171005e0b9417582a3066d00262b28047001e000434c8009072618ec1e383cd000609cc42383950cee12b442a804b0752157400c86008097000c18c855d00322e0c600815b01ca2f2200cc0030ad615c4429857d104d002600f83190626003c001800900d6006428284e3071e15941a5804709560af41b08369080a2e54305873516e50066006800900021a6400f861307220f1c1e6801909ea143c288809300060c5c18c8857109e2144407851b09960b140fd4019857a12bc38b400f800200642a7808300020064055800f0096013400080ab09790136001831305020132025c0930031009e189831909f61aca00cc315062600640468c45000202ac5f782a9003e009c620800307da1bd465886f703962ecc2f08c27013a12e409d4027811a00040558019004e0c4c18a8c4500062fbc1f686f500961bdc0e582a9003e10e421a8bb300b62dc402a8cdf0892094a02dc00107be0e7425c82030c3e0fe4319859480ab0c4c18a8bb317de2dc40ad8104804f0c4c18a8c4500062fbc1f686f50552007c31f8c27004e106425c86ac804f0c4c18a8c4500060fb437a8cb10c7e309c62085e11765006600080ab003e023418a82c10032094c03f8027049a0944027885c804f0234000801f058210dc21986fb002e030415e853507210066160863f013a030437d801787f2100c39d400788760b04042832a800700040398007002e000c0468055000a009c66c85fb0032166202ac01700060234003807300020c0c37d807300020cc2013c017015201ca001c003004e0c5c18a8c07002e001c0398001003e0b045dd8c5f0482015402d85a300c20944431886107ee0fec196842706561f5c5bb810300f22042030c003062e0c54039801f00aa043c00b863f03d6307c030872b0bfe186a030c31700060c540f58c1f003e005c31f8423013a01cc02a810f16b2009c60380010582317c5dd8241000e079408a8bdb023e1a8c047818b0c1e1b543fb81cd0305016e0018317062a01cc00f8055021e2d640138c070002005c1608c5f17760904003886704a218fc2ff8803023e) (ReplayFast.packedGroup 5 0x2400181ad0c9e01642b18c1f07e61b8c37081bb196213145ed801104ae09bc1388c32802317c408d802505e6152419d80bc801f001c0028317062a31742118551000200245dd82c118be000c1c18c070482003c00881ad07ae1b4463e83d9015d00460038005062e0c540008383180e000c04d84070022047407d86ab031631f436a83d90302307c5ac80150042017a008c005062e0c540318b59036a1f4441680370fd9003e0028317062a31742118c5f0bae17cc327810b085617f414985c304661fcc432885f1052216c3ca8c33092600ec0d8810103f208a416d81dc800f158400f80070002003c1b081110695003e0008009001e081400b8023025a157416080d1000e159400c801b008e024415a8437064e0af400e8169003600240f98307061609e412a8649002100761f887090992083c0f982ff05d20b8c18d824e803700140018317104e215442987f1007a15b402e4011800a014413b801101c2006c4498803020221b200dc01b0b3e22242b68830803700bc41c401980020024160800302260c04183830b042a051c13c8255109e1fc4421864902020042003c0090002001c21b8028800f000400480070046005c2ae80d10dce00042ae8009004600140078205025a0d841fc83830aca026c028401780020014004800f040a008c001831708f2157416080d1002e0eec29a8019057a0f2c18283f90706159404d814316be2e846128b7d032a303a00cc0090002008c002800f040a005c23c82c10aba000c2a684370aa60be4126863f01860c441288565104e2134420880f01ee150a00bc02d01d211e41a5840d06c214ac3bd841c801f0004102855d001e0262008c005062e1d6c01e8868801f000400f855d0012008c1028383049a0d8421b82bd001e159400883cb0a5605a421080310e91004600480010046007c2ae82c10c9e0e0c1268361086e15842b28205057a011402c800500060c5c0f8884f10aa1fc401e8101002209dc421401180020e0c1b080090046093421b8048801f000c10e874b00ae0f2c2b0856503920bfc0f98853109603840904009800a000418b831306320c5462d827b001200440078c0d07060d9c1b08017037e1c6a00bc317000a0c64189827b062a316c0008011001e30341c1836716ba0d346358009018e000c1f8813903ae00fc0e88c930d210046002831706320c542ae8c5a801f001418b8319062609ec18a8c5b000208140028317063231ac004831304f60c5462d800116ba00440eb81d916f6109c1b0874b0b310026002831706320c4c13d831518b6000400482050aba2d74635800f181a00440eb81d916f6019c20740118006))) (q (q (ReplayFast.packedGroup 4 0xc5c0038315000a000c0e886ef1906060c0df8c06802b004400f800f062e001c18a80050012003421d8c5f177610dc211800b18c2000c5bb801503ae074437b86ef0dea070c0c28cb1198609d45fb8c5d06760dbc63180410d7630ca00ac007000a0c5c18a8009001a2eec21d8c5f16ee00543478c07002200042cc858707e1005600f800f000e0c5c18a8005001200345dd84230006000436b86d30386324c66181d117ee075c0ec833b036e301a008c317000e0c540028009001a10ec62f8bbb000600041c18427180e2ddc0ec82830d1d003e18b8007062a0014004800d0876317c5dd8239047e09046198c0701de192415d8234801b00cc004400b803e0024003800500020c5c18a82c118be2eec00580e901de2f6c61980af0006097c0ce8cbf04e1002e00580090842107421b84330f1d002e004800b083a156c007400b8a8e0024000800d0016025407480ed07ee1014335816c801f108c2a883e1000200241608007000a0c5c18a8c5d001e0fdc1b88b590022005408585fd05261c241198c07009e06d44144015800e0c5c18a8005000200245dd82c118be175c5888b0f0006158c60f81b307e620bc41b883310621b8c36d85f90a4205240e18c830ea60f5c0ab8c070a0203f43844011869a001418b831518ba15442a38bbb18be) (ReplayFast.packedGroup 3 0xc5461d8565182e0034614801f013a12e42b08c4d001e000c32586c70b4e0a843c0831b1996328a006c0030626001400383170022014c18a8c3b04c20032008c313000a001c18b800905460a945f88c4f003e0cea007c00b03ae0004158400b86260c5c0038005062a30ec005800d8ac23132005c009062e0c4c0028315000e30ec00181d10de231f42b2855d182e31241128199033a0f0c5a881ad04c23014009818d1852063c123870303bd001e0078317000e0c540028009001a10ec62f8423001631840008011069a00540eb801718ba17d413a879103120ac42b94017802a075c00880010af6166200ac015001e)) (q (ReplayFast.packedGroup 1 0x15842ae8c17189a31240068c2901de007c31f809d0efe003c62783550d9a16642cd8c4b024e19142fa831b10aa0a3437f400f80120c4c18b8007000a) (ReplayFast.packedGroup 0 0xcfa0c5418983170002000c0028009000e30ec00581d70aca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26550 : (runProg 6 (evenMask 217) (s26550,get4 s26550 0) p26550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h51 h55 h57 h74 h79 h85 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s26550 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z4103,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u32 Z1209 32),Z5751,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),Z7468,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3078⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4587,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1419 32),Z6116,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2235,Z3328⟩,⟨⟨Z522,Z5156,Z522,Z522⟩,⟨(R u96 Z1645 96),Z6541,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2363 48),Z3560⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5543,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1871,Z7014,Z1871,Z1871⟩,(R u115 Z2663 115),Z3825⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4179,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1247 96),Z5825,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7598,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z298,Z4727,Z298,Z298⟩,⟨Z1466,(R Z6212 u74 74),Z1466,Z1466⟩,Z2266,Z3394⟩,⟨⟨Z569,Z5335,Z569,Z569⟩,⟨(R (R Z1737 u2 2) u50 50),Z6603,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R u48 Z2406 48),Z3652⟩,⟨⟨(R u115 Z969 115),Z5575,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u118 Z1953 118),Z7146,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u55 Z2796 55),Z3858⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4371,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1327,Z5862,Z1327,Z1327⟩,⟨Z2183,Z7738,Z2183,Z2183⟩,(R u118 Z3189 118)⟩,⟨⟨(R u79 Z344 79),Z4900,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1532 32),Z6320,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2310,Z3437⟩,⟨⟨(R u79 Z657 79),Z5393,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1798,(R Z6750 u74 74),Z1798,Z1798⟩,(R u48 Z2471 48),Z3699⟩,⟨⟨Z1036,Z5662,Z1036,Z1036⟩,⟨(R u55 Z1993 55),(R Z7265 u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R (R Z2967 u50 50) u57 57),Z3876⟩⟩,⟨⟨⟨Z191,Z4435,Z191,Z191⟩,⟨Z1375,Z6008,Z1375,Z1375⟩,⟨Z2209,Z7774,Z2209,Z2209⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z404 u80 80),Z5043,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1599 96),Z6420,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2334,Z3503⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5513,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1845,Z6860,Z1845,Z1845⟩,(R u115 (R u113 Z2615 113) 115),Z3760⟩,⟨⟨(R u118 Z1140 118),Z5706,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2030,Z7371,Z2030,Z2030⟩,(R (R Z3021 u51 51) u57 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4119,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1218 32),Z5766,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2079,Z7532,Z2079,Z2079⟩,Z3099⟩,⟨⟨Z283,Z4639,Z283,Z283⟩,⟨(R u32 Z1431 32),Z6140,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2240,Z3337⟩,⟨⟨(R u79 Z539 79),Z5177,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1651 96),Z6560,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2377 112),Z3579⟩,⟨⟨Z923,Z5550,Z923,Z923⟩,⟨Z1899,Z7098,Z1899,Z1899⟩,Z2674,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4263,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5833,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2146,Z7689,Z2146,Z2146⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4764,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u21 Z1486 21),Z6252,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2275 112),Z3412⟩,⟨⟨Z591,Z5339,Z591,Z591⟩,⟨Z1756,Z6628,Z1756,Z1756⟩,(R u112 Z2430 112),Z3658⟩,⟨⟨(R u115 Z980 115),Z5581,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1957,(R Z7207 u74 74),Z1957,Z1957⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3862⟩⟩,⟨⟨⟨Z179,Z4387,Z179,Z179⟩,⟨Z1342,Z5871,Z1342,Z1342⟩,⟨(R Z2187 u74 74),Z7742,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3207⟩,⟨⟨Z354,Z4920,Z354,Z354⟩,⟨(R u96 Z1547 96),Z6344,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2315,Z3452⟩,⟨⟨Z663,Z5404,Z663,Z663⟩,⟨(R u115 Z1811 115),Z6798,(R u115 Z1811 115),(R u115 Z1811 115)⟩,(R u112 Z2475 112),Z3706⟩,⟨⟨Z1040,Z5681,Z1040,Z1040⟩,⟨Z2007,(R Z7272 u74 74),Z2007,Z2007⟩,Z2988,Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4459,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1385,(R Z6036 u74 74),Z1385,Z1385⟩,⟨Z2218,Z7781,Z2218,Z2218⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u65 Z447 65),Z5055,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1603 96),Z6444,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2340,Z3512⟩,⟨⟨(R u79 Z770 79),Z5526,(R u79 Z770 79),(R u79 Z770 79)⟩,⟨Z1851,Z6922,Z1851,Z1851⟩,Z2628,Z3764⟩,⟨⟨(R u21 Z1160 21),Z5727,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2039 48),Z7415,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u115 Z3033 115),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4139,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1232 96),Z5775,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,Z7543,Z2110,Z2110⟩,Z3104⟩,⟨⟨Z289,Z4671,Z289,Z289⟩,⟨(R u96 Z1445 96),Z6164,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2248 48),Z3353⟩,⟨⟨(R u79 Z545 79),Z5188,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6571,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,(R u112 Z2387 112),Z3620⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5562,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7128,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u118 Z2776 118),Z3843⟩⟩,⟨⟨⟨Z139,Z4283,Z139,Z139⟩,⟨Z1292,Z5842,Z1292,Z1292⟩,⟨Z2162,Z7696,Z2162,Z2162⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z332,Z4837,Z332,Z332⟩,⟨Z1511,Z6272,Z1511,Z1511⟩,(R u112 Z2285 112),Z3422⟩,⟨⟨(R Z616 u80 80),Z5361,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6652,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R u112 (R u79 Z2434 79) 112),Z3668⟩,⟨⟨Z993,Z5586,Z993,Z993⟩,⟨Z1963,(R Z7239 u74 74),Z1963,Z1963⟩,(R u118 Z2878 118),Z3868⟩⟩,⟨⟨⟨Z183,Z4403,Z183,Z183⟩,⟨(R Z1357 u74 74),(R Z5964 u74 74),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2193,Z7748,Z2193,Z2193⟩,Z3249⟩,⟨⟨Z377,Z4975,Z377,Z377⟩,⟨(R u96 Z1557 96),Z6372,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2319,Z3489⟩,⟨⟨Z676,Z5412,Z676,Z676⟩,⟨Z1821,Z6840,Z1821,Z1821⟩,(R u112 Z2481 112),Z3715⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5686,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2018,Z7353,Z2018,Z2018⟩,(R (R Z2996 u114 114) u121 121),Z3987⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4511,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1407,Z6052,Z1407,Z1407⟩,⟨Z2226,Z7802,Z2226,Z2226⟩,Z3318⟩,⟨⟨Z471,Z5087,Z471,Z471⟩,⟨(R u96 Z1607 96),Z6508,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2344,Z3519⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z5532,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,⟨Z1857,Z6992,Z1857,Z1857⟩,Z2648,Z3773⟩,⟨⟨(R Z1195 u85 85),Z5739,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2048 48),Z7445,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3048 u121 121),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4159,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1241 96),Z5787,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7590,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3115⟩,⟨⟨Z293,Z4699,Z293,Z293⟩,⟨(R u96 Z1452 96),(R Z6192 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2255 48),Z3378⟩,⟨⟨(R u79 Z557 79),Z5329,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6592,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2401,Z3642⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5568,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1924,Z7136,Z1924,Z1924⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3854⟩⟩,⟨⟨⟨Z160,Z4311,Z160,Z160⟩,⟨Z1307,Z5852,Z1307,Z1307⟩,⟨Z2168,Z7705,Z2168,Z2168⟩,(R Z3179 u54 54)⟩,⟨⟨Z336,Z4881,Z336,Z336⟩,⟨(R Z1516 u85 85),Z6300,(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z2295,Z3432⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5374,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6704,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u48 Z2457 48),Z3675⟩,⟨⟨Z1015,Z5642,Z1015,Z1015⟩,⟨Z1972,(R Z7255 u74 74),Z1972,Z1972⟩,Z2946,Z3872⟩⟩,⟨⟨⟨Z187,Z4419,Z187,Z187⟩,⟨Z1362,Z5992,Z1362,Z1362⟩,⟨Z2204,Z7757,Z2204,Z2204⟩,Z3260⟩,⟨⟨Z382,Z5017,Z382,Z382⟩,⟨(R u96 Z1561 96),Z6400,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2329,Z3496⟩,⟨⟨Z697,Z5430,Z697,Z697⟩,⟨Z1839,Z6848,Z1839,Z1839⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3733⟩,⟨⟨(R u21 Z1101 21),Z5694,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2026 u119 119),Z7361,(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3005,Z4007⟩⟩,⟨⟨⟨Z262,Z4535,Z262,Z262⟩,⟨Z1411,Z6100,Z1411,Z1411⟩,Z2230,Z3322⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5134,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1640 32),Z6532,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u48 Z2352 48),Z3525⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5538,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1865,Z7002,Z1865,Z1865⟩,(R u115 Z2659 115),Z3800⟩,⟨⟨(R Z1199 u119 119),Z5746,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2064 112),Z7454,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3066,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1210 32),Z5752,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),Z7513,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3080⟩,⟨⟨Z276,Z4611,Z276,Z276⟩,⟨(R u32 Z1420 32),Z6120,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2236,Z3331⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u15 15),Z5168,(R (R (R Z534 u3 3) u9 9) u15 15),(R (R (R Z534 u3 3) u9 9) u15 15)⟩,⟨(R u96 Z1647 96),Z6543,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2364 48),Z3561⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5545,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1894 u5 5) u53 53),Z7016,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,(R u115 Z2664 115),Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4183,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,Z5827,Z1254,Z1254⟩,⟨Z2136,Z7605,Z2136,Z2136⟩,Z3135⟩,⟨⟨Z299,Z4737,Z299,Z299⟩,⟨(R u21 Z1483 21),(R Z6224 u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2269 112),Z3395⟩,⟨⟨Z580,Z5336,Z580,Z580⟩,⟨Z1749,Z6608,Z1749,Z1749⟩,(R u48 Z2409 48),Z3653⟩,⟨⟨(R u115 Z971 115),Z5576,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1954,Z7152,Z1954,Z1954⟩,(R u55 Z2797 55),Z3859⟩⟩,⟨⟨⟨Z173,Z4375,Z173,Z173⟩,⟨Z1328,Z5865,Z1328,Z1328⟩,⟨(R Z2184 u74 74),Z7739,(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u118 Z3192 118)⟩,⟨⟨(R u79 Z346 79),Z4902,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1533 32),Z6324,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2312,Z3439⟩,⟨⟨(R u79 Z658 79),Z5394,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u115 Z1799 115),(R Z6751 u74 74),(R u115 Z1799 115),(R u115 Z1799 115)⟩,(R u112 Z2472 112),Z3701⟩,⟨⟨Z1037,Z5668,Z1037,Z1037⟩,⟨(R u55 Z1996 55),(R Z7266 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R (R Z2970 u50 50) u57 57),Z3877⟩⟩,⟨⟨⟨Z192,Z4439,Z192,Z192⟩,⟨Z1376,Z6020,Z1376,Z1376⟩,⟨Z2210,Z7775,Z2210,Z2210⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z405 u80 80),Z5046,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1600 96),Z6424,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2335,Z3505⟩,⟨⟨(R u79 Z761 79),Z5520,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨Z1846,Z6861,Z1846,Z1846⟩,(R u115 (R u113 Z2616 113) 115),Z3761⟩,⟨⟨(R Z1142 u85 85),Z5707,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2032 48),Z7374,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3023 u51 51) u57 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1219 32),Z5767,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z7536,Z2083,Z2083⟩,Z3100⟩,⟨⟨Z284,Z4647,Z284,Z284⟩,⟨(R u32 Z1432 32),Z6144,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2242,Z3339⟩,⟨⟨Z541,Z5181,Z541,Z541⟩,⟨(R u96 Z1652 96),Z6564,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2378 112),Z3613⟩,⟨⟨Z926,Z5559,Z926,Z926⟩,⟨Z1901,Z7099,Z1901,Z1901⟩,(R Z2680 u114 114),Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4271,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5834,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2156,Z7690,Z2156,Z2156⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),Z4795,(R (R (R Z326 u3 3) u5 5) u15 15),(R (R (R Z326 u3 3) u5 5) u15 15)⟩,⟨Z1502,Z6260,Z1502,Z1502⟩,(R u112 Z2279 112),Z3413⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5353,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6632,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u112 (R u79 Z2431 79) 112),Z3660⟩,⟨⟨(R Z983 u81 81),Z5582,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u118 Z1958 118),(R Z7209 u74 74),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3863⟩⟩,⟨⟨⟨Z180,Z4391,Z180,Z180⟩,⟨(R Z1354 u74 74),Z5872,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2188 u74 74),Z7745,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u55 Z3222 55)⟩,⟨⟨Z359,Z4948,Z359,Z359⟩,⟨(R u96 Z1548 96),Z6348,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2316,Z3454⟩,⟨⟨Z664,Z5405,Z664,Z664⟩,⟨(R Z1813 u97 97),Z6799,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u112 Z2477 112),Z3708⟩,⟨⟨Z1041,Z5683,Z1041,Z1041⟩,⟨Z2010,Z7312,Z2010,Z2010⟩,Z2991,Z3886⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4467,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1386,Z6040,Z1386,Z1386⟩,⟨Z2219,Z7797,Z2219,Z2219⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u65 Z449 65),Z5056,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u79 Z1604 79) 96),Z6448,(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,Z2341,Z3514⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z5528,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,⟨Z1853,Z6951,Z1853,Z1853⟩,Z2645,Z3767⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z5728,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u48 Z2041 48),Z7434,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u115 Z3034 115),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1235 96),Z5776,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2113,Z7544,Z2113,Z2113⟩,Z3105⟩,⟨⟨Z290,Z4679,Z290,Z290⟩,⟨(R u96 Z1446 96),Z6168,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2249 48),Z3357⟩,⟨⟨Z548,Z5189,Z548,Z548⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u112 Z2388 112),Z3632⟩,⟨⟨Z936,Z5563,Z936,Z936⟩,⟨(R (R Z1920 u97 97) u117 117),Z7129,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u118 Z2780 118),Z3847⟩⟩,⟨⟨⟨Z141,Z4291,Z141,Z141⟩,⟨(R (R Z1304 u81 81) u121 121),Z5848,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2164,Z7697,Z2164,Z2164⟩,Z3158⟩,⟨⟨Z333,Z4848,Z333,Z333⟩,⟨(R Z1513 u85 85),Z6284,(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u112 Z2286 112),Z3424⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z5362,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨Z1765,Z6664,Z1765,Z1765⟩,(R u112 Z2435 112),Z3671⟩,⟨⟨Z999,Z5597,Z999,Z999⟩,⟨(R u118 Z1967 118),(R Z7248 u74 74),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u118 Z2879 118),Z3869⟩⟩,⟨⟨⟨Z184,Z4407,Z184,Z184⟩,⟨(R Z1358 u74 74),Z5968,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2200,Z7751,Z2200,Z2200⟩,Z3250⟩,⟨⟨Z378,Z4998,Z378,Z378⟩,⟨(R u96 Z1558 96),Z6380,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2326,Z3491⟩,⟨⟨Z689,Z5414,Z689,Z689⟩,⟨Z1822,Z6841,Z1822,Z1822⟩,(R u112 Z2482 112),Z3716⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5689,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2021,Z7354,Z2021,Z2021⟩,(R (R Z2997 u114 114) u121 121),Z3991⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4515,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1408,Z6076,Z1408,Z1408⟩,⟨Z2227,Z7805,Z2227,Z2227⟩,Z3319⟩,⟨⟨Z472,Z5111,Z472,Z472⟩,⟨(R u96 (R u79 Z1608 79) 96),Z6512,(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,Z2345,Z3521⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z5534,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,⟨Z1858,Z6994,Z1858,Z1858⟩,(R (R Z2649 u50 50) u51 51),Z3774⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5740,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2050 48),Z7446,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3052,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4163,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1242 96),Z5788,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2131 u97 97),Z7595,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3121⟩,⟨⟨Z294,Z4707,Z294,Z294⟩,⟨(R u96 Z1456 96),(R Z6196 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2259 48),Z3385⟩,⟨⟨Z562,Z5330,Z562,Z562⟩,⟨Z1712,Z6596,Z1712,Z1712⟩,(R u48 Z2402 48),Z3644⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5570,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1945 u54 54),Z7137,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3855⟩⟩,⟨⟨⟨Z161,Z4315,Z161,Z161⟩,⟨Z1315,Z5857,Z1315,Z1315⟩,⟨Z2170,Z7733,Z2170,Z2170⟩,Z3181⟩,⟨⟨(R u79 Z340 79),Z4885,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1517 u85 85),Z6308,(R Z1517 u85 85),(R Z1517 u85 85)⟩,Z2305,Z3433⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),Z5378,(R (R (R Z644 u5 5) u9 9) u15 15),(R (R (R Z644 u5 5) u9 9) u15 15)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6708,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u48 Z2458 48),Z3677⟩,⟨⟨Z1018,Z5649,Z1018,Z1018⟩,⟨Z1977,(R Z7257 u74 74),Z1977,Z1977⟩,Z2958,Z3873⟩⟩,⟨⟨⟨Z188,Z4423,Z188,Z188⟩,⟨Z1371,Z5996,Z1371,Z1371⟩,⟨Z2205,Z7769,Z2205,Z2205⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z400 u80 80),Z5019,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u32 Z1573 32),Z6408,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2330,Z3498⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5453,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1840,Z6849,Z1840,Z1840⟩,(R u115 (R u113 Z2603 113) 115),Z3756⟩,⟨⟨(R u118 Z1134 118),Z5697,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2027 u119 119),Z7362,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3006,Z4011⟩⟩,⟨⟨⟨Z263,Z4551,Z263,Z263⟩,⟨Z1412,(R Z6104 u74 74),Z1412,Z1412⟩,Z2231,Z3324⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5137,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1642 32),Z6533,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2359 48),Z3553⟩,⟨⟨Z883,Z5539,Z883,Z883⟩,⟨Z1866,Z7009,Z1866,Z1866⟩,(R u115 Z2660 115),Z3820⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5747,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2065 112),Z7460,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3074,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4111,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1215 32),Z5764,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),Z7523,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3081⟩,⟨⟨Z277,Z4619,Z277,Z277⟩,⟨(R u32 Z1425 32),Z6128,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2237,Z3333⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5171,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1648 96),Z6544,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2375 112),Z3564⟩,⟨⟨Z920,Z5547,Z920,Z920⟩,⟨(R (R Z1896 u5 5) u53 53),Z7058,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,Z2671,Z3828⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4187,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1255,Z5831,Z1255,Z1255⟩,⟨Z2144,Z7606,Z2144,Z2144⟩,Z3141⟩,⟨⟨Z300,Z4744,Z300,Z300⟩,⟨(R u21 Z1484 21),(R Z6228 u74 74),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2273 112),Z3397⟩,⟨⟨Z588,Z5337,Z588,Z588⟩,⟨Z1751,Z6620,Z1751,Z1751⟩,(R u112 Z2428 112),Z3654⟩,⟨⟨(R u115 Z972 115),Z5579,(R u115 Z972 115),(R u115 Z972 115)⟩,⟨Z1955,(R Z7202 u74 74),Z1955,Z1955⟩,(R u55 Z2807 55),Z3860⟩⟩,⟨⟨⟨Z174,Z4379,Z174,Z174⟩,⟨Z1333,Z5868,Z1333,Z1333⟩,⟨(R Z2185 u74 74),Z7740,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u118 Z3193 118)⟩,⟨⟨Z349,Z4903,Z349,Z349⟩,⟨(R u32 Z1535 32),Z6328,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2313,Z3446⟩,⟨⟨(R u79 Z659 79),Z5395,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u115 Z1801 115),(R Z6758 u74 74),(R u115 Z1801 115),(R u115 Z1801 115)⟩,(R u112 Z2473 112),Z3703⟩,⟨⟨Z1038,Z5669,Z1038,Z1038⟩,⟨Z1999,(R Z7269 u74 74),Z1999,Z1999⟩,(R (R Z2971 u50 50) u57 57),Z3878⟩⟩,⟨⟨⟨Z193,Z4447,Z193,Z193⟩,⟨Z1380,Z6024,Z1380,Z1380⟩,⟨Z2211,Z7776,Z2211,Z2211⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u65 Z443 65),Z5052,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 (R u79 Z1601 79) 96),Z6428,(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,Z2338,Z3506⟩,⟨⟨(R u79 Z767 79),Z5521,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1847,Z6863,Z1847,Z1847⟩,(R u115 (R u113 Z2617 113) 115),Z3762⟩,⟨⟨Z1148,Z5713,Z1148,Z1148⟩,⟨(R u48 Z2035 48),Z7375,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3025 u51 51) u57 57),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4131,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1221 32),Z5770,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z7539,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3101⟩,⟨⟨Z286,Z4651,Z286,Z286⟩,⟨(R u96 Z1440 96),Z6148,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2243 48),Z3341⟩,⟨⟨Z542,Z5182,Z542,Z542⟩,⟨(R u96 Z1654 96),Z6568,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2385 112),Z3615⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5560,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1906,Z7100,Z1906,Z1906⟩,(R u118 Z2774 118),Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4275,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1281,Z5836,Z1281,Z1281⟩,⟨Z2158,Z7691,Z2158,Z2158⟩,(R Z3155 u117 117)⟩,⟨⟨Z329,Z4798,Z329,Z329⟩,⟨Z1505,Z6264,Z1505,Z1505⟩,(R u112 Z2280 112),Z3417⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z5359,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6644,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R u112 Z2432 112),Z3663⟩,⟨⟨Z989,Z5583,Z989,Z989⟩,⟨(R u118 Z1960 118),(R Z7219 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2840,Z3866⟩⟩,⟨⟨⟨Z181,Z4395,Z181,Z181⟩,⟨Z1355,Z5956,Z1355,Z1355⟩,⟨Z2189,Z7746,Z2189,Z2189⟩,(R u55 Z3225 55)⟩,⟨⟨Z366,Z4950,Z366,Z366⟩,⟨(R u96 Z1549 96),Z6352,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2317,Z3456⟩,⟨⟨Z669,Z5406,Z669,Z669⟩,⟨Z1818,Z6811,Z1818,Z1818⟩,(R u112 Z2478 112),Z3710⟩,⟨⟨(R u21 Z1044 21),Z5684,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2014,Z7322,Z2014,Z2014⟩,(R (R Z2993 u114 114) u121 121),Z3975⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4499,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1400,Z6044,Z1400,Z1400⟩,⟨Z2223,Z7800,Z2223,Z2223⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u65 Z450 65),Z5081,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1605 96),Z6500,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2342,Z3515⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z5529,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,⟨Z1854,Z6963,Z1854,Z1854⟩,Z2646,Z3769⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z5730,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u48 Z2044 48),Z7435,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3044,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4151,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1236 96),Z5777,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2116,Z7588,Z2116,Z2116⟩,Z3108⟩,⟨⟨Z291,Z4683,Z291,Z291⟩,⟨(R u96 Z1450 96),(R Z6172 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2253 48),Z3359⟩,⟨⟨(R u79 Z550 79),Z5191,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6576,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u112 Z2389 112),Z3639⟩,⟨⟨Z941,Z5564,Z941,Z941⟩,⟨(R (R Z1922 u97 97) u117 117),Z7130,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3849⟩⟩,⟨⟨⟨Z158,Z4299,Z158,Z158⟩,⟨(R (R Z1305 u81 81) u121 121),Z5849,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2165,Z7702,Z2165,Z2165⟩,Z3165⟩,⟨⟨(R u79 Z334 79),Z4861,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1514 u85 85),Z6288,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2287 112),Z3427⟩,⟨⟨Z618,Z5367,Z618,Z618⟩,⟨Z1770,Z6668,Z1770,Z1770⟩,(R u112 (R u79 Z2436 79) 112),Z3672⟩,⟨⟨Z1005,Z5616,Z1005,Z1005⟩,⟨Z1968,(R Z7249 u74 74),Z1968,Z1968⟩,(R u118 Z2882 118),Z3870⟩⟩,⟨⟨⟨Z185,Z4411,Z185,Z185⟩,⟨(R Z1359 u74 74),Z5980,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2202,Z7752,Z2202,Z2202⟩,(R Z3258 u119 119)⟩,⟨⟨Z379,Z5001,Z379,Z379⟩,⟨(R u96 Z1559 96),Z6392,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2327,Z3493⟩,⟨⟨Z694,Z5416,Z694,Z694⟩,⟨Z1828,Z6842,Z1828,Z1828⟩,(R u112 Z2484 112),Z3724⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5691,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z2024 u119 119),Z7355,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z2998 u114 114),Z3995⟩⟩,⟨⟨⟨Z247,Z4523,Z247,Z247⟩,⟨Z1409,Z6080,Z1409,Z1409⟩,⟨Z2228,Z7815,Z2228,Z2228⟩,Z3320⟩,⟨⟨Z475,Z5114,Z475,Z475⟩,⟨(R u32 Z1636 32),Z6524,(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2348,Z3522⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5536,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1859,Z6995,Z1859,Z1859⟩,(R (R Z2650 u50 50) u51 51),Z3793⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5742,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2058 112),Z7452,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3054,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1244 96),Z5816,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7596,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z295,Z4711,Z295,Z295⟩,⟨(R u96 Z1457 96),(R Z6200 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2260 48),Z3388⟩,⟨⟨Z565,Z5332,Z565,Z565⟩,⟨Z1723,Z6600,Z1723,Z1723⟩,(R u48 Z2403 48),Z3649⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5573,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1946,Z7138,Z1946,Z1946⟩,(R u118 (R Z2786 u114 114) 118),Z3856⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4319,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1316,Z5859,Z1316,Z1316⟩,⟨Z2176,Z7734,Z2176,Z2176⟩,(R Z3182 u54 54)⟩,⟨⟨(R u79 Z341 79),Z4887,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1518 u85 85),Z6312,(R Z1518 u85 85),(R Z1518 u85 85)⟩,Z2306,Z3434⟩,⟨⟨(R u79 Z645 79),Z5380,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1796,Z6712,Z1796,Z1796⟩,(R u48 Z2462 48),Z3680⟩,⟨⟨Z1025,Z5651,Z1025,Z1025⟩,⟨(R u55 Z1989 55),(R Z7258 u74 74),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z2959,Z3874⟩⟩,⟨⟨⟨Z189,Z4427,Z189,Z189⟩,⟨Z1373,Z6000,Z1373,Z1373⟩,⟨Z2207,Z7770,Z2207,Z2207⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z401 u80 80),Z5020,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u32 Z1577 32),Z6412,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2332,Z3500⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5505,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1843,Z6856,Z1843,Z1843⟩,(R u115 (R u113 Z2604 113) 115),Z3758⟩,⟨⟨(R u118 Z1137 118),Z5702,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z2028 u119 119),Z7363,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3009,Z4015⟩⟩,⟨⟨⟨Z267,Z4575,Z267,Z267⟩,⟨(R u32 Z1414 32),Z6108,(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2232,Z3325⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5147,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1643 96),Z6535,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2360 48),Z3555⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5540,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1869,Z7010,Z1869,Z1869⟩,(R u115 Z2661 115),Z3821⟩,⟨⟨Z1201,Z5748,Z1201,Z1201⟩,⟨(R u112 Z2067 112),Z7461,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3075,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1216 32),Z5765,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),Z7531,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3092⟩,⟨⟨Z282,Z4635,Z282,Z282⟩,⟨(R u32 Z1426 32),Z6136,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2238,Z3335⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u15 15),Z5174,(R (R (R Z538 u3 3) u9 9) u15 15),(R (R (R Z538 u3 3) u9 9) u15 15)⟩,⟨(R u96 Z1649 96),Z6548,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2376 112),Z3572⟩,⟨⟨Z921,Z5548,Z921,Z921⟩,⟨(R (R Z1897 u5 5) u53 53),Z7097,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,Z2673,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4259,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5832,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2145,Z7688,Z2145,Z2145⟩,Z3147⟩,⟨⟨Z310,Z4761,Z310,Z310⟩,⟨Z1485,Z6244,Z1485,Z1485⟩,(R u112 Z2274 112),Z3399⟩,⟨⟨Z590,Z5338,Z590,Z590⟩,⟨Z1753,Z6624,Z1753,Z1753⟩,(R u112 Z2429 112),Z3656⟩,⟨⟨Z979,Z5580,Z979,Z979⟩,⟨(R u118 Z1956 118),(R Z7206 u74 74),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3861⟩⟩,⟨⟨⟨Z177,Z4383,Z177,Z177⟩,⟨Z1335,Z5870,Z1335,Z1335⟩,⟨(R Z2186 u74 74),Z7741,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u118 Z3201 118)⟩,⟨⟨Z353,Z4917,Z353,Z353⟩,⟨(R u96 Z1546 96),Z6340,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2314,Z3447⟩,⟨⟨(R u79 Z660 79),Z5401,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u115 Z1808 115),Z6769,(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u112 Z2474 112),Z3704⟩,⟨⟨Z1039,Z5671,Z1039,Z1039⟩,⟨Z2004,(R Z7270 u74 74),Z2004,Z2004⟩,Z2984,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4455,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1381,Z6032,Z1381,Z1381⟩,⟨Z2217,Z7779,Z2217,Z2217⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u65 Z446 65),Z5053,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1602 96),Z6440,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2339,Z3510⟩,⟨⟨(R u79 Z768 79),Z5524,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1848,(R Z6909 u74 74),Z1848,Z1848⟩,(R (R u115 Z2626 115) u119 119),Z3763⟩,⟨⟨(R u55 Z1155 55),Z5716,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u48 Z2038 48),Z7403,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u115 Z3030 115),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4135,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u96 Z1229 96),Z5772,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7540,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3103⟩,⟨⟨Z288,Z4663,Z288,Z288⟩,⟨(R u96 Z1444 96),Z6160,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2247 48),Z3352⟩,⟨⟨(R u79 Z544 79),Z5186,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1656 96),Z6569,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2386 112),Z3616⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5561,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1912,Z7118,Z1912,Z1912⟩,(R u118 Z2775 118),Z3842⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4279,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1286,Z5837,Z1286,Z1286⟩,⟨Z2159,Z7695,Z2159,Z2159⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R u79 Z331 79),Z4812,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1508,Z6268,Z1508,Z1508⟩,(R u112 Z2281 112),Z3418⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z5360,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6648,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R u112 Z2433 112),Z3665⟩,⟨⟨Z992,Z5585,Z992,Z992⟩,⟨(R u118 Z1962 118),(R Z7221 u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z2866 u54 54),Z3867⟩⟩,⟨⟨⟨Z182,Z4399,Z182,Z182⟩,⟨(R Z1356 u74 74),Z5960,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2191,Z7747,Z2191,Z2191⟩,Z3234⟩,⟨⟨Z374,Z4971,Z374,Z374⟩,⟨(R u96 Z1556 96),Z6368,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2318,Z3488⟩,⟨⟨Z671,Z5407,Z671,Z671⟩,⟨Z1819,Z6839,Z1819,Z1819⟩,(R u112 Z2479 112),Z3712⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5685,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2016,Z7345,Z2016,Z2016⟩,(R (R Z2994 u114 114) u121 121),Z3979⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4503,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1402,Z6048,Z1402,Z1402⟩,⟨Z2224,Z7801,Z2224,Z2224⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u65 Z452 65),Z5086,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u79 Z1606 79) 96),Z6504,(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,Z2343,Z3517⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z5531,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,⟨Z1856,Z6964,Z1856,Z1856⟩,Z2647,Z3771⟩,⟨⟨(R u55 Z1167 55),Z5731,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2047 48),Z7444,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u115 Z3045 115),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4155,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1238 96),Z5785,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2122,Z7589,Z2122,Z2122⟩,Z3109⟩,⟨⟨Z292,Z4691,Z292,Z292⟩,⟨(R u96 Z1451 96),(R Z6184 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2254 48),Z3376⟩,⟨⟨(R u79 Z551 79),Z5192,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6580,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u112 Z2390 112),Z3641⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5565,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7131,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3852⟩⟩,⟨⟨⟨Z159,Z4303,Z159,Z159⟩,⟨(R (R Z1306 u81 81) u121 121),Z5851,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2167,Z7704,Z2167,Z2167⟩,Z3177⟩,⟨⟨(R u79 Z335 79),Z4867,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1515,Z6292,Z1515,Z1515⟩,Z2292,Z3430⟩,⟨⟨Z628,Z5372,Z628,Z628⟩,⟨(R (R Z1788 u3 3) u51 51),Z6672,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u112 (R u79 Z2437 79) 112),Z3674⟩,⟨⟨Z1014,Z5637,Z1014,Z1014⟩,⟨(R u118 Z1969 118),(R Z7250 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z2891 u119 119),Z3871⟩⟩,⟨⟨⟨Z186,Z4415,Z186,Z186⟩,⟨Z1360,Z5988,Z1360,Z1360⟩,⟨Z2203,Z7753,Z2203,Z2203⟩,(R Z3259 u119 119)⟩,⟨⟨Z380,Z5014,Z380,Z380⟩,⟨(R u96 Z1560 96),Z6396,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2328,Z3495⟩,⟨⟨Z695,Z5417,Z695,Z695⟩,⟨Z1834,Z6846,Z1834,Z1834⟩,(R u112 (R Z2487 u80 80) 112),Z3726⟩,⟨⟨Z1095,Z5692,Z1095,Z1095⟩,⟨Z2025,Z7356,Z2025,Z2025⟩,Z2999,Z3999⟩⟩,⟨⟨⟨Z261,Z4531,Z261,Z261⟩,⟨Z1410,Z6092,Z1410,Z1410⟩,Z2229,Z3321⟩,⟨⟨Z478,Z5126,Z478,Z478⟩,⟨(R u32 Z1638 32),Z6528,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u48 Z2350 48),Z3524⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5537,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1860,Z7001,Z1860,Z1860⟩,(R (R Z2652 u50 50) u51 51),Z3794⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5743,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2061 112),Z7453,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3055,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4175,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z1245 96),Z5824,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2134 u97 97) u121 121),Z7597,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z296,Z4719,Z296,Z296⟩,⟨(R u96 Z1458 96),(R Z6208 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2261 48),Z3393⟩,⟨⟨Z567,Z5334,Z567,Z567⟩,⟨(R (R Z1735 u2 2) u50 50),Z6601,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R u48 Z2404 48),Z3651⟩,⟨⟨Z968,Z5574,Z968,Z968⟩,⟨Z1951,Z7145,Z1951,Z1951⟩,(R u55 Z2795 55),Z3857⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4335,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1317,Z5861,Z1317,Z1317⟩,⟨Z2179,Z7735,Z2179,Z2179⟩,(R Z3184 u54 54)⟩,⟨⟨(R u79 Z343 79),Z4899,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1520 32),Z6316,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2308,Z3436⟩,⟨⟨Z654,Z5381,Z654,Z654⟩,⟨(R u115 Z1797 115),Z6741,(R u115 Z1797 115),(R u115 Z1797 115)⟩,(R u48 Z2465 48),Z3697⟩,⟨⟨Z1031,Z5652,Z1031,Z1031⟩,⟨Z1990,(R Z7262 u74 74),Z1990,Z1990⟩,Z2962,Z3875⟩⟩,⟨⟨⟨Z190,Z4431,Z190,Z190⟩,⟨Z1374,Z6004,Z1374,Z1374⟩,⟨Z2208,Z7773,Z2208,Z2208⟩,Z3264⟩,⟨⟨(R Z403 u80 80),Z5032,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1579 32),Z6416,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2333,Z3501⟩,⟨⟨(R Z721 u80 80),Z5508,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1844,Z6857,Z1844,Z1844⟩,(R u115 (R u113 Z2605 113) 115),Z3759⟩,⟨⟨(R u118 Z1139 118),Z5704,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z2029 u119 119),Z7370,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3018,Z4019⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4579,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1418 32),Z6112,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2233,Z3326⟩,⟨⟨Z512,Z5153,Z512,Z512⟩,⟨(R u96 Z1644 96),Z6536,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2361 48),Z3559⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5541,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1870,Z7013,Z1870,Z1870⟩,(R u115 Z2662 115),Z3823⟩,⟨⟨(R u32 Z1206 32),Z5749,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),Z7462,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3077,Z4095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26550 ok26550)
