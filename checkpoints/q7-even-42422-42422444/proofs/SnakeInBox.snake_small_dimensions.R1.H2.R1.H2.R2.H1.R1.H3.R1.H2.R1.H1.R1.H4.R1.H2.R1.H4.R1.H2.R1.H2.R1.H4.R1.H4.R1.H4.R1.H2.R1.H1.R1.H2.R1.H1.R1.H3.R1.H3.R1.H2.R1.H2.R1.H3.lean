import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s23777 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8043555121041219354652) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 88521021407258) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 78070292037646) (lf 61028197556295) (lf 61028197556295)) (node (lf 2105473) (lf 134148204118124) (lf 2105473) (lf 2105473))) (node (node (lf 42334217707533) (lf 8043744273325080887326) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 17247862858) (lf 11879653521) (lf 11879653521)) (node (lf 1108004270018969750) (lf 891795196839772182) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3195173)) (node (node (lf 5704491033) (lf 8043681238323460374586) (lf 5704491033) (lf 5704491033)) (node (lf 12819325083) (lf 747672309900558344) (lf 12819325083) (lf 12819325083)) (node (lf 14967038159) (lf 747687705479266340) (lf 14967038159) (lf 14967038159)) (lf 3375457)) (node (node (lf 120407194820747) (lf 1157559253780561928) (lf 120407194820747) (lf 120407194820747)) (node (lf 116561924391109) (lf 747674512145039372) (lf 116561924391109) (lf 116561924391109)) (node (lf 140753663295664) (lf 1098969576329035814) (lf 140753663295664) (lf 140753663295664)) (lf 8043708236831480463376))) (node (node (node (lf 4764803079) (lf 9150422815860589019164) (lf 4764803079) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 141298251022372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465169) (lf 9002902898769591320590) (lf 5436465169) (lf 5436465169)) (lf 3350935)) (node (node (lf 112711552966797) (lf 8855247897879028072492) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 141303753949302) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711885013) (lf 738675008666370074) (lf 16711885013) (lf 16711885013)) (lf 3211569)) (node (node (lf 10256632915856673923078) (lf 8043708269816829296716) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16980091053) (lf 9076680864566774104072) (lf 16980091053) (lf 16980091053)) (node (lf 2105567) (lf 891802893421166628) (lf 2105567) (lf 2105567)) (lf 3277173)) (node (node (lf 17044242358287) (lf 891789700690919436) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646665) (lf 891789699415851020) (lf 1646665) (lf 1646665)) (node (lf 8523817079) (lf 108859839004722) (lf 8523817079) (lf 8523817079)) (lf 7527046284777389129752))) (node (node (node (lf 92918464454789) (lf 9372080982320913285148) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686285) (lf 141300398063666) (lf 11879686285) (lf 11879686285)) (node (lf 6107619413) (lf 693636810953408534) (lf 6107619413) (lf 6107619413)) (lf 3408145)) (node (node (lf 81605370651179753903570950) (lf 9298077843139431333934) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015642742935) (lf 7305550239107557474312) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060556427418) (lf 84669777723418) (lf 122060556427418) (lf 122060556427418)) (lf 3440961)) (node (node (lf 963870386017198226) (lf 9371909873022863589454) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325175) (lf 74774978871304) (lf 17114325175) (lf 17114325175)) (node (lf 974887) (lf 1098968477220110372) (lf 974887) (lf 974887)) (lf 3416479)) (node (node (lf 270367) (lf 891790800202547214) (lf 270367) (lf 270367)) (node (lf 50033081294923) (lf 675618016813301774) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130745) (lf 891820485741428804) (lf 16712130745) (lf 16712130745)) (lf 8043681219631762702360))) (node (node (node (lf 1812045835) (lf 7527109338470707314718) (lf 1812045835) (lf 1812045835)) (node (lf 855780697969049742) (lf 107762944950340) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134154915848388) (lf 747680008897871894) (lf 134154915848388) (lf 134154915848388)) (lf 3522841)) (node (node (lf 82208726765350394861289480) (lf 8043744285419708792884) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639529) (lf 7305604282303086018568) (lf 8120639529) (lf 8120639529)) (node (lf 16980353237) (lf 84669777920026) (lf 16980353237) (lf 16980353237)) (lf 3260747)) (node (node (lf 50029859676187) (lf 9372081028500401651824) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 6125057699778824273932) (lf 1515697) (lf 1515697)) (node (lf 1639378441600868396) (lf 882796794617561126) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 7822122127965194256400)) (node (node (lf 99517413499013) (lf 891801246972297238) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162629) (lf 738668409180684302) (lf 59928820162629) (lf 59928820162629)) (node (lf 114852675792886373586534460) (lf 108859034009670) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 6715326497336932417564)))) (node (node (node (node (lf 1204363) (lf 7379508363183486566428) (lf 1204363) (lf 1204363)) (node (lf 10920724719606218129416) (lf 88521021702170) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 61028197523471) (lf 1107963581577969678) (lf 61028197523471) (lf 61028197523471)) (node (lf 1056881) (lf 135248118464622) (lf 1056881) (lf 1056881))) (node (node (lf 95117487743115) (lf 9371927861033094037534) (lf 95117487743115) (lf 95117487743115)) (node (lf 1378133375436881971) (lf 17247977546) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8120901719) (lf 82470754664470) (lf 8120901719) (lf 8120901719)) (lf 3326245)) (node (node (lf 151738242007064) (lf 8043708259921224646714) (lf 151738242007064) (lf 151738242007064)) (node (lf 4094074909) (lf 747672313121783816) (lf 4094074909) (lf 4094074909)) (node (lf 14966972575) (lf 882795691481907236) (lf 14966972575) (lf 14966972575)) (lf 3514795)) (node (node (lf 8043618172539944263826) (lf 725157614727577612) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1630279) (lf 76973062111244) (lf 1630279) (lf 1630279)) (node (lf 66528305913909) (lf 1107976775986495526) (lf 66528305913909) (lf 66528305913909)) (lf 9372080975723843518480))) (node (node (node (lf 2617434119) (lf 8043681221830785957916) (lf 2617434119) (lf 2617434119)) (node (lf 12550774923) (lf 891803994342080550) (lf 12550774923) (lf 12550774923)) (node (lf 7583965257) (lf 1107963581578166286) (lf 7583965257) (lf 7583965257)) (lf 3514795)) (node (node (lf 7527046286980976582794) (lf 7896125292435443646508) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1098981675520925860) (lf 630578717978099720) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711884953) (lf 7231871359099246788634) (lf 16711884953) (lf 16711884953)) (lf 3309875)) (node (node (lf 87421443301523) (lf 9298122895628379537484) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341883) (lf 891787500392595464) (lf 8523341883) (lf 8523341883)) (node (lf 2105565) (lf 891802894360690724) (lf 2105565) (lf 2105565)) (lf 3408249)) (node (node (lf 52228882882575) (lf 88520082178060) (lf 52228882882575) (lf 52228882882575)) (node (lf 12101460473106039078920) (lf 1107962482066538508) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140204444672215) (lf 8187887666) (lf 140204444672215) (lf 140204444672215)) (lf 7527082313574408159256))) (node (node (node (lf 110512261111941) (lf 6862963501421172195358) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318390243469) (lf 10805411890) (lf 97318390243469) (lf 97318390243469)) (node (lf 22683533398) (lf 6125057705276382412822) (lf 22683533398) (lf 22683533398)) (lf 3522833)) (node (node (lf 96217938911371) (lf 9372026949020989390894) (lf 96217938911371) (lf 96217938911371)) (node (lf 855785096552431766) (lf 9076437670186895654920) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14899962010) (lf 882790194326568986) (lf 14899962010) (lf 14899962010)) (lf 3178821)) (node (node (lf 1677910025) (lf 9372026966613175435342) (lf 1677910025) (lf 1677910025)) (node (lf 516145) (lf 6051171644292049518604) (lf 516145) (lf 516145)) (node (lf 16174882985) (lf 91264431570982) (lf 16174882985) (lf 16174882985)) (lf 3359103)) (node (node (lf 1319071) (lf 141296774512654) (lf 1319071) (lf 1319071)) (node (lf 1486230763086635018) (lf 693632411296284686) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68727731871803) (lf 1107993268392116292) (lf 68727731871803) (lf 68727731871803)) (lf 9298077831044803428376))) (node (node (node (lf 5033385995) (lf 8043618172535514284062) (lf 5033385995) (lf 5033385995)) (node (lf 3288702993) (lf 107762945048644) (lf 3288702993) (lf 3288702993)) (node (lf 5973401671) (lf 882787994900512790) (lf 5973401671) (lf 5973401671)) (lf 3326235)) (node (node (lf 82209907429036952849055752) (lf 9372026952319524274228) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 6125057697579801018376) (lf 12416639129) (lf 12416639129)) (node (lf 9298154428528259072156) (lf 1107970178648211482) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3457357)) (node (node (lf 50031738740763) (lf 725156514947497992) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 738667309669056524) (lf 2105521) (lf 2105521)) (node (lf 8523751535) (lf 9002902911963730853926) (lf 8523751535) (lf 8523751535)) (lf 7379409277394614468624)) (node (node (lf 98967590576260) (lf 88520753250326) (lf 98967590576260) (lf 98967590576260)) (node (lf 100344827939109294114897932) (lf 738668412401909774) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2089087) (lf 1098987168515080262) (lf 2089087) (lf 2089087)) (lf 7822131141761518780444)))) (node (node (node (node (lf 13221568645) (lf 9371756723147742019612) (lf 13221568645) (lf 13221568645)) (node (lf 11342766245) (lf 747687708901818404) (lf 11342766245) (lf 11342766245)) (node (lf 122609439662223) (lf 882783599538503694) (lf 122609439662223) (lf 122609439662223)) (lf 2105585)) (node (node (lf 86321394720901) (lf 9371765736944066543656) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 141303753916524) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 1107967979624955926) (lf 8120901705) (lf 8120901705)) (lf 3424553)) (node (node (lf 17044108140551) (lf 8855419042361449857082) (lf 17044108140551) (lf 17044108140551)) (node (lf 8389107741) (lf 74774038855688) (lf 8389107741) (lf 8389107741)) (node (lf 761945) (lf 90167335862308) (lf 761945) (lf 761945)) (lf 3285391)) (node (node (lf 1286173) (lf 1157509776025010188) (lf 1286173) (lf 1286173)) (node (lf 5839118407) (lf 76974001635340) (lf 5839118407) (lf 5839118407)) (node (lf 139104933028021) (lf 107759522054194) (lf 139104933028021) (lf 139104933028021)) (lf 7895909108658213191704))) (node (node (node (lf 13745036271623) (lf 9371864809538799108124) (lf 13745036271623) (lf 13745036271623)) (node (lf 1532043) (lf 141298385125414) (lf 1532043) (lf 1532043)) (node (lf 14027448521) (lf 78073513738254) (lf 14027448521) (lf 14027448521)) (lf 3211529)) (node (node (lf 17043571204107) (lf 9371900847131911159852) (lf 17043571204107) (lf 17043571204107)) (node (lf 1098981675520925860) (lf 630578722004631560) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6376087627) (lf 747682207921127450) (lf 6376087627) (lf 6376087627)) (lf 3424567)) (node (node (lf 118208171548823) (lf 9150666036628746534988) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243487) (lf 74774039052296) (lf 4228243487) (lf 4228243487)) (node (lf 1777825) (lf 90168141365284) (lf 1777825) (lf 1777825)) (lf 3506553)) (node (node (lf 86441664369572614550765582) (lf 725162012908371982) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027399367) (lf 1107962482066833420) (lf 14027399367) (lf 14027399367)) (node (lf 139654621749430) (lf 8188166194) (lf 139654621749430) (lf 139654621749430)) (lf 7822239225953552613400))) (node (node (node (lf 110512261243017) (lf 6862999530218191224862) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567594819598) (lf 141303619682354) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 958549) (lf 738672807227195414) (lf 958549) (lf 958549)) (lf 3326229)) (node (node (lf 927828394321764490) (lf 7822320306140008218676) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9076653869361651826838) (lf 675614714251886600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 882790197547794458) (lf 8389369933) (lf 8389369933)) (lf 3293509)) (node (node (lf 119307280507017) (lf 9372026969911710318676) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564857) (lf 9002650696090946486284) (lf 1564857) (lf 1564857)) (node (lf 16107765928) (lf 1107976775717503014) (lf 16107765928) (lf 16107765928)) (lf 3539327)) (node (node (lf 1351717) (lf 725164212468531222) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 693632415322816526) (lf 44535388921925) (lf 44535388921925)) (node (lf 1702428837122097210) (lf 1098986069003452484) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 8043744270026546003992))) (node (node (node (lf 10403045515) (lf 9371783745845017919518) (lf 10403045515) (lf 10403045515)) (node (lf 7583703057) (lf 108862456561734) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215052822) (lf 82470754467862) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3490077)) (node (node (lf 6493974569610265067656) (lf 9371873831031705026614) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416524441) (lf 738665110645800968) (lf 12416524441) (lf 12416524441)) (node (lf 8523604055) (lf 84670583521306) (lf 8523604055) (lf 8523604055)) (lf 3162451)) (node (node (lf 87421711769747) (lf 738678858701897736) (lf 87421711769747) (lf 87421711769747)) (node (lf 1459212463857270853) (lf 747674507313201164) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 69826572574767) (lf 91266847686694) (lf 69826572574767) (lf 69826572574767)) (lf 7379508356586416799760)) (node (node (lf 3691307015) (lf 1157559254720086038) (lf 3691307015) (lf 3691307015)) (node (lf 990906280989720716) (lf 747675608435441678) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826975227999) (lf 1107994368172539974) (lf 69826975227999) (lf 69826975227999)) (lf 9150296715071022415900)))) (node (node (node (node (lf 882795696314450053) (lf 7379535384781250838556) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879653541) (lf 141298250907684) (lf 11879653541) (lf 11879653541)) (node (lf 122059751022734) (lf 882783600478027790) (lf 122059751022734) (lf 122059751022734)) (lf 3260675)) (node (node (lf 112710479126669) (lf 9372026945722454507560) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 141303753916526) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384969) (lf 7231862351899992031258) (lf 14564384969) (lf 14564384969)) (lf 3391789)) (node (node (lf 47832447000599) (lf 9372026955618059157562) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 7305793433487435923464) (lf 12685058221) (lf 12685058221)) (node (lf 106390194915959185433296928) (lf 882795694300626980) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3482023)) (node (node (lf 990895282853224602) (lf 88520081686540) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 117661570236615) (lf 9076680866765797359628) (lf 117661570236615) (lf 117661570236615)) (node (lf 138555110105268) (lf 108858899480626) (lf 138555110105268) (lf 138555110105268)) (lf 7379409281792660979736))) (node (node (node (lf 9740061028098951421958) (lf 9150566931048665137180) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 59927477723173) (lf 1157560355305472038) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432081) (lf 9076897040647423164430) (lf 14027432081) (lf 14027432081)) (lf 3244301)) (node (node (lf 43433863553039) (lf 9372080991117006307372) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258007) (lf 6051171642093026263048) (lf 65424633258007) (lf 65424633258007)) (node (lf 6107521051) (lf 882790193923768346) (lf 6107521051) (lf 6107521051)) (lf 3506491)) (node (node (lf 118209782145171) (lf 9372062994310682837068) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325087) (lf 74774173548552) (lf 12819325087) (lf 12819325087)) (node (lf 974959) (lf 90168141643812) (lf 974959) (lf 974959)) (lf 3244411)) (node (node (lf 8191210140627843104918) (lf 882794047180668942) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027399365) (lf 675618012786769934) (lf 14027399365) (lf 14027399365)) (node (lf 13872528070710259286072) (lf 1108019656671526962) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 9371765728147973521432))) (node (node (node (lf 900812294652502148) (lf 8043600158137004769310) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819226791) (lf 891820489163980868) (lf 12819226791) (lf 12819226791)) (node (lf 134705007206597) (lf 7231871356900223533078) (lf 134705007206597) (lf 134705007206597)) (lf 3375385)) (node (node (lf 1187857) (lf 7822347327737772490804) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 6051225685288554807304) (lf 8120639543) (lf 8120639543)) (node (lf 14832853197) (lf 9002902905366661087258) (lf 14832853197) (lf 14832853197)) (lf 3457353)) (node (node (lf 7969822190145161576584) (lf 9298239996915272777818) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548473) (lf 675616917301673996) (lf 1548473) (lf 1548473)) (node (lf 68727060930605) (lf 882796793678037030) (lf 68727060930605) (lf 68727060930605)) (lf 9371630615761105649680)) (node (node (lf 160532187643941) (lf 1157516373765963798) (lf 160532187643941) (lf 160532187643941)) (node (lf 42336231399437) (lf 6125057700878335901710) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727329366109) (lf 108859033731142) (lf 68727329366109) (lf 68727329366109)) (lf 9298275989428408090648))) (node (node (node (lf 15944059559947) (lf 9298077834343338311710) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174686383) (lf 1157560357452955718) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 882787997719232534) (lf 135804116066455) (lf 135804116066455)) (lf 3473695)) (node (node (lf 7674638256168252833928) (lf 9298122883533751631926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624193450035) (lf 738665113867026440) (lf 67624193450035) (lf 67624193450035)) (node (lf 8523603999) (lf 7231871364596804927524) (lf 8523603999) (lf 8523603999)) (lf 3293523)) (node (node (lf 120407060603027) (lf 882794046778015752) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747322053) (lf 747674511205515276) (lf 117111747322053) (lf 117111747322053)) (node (lf 1974385) (lf 91266847965222) (lf 1974385) (lf 1974385)) (lf 7822320286348798918672)) (node (node (lf 11678318759) (lf 141297311498262) (lf 11678318759) (lf 11678318759)) (node (lf 990906280989720716) (lf 9076545759876487626766) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140204310257855) (lf 134148204118090) (lf 140204310257855) (lf 140204310257855)) (lf 7379454319987958022172))))) (node (node (node (node (node (lf 17314168838) (lf 8855211860285916020764) (lf 17314168838) (lf 17314168838)) (node (lf 26940786647049) (lf 141297579540506) (lf 26940786647049) (lf 26940786647049)) (node (lf 43435743043599) (lf 78072573739022) (lf 43435743043599) (lf 43435743043599)) (node (lf 1056895) (lf 135247849963628) (lf 1056895) (lf 1056895))) (node (node (lf 42334217805837) (lf 8855419026968287068190) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 17247879242) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061472918) (lf 891795196973989910) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227941)) (node (node (lf 5704687641) (lf 8043699252721969889338) (lf 5704687641) (lf 5704687641)) (node (lf 104466222637210) (lf 747672312182259720) (lf 104466222637210) (lf 104466222637210)) (node (lf 17114587351) (lf 9002758795676143108132) (lf 17114587351) (lf 17114587351)) (lf 3408225)) (node (node (lf 120409073901723) (lf 1107974028146950152) (lf 120409073901723) (lf 120409073901723)) (node (lf 112163609419908) (lf 882782497342373900) (lf 112163609419908) (lf 112163609419908)) (node (lf 2007157) (lf 1107976775717994534) (lf 2007157) (lf 2007157)) (lf 8043735258429244735504))) (node (node (node (lf 1543626759) (lf 9297996768450533867548) (lf 1543626759) (lf 1543626759)) (node (lf 12550791341) (lf 91270270042150) (lf 12550791341) (lf 12550791341)) (node (lf 5436448841) (lf 9076689875064563744782) (lf 5436448841) (lf 5436448841)) (lf 3416479)) (node (node (lf 6346382602072256233604) (lf 7896026213243641315372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702591025317) (lf 5534653800828964536328) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368537) (lf 9002749782979330211866) (lf 14564368537) (lf 14564368537)) (lf 3162419)) (node (node (lf 10256777031044749778950) (lf 9298086866831360507980) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4228341815) (lf 882780301943144456) (lf 4228341815) (lf 4228341815)) (node (lf 1826977) (lf 891802893555384356) (lf 1826977) (lf 1826977)) (lf 3309941)) (node (node (lf 34636696870927) (lf 88520081883148) (lf 34636696870927) (lf 34636696870927)) (node (lf 44535120453701) (lf 9002902897670079692812) (lf 44535120453701) (lf 44535120453701)) (node (lf 69827109511223) (lf 7382581298) (lf 69827109511223) (lf 69827109511223)) (lf 8043555118842196099096))) (node (node (node (lf 110510650499205) (lf 6862945487022662680606) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992677) (lf 108862456250418) (lf 12684992677) (lf 12684992677)) (node (lf 185823505596500) (lf 693636813369327638) (lf 185823505596500) (lf 185823505596500)) (lf 3440913)) (node (node (lf 96216999387275) (lf 9371864819434403758126) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802505322663) (lf 639585918843469832) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060556427418) (lf 1107970178647736346) (lf 122060556427418) (lf 122060556427418)) (lf 3506497)) (node (node (lf 963870386419859607) (lf 8855419053356566134862) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226783) (lf 1098953084057321480) (lf 12819226783) (lf 12819226783)) (node (lf 581671) (lf 1107975676474867748) (lf 581671) (lf 581671)) (lf 3473789)) (node (node (lf 270365) (lf 1157533965415399438) (lf 270365) (lf 270365)) (node (lf 43435877294091) (lf 9002686725987477143566) (lf 43435877294091) (lf 43435877294091)) (node (lf 9445854497302812229816) (lf 891820486546735172) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7822338305145354944536))) (node (node (node (lf 5033271307) (lf 7600896314765679738910) (lf 5033271307) (lf 5033271307)) (node (lf 3288719377) (lf 141300398407748) (lf 3288719377) (lf 3288719377)) (node (lf 134155184283844) (lf 9002758787979561713686) (lf 134155184283844) (lf 134155184283844)) (lf 3244315)) (node (node (lf 82209907356971112272592904) (lf 9150566944242804670516) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639513) (lf 693629114372014088) (lf 8120639513) (lf 8120639513)) (node (lf 14832803997) (lf 1098962979258974234) (lf 14832803997) (lf 14832803997)) (lf 3293515)) (node (node (lf 50031738724379) (lf 9372081032898448162936) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 738667308058443788) (lf 1515681) (lf 1515681)) (node (lf 1639371844329504812) (lf 891803990651093030) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 8043483056850111528976)) (node (node (lf 98967590600869) (lf 1157533965952270358) (lf 98967590600869) (lf 98967590600869)) (node (lf 59928551661581) (lf 738668411462385678) (lf 59928551661581) (lf 59928551661581)) (node (lf 140754468896956) (lf 1098987168515063878) (lf 140754468896956) (lf 140754468896956)) (lf 6862900449926877265948)))) (node (node (node (node (lf 9799024772) (lf 7527082315773431414812) (lf 9799024772) (lf 9799024772)) (node (lf 97318121824421) (lf 1157560354500165658) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644900102929465358) (lf 78073513263118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105599)) (node (node (lf 112709673787531) (lf 9372026940224896368670) (lf 112709673787531) (lf 112709673787531)) (node (lf 168228903354419) (lf 17247879276) (lf 168228903354419) (lf 168228903354419)) (node (lf 5973401625) (lf 1098960780235718678) (lf 5973401625) (lf 5973401625)) (lf 3162407)) (node (node (lf 151738242203672) (lf 9298086856935755857978) (lf 151738242203672) (lf 151738242203672)) (node (lf 8389107765) (lf 882780298319118344) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 891802890870865956) (lf 778333) (lf 778333)) (lf 3539297)) (node (node (lf 8043618172539944263818) (lf 725162012774154252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5302198343) (lf 76973196328972) (lf 5302198343) (lf 5302198343)) (node (lf 1675405039931916340) (lf 891820483057057842) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 5829873772398985314328))) (node (node (node (lf 4764917767) (lf 7822338307344378200092) (lf 4764917767) (lf 4764917767)) (node (lf 1532077) (lf 1157533967026012198) (lf 1532077) (lf 1532077)) (node (lf 5436416017) (lf 78073513459726) (lf 5436416017) (lf 5436416017)) (lf 3547567)) (node (node (lf 7527046286980775231620) (lf 8043699245025388494892) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134153036562613) (lf 7305541231908302716936) (lf 134153036562613) (lf 134153036562613)) (node (lf 1794139) (lf 7305658335394219212826) (lf 1794139) (lf 1794139)) (lf 3326259)) (node (node (lf 100615582834835) (lf 8855419052257054507084) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309039) (lf 9002902895471056437256) (lf 4228309039) (lf 4228309039)) (node (lf 1810593) (lf 90167336058916) (lf 1810593) (lf 1810593)) (lf 3424633)) (node (node (lf 86440483642843358226989070) (lf 1107974028415385612) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 114912455614661) (lf 76973196804108) (lf 114912455614661) (lf 114912455614661)) (node (lf 140204444672183) (lf 7382859826) (lf 140204444672183) (lf 140204444672183)) (lf 7822230218754297856024))) (node (node (node (lf 92919001391241) (lf 7527046288075924013086) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460010125) (lf 17247862834) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 738672805616582678) (lf 1744981) (lf 1744981)) (lf 3178773)) (node (node (lf 113811198697611) (lf 9372080992216517935150) (lf 113811198697611) (lf 113811198697611)) (node (lf 1107989974287311014) (lf 5682272789415183171592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8389369947) (lf 882790196742488090) (lf 8389369947) (lf 8389369947)) (lf 3195205)) (node (node (lf 3825410071) (lf 9372081009808703979598) (lf 3825410071) (lf 3825410071)) (node (lf 499761) (lf 639588116256112652) (lf 499761) (lf 499761)) (node (lf 16711753897) (lf 91266713272358) (lf 16711753897) (lf 16711753897)) (lf 3383707)) (node (node (lf 1319069) (lf 141296774529038) (lf 1319069) (lf 1319069)) (node (lf 1486237360156401674) (lf 7231817309306648477710) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 69827243499579) (lf 107760327409732) (lf 69827243499579) (lf 69827243499579)) (lf 9371864807339775852568))) (node (node (node (lf 9597722763) (lf 8855274911780210950174) (lf 9597722763) (lf 9597722763)) (node (lf 7583703085) (lf 141300398506052) (lf 7583703085) (lf 7583703085)) (node (lf 7986667591) (lf 891795194289471510) (lf 7986667591) (lf 7986667591)) (lf 3375389)) (node (node (lf 79724190736521) (lf 9372080995515052818484) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 738665109035188232) (lf 16711622839) (lf 16711622839)) (node (lf 6376087639) (lf 84670583504922) (lf 6376087639) (lf 6376087639)) (lf 3490125)) (node (node (lf 50031738707979) (lf 1157502079175065608) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105505) (lf 738667312084975628) (lf 2105505) (lf 2105505)) (node (lf 7584211023) (lf 9076689888258703278118) (lf 7584211023) (lf 7584211023)) (lf 8043492064049366286352)) (node (node (lf 1368103) (lf 141297311383574) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 747675606824828942) (lf 114912724033677) (lf 114912724033677)) (node (lf 69827243729007) (lf 1107994367904038982) (lf 69827243729007) (lf 69827243729007)) (lf 7895918118056491204636)))) (node (node (node (node (lf 11074117765) (lf 7379517370382741323804) (lf 11074117765) (lf 11074117765)) (node (lf 11879653543) (lf 882795697723179044) (lf 11879653543) (lf 11879653543)) (node (lf 122059751022790) (lf 882783599672721422) (lf 122059751022790) (lf 122059751022790)) (lf 3162371)) (node (node (lf 95117487743109) (lf 8043618178033072422952) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825639475) (lf 10805526636) (lf 3825639475) (lf 3825639475)) (node (lf 5973286937) (lf 1098960780236013590) (lf 5973286937) (lf 5973286937)) (lf 3457321)) (node (node (lf 30238650343447) (lf 9150566947541339553850) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107381) (lf 74774173073416) (lf 12685107381) (lf 12685107381)) (node (lf 1056861) (lf 90168141168676) (lf 1056861) (lf 1056861)) (lf 3408241)) (node (node (lf 1946378253) (lf 738678858970333196) (lf 1946378253) (lf 1946378253)) (node (lf 5839052807) (lf 7305793435686459179020) (lf 5839052807) (lf 5839052807)) (node (lf 136905641074869) (lf 1107993268392067122) (lf 136905641074869) (lf 136905641074869)) (lf 8043483061248158040088))) (node (node (node (lf 22541666230281) (lf 9371900838335818137628) (lf 22541666230281) (lf 22541666230281)) (node (lf 102266259734666) (lf 91270270533670) (lf 102266259734666) (lf 102266259734666)) (node (lf 16174948559) (lf 1098956382189502478) (lf 16174948559) (lf 16174948559)) (lf 3293449)) (node (node (lf 17043571204103) (lf 8855419034664868462636) (lf 17043571204103) (lf 17043571204103)) (node (lf 1499191) (lf 9076428662987640897544) (lf 1499191) (lf 1499191)) (node (lf 8255168603) (lf 9002758790178584969242) (lf 8255168603) (lf 8255168603)) (lf 3473719)) (node (node (lf 118209782161559) (lf 9298239989218691383372) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341855) (lf 74774173270024) (lf 8523341855) (lf 8523341855)) (node (lf 2105553) (lf 90167336337444) (lf 2105553) (lf 2105553)) (lf 3539321)) (node (node (lf 87421577519247) (lf 738678859104550926) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564270279) (lf 76974002126860) (lf 14564270279) (lf 14564270279)) (node (lf 136356019486902) (lf 134148204118066) (lf 136356019486902) (lf 136356019486902)) (lf 7896026202248525037592))) (node (node (node (lf 756688309946753156) (lf 7379508364282998194206) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702695) (lf 141303753916466) (lf 11879702695) (lf 11879702695)) (node (lf 7852499029) (lf 738672809508896790) (lf 7852499029) (lf 7852499029)) (lf 3162391)) (node (node (lf 927837190414786698) (lf 7822338320538517733428) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1107989974220062870) (lf 7231799291609604079624) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241755165) (lf 891797393581326362) (lf 6241755165) (lf 6241755165)) (lf 3342661)) (node (node (lf 828750302635278472) (lf 9372081013107238862932) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564849) (lf 9076437672385918910476) (lf 1564849) (lf 1564849)) (node (lf 16644636840) (lf 91267652796454) (lf 16644636840) (lf 16644636840)) (lf 7379382255796850196496)) (node (node (lf 29140078370853) (lf 738678859641421846) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928820162635) (lf 9002704740385986658318) (lf 59928820162635) (lf 59928820162635)) (node (lf 1702429936633724986) (lf 1107993268392411204) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 9371927857734559154200))) (node (node (node (lf 1171595) (lf 8043681222930297585694) (lf 1171595) (lf 1171595)) (node (lf 91882494582086001678942224) (lf 141300532609094) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 82471559774230) (lf 135804250415303) (lf 135804250415303)) (lf 3359007)) (node (node (lf 7674566190327676371080) (lf 9371900852629469298742) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 738665112927502344) (lf 16711622809) (lf 16711622809)) (node (lf 6376054815) (lf 1098962979661971482) (lf 6376054815) (lf 6376054815)) (lf 3195219)) (node (node (lf 102815008792731) (lf 747686057956655112) (lf 102815008792731) (lf 102815008792731)) (node (lf 178125984563269) (lf 7231871351402665394188) (lf 178125984563269) (lf 178125984563269)) (node (lf 62129856700463) (lf 1098969576328740902) (lf 62129856700463) (lf 62129856700463)) (lf 7822230214356251344912)) (node (node (lf 10846928735012546469894) (lf 1107974029086474262) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114362968211596) (lf 747675610717143054) (lf 114362968211596) (lf 114362968211596)) (node (lf 115457138711704186634616894) (lf 7382859850) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9297870667660967264284)))) (node (node (node (node (lf 1006706695) (lf 7527109337371195686940) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 141298250924068) (lf 101716168319113) (lf 101716168319113)) (node (lf 999913480378695822) (lf 891790796511559694) (lf 999913480378695822) (lf 999913480378695822)) (lf 3293443)) (node (node (lf 112711552868493) (lf 9372080988917983051816) (lf 112711552868493) (lf 112711552868493)) (node (lf 7852171315) (lf 17247977582) (lf 7852171315) (lf 7852171315)) (node (lf 16711885015) (lf 7305649328194964455450) (lf 16711885015) (lf 16711885015)) (lf 3457325)) (node (node (lf 30238650327047) (lf 9372080998813587701818) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058205) (lf 882780298721918984) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 9076680879959936892964) (lf 1827037) (lf 1827037)) (lf 3506545)) (node (node (lf 8117414157133615939724) (lf 882794047046451212) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13826064583) (lf 882782500966400012) (lf 13826064583) (lf 13826064583)) (node (lf 136355885252788) (lf 108859033698354) (lf 136355885252788) (lf 136355885252788)) (lf 7822131139562495524888))) (node (node (node (lf 9740205143287027277830) (lf 9298140883638609985564) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926403915789) (lf 91270270631974) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 1107963581846962190) (lf 16174948553) (lf 16174948553)) (lf 3326221)) (node (node (lf 43432789794827) (lf 7379508373079091216430) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407757334) (lf 6124958618387998687240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8255135771) (lf 891797393312727066) (lf 8255135771) (lf 8255135771)) (lf 3350935)) (node (node (lf 118209782210711) (lf 9372081008709192351820) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 1107960283043561480) (lf 17114325179) (lf 17114325179)) (node (lf 909383) (lf 1098968476817408036) (lf 909383) (lf 909383)) (lf 3309947)) (node (node (lf 8191210140627843104910) (lf 1157532865903755278) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14564270277) (lf 7231799294908138962958) (lf 14564270277) (lf 14564270277)) (node (lf 13872528070710125068344) (lf 135248118464562) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 7822257240352062128152))) (node (node (node (lf 900812294652559497) (lf 8855256897381701435422) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11745419407) (lf 1157533969039278148) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269854716100) (lf 7305658333195195957270) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3408153)) (node (node (lf 9346855575561) (lf 8855392017465150701620) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 6125012661583527231496) (lf 3825639449) (lf 3825639449)) (node (lf 16980353243) (lf 9076689881661633511450) (lf 16980353243) (lf 16980353243)) (lf 3539273)) (node (node (lf 972878685320454280) (lf 9372026973210245202010) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548465) (lf 6125012663782550487052) (lf 1548465) (lf 1548465)) (node (lf 62129722466349) (lf 882796793812254758) (lf 62129722466349) (lf 62129722466349)) (lf 5829873768000938803216)) (node (node (lf 160532187676709) (lf 88520752775190) (lf 160532187676709) (lf 160532187676709)) (node (lf 59929625469003) (lf 738668407570071566) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727329366077) (lf 1098987168514785350) (lf 68727329366077) (lf 68727329366077)) (lf 9372080980121890029592))) (node (node (node (lf 42334217674763) (lf 9371864810638310735902) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879686313) (lf 108862456676422) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568621101254) (lf 9002893895968383074326) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3490079)) (node (node (lf 10403111059) (lf 9372026953419035902006) (lf 10403111059) (lf 10403111059)) (node (lf 67623924949019) (lf 747672308289945608) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967070935) (lf 7305658340891777351716) (lf 14967070935) (lf 14967070935)) (lf 3342675)) (node (node (lf 102814874558603) (lf 891801246032773128) (lf 102814874558603) (lf 102814874558603)) (node (lf 112713432342661) (lf 747674511339733004) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129856946257) (lf 1098969576329019430) (lf 62129856946257) (lf 62129856946257)) (lf 7896125277042280857616)) (node (node (lf 12215189671) (lf 738678859909857306) (lf 12215189671) (lf 12215189671)) (node (lf 1695823) (lf 747675611656667150) (lf 1695823) (lf 1695823)) (node (lf 140754603131102) (lf 135247849963594) (lf 140754603131102) (lf 140754603131102)) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 1138821) (lf 9371720694350722990108) (lf 1138821) (lf 1138821)) (node (lf 10920724715757726105608) (lf 88521021685786) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 61029271330891) (lf 78072707956750) (lf 61029271330891) (lf 61029271330891)) (node (lf 1056893) (lf 134148606820460) (lf 1056893) (lf 1056893))) (node (node (lf 9887797121270329483274) (lf 9150566932148176764958) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686353) (lf 141303753916490) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553853078) (lf 9002902903167637831702) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260709)) (node (node (lf 5704687645) (lf 9298077849736501100602) (lf 5704687645) (lf 5704687645)) (node (lf 4094124061) (lf 747672312316477448) (lf 4094124061) (lf 4094124061)) (node (lf 14967038111) (lf 9076545771971115532324) (lf 14967038111) (lf 14967038111)) (lf 3440993)) (node (node (lf 6862900449933387776138) (lf 88519813840904) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 116561655931012) (lf 891789696731332620) (lf 116561655931012) (lf 116561655931012)) (node (lf 68727597867093) (lf 91267653287974) (lf 68727597867093) (lf 68727597867093)) (lf 9371927853336512643088))) (node (node (node (lf 2617368583) (lf 9371783744745506291740) (lf 2617368583) (lf 2617368583)) (node (lf 11745468555) (lf 882796797234806822) (lf 11745468555) (lf 11745468555)) (node (lf 7583965261) (lf 891790799732785166) (lf 7583965261) (lf 7583965261)) (lf 3449251)) (node (node (lf 7526974222789667537028) (lf 9371765739143089799212) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702859460773) (lf 6051162634893771505672) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711885001) (lf 9076536759274302636058) (lf 16711885001) (lf 16711885001)) (lf 3195187)) (node (node (lf 10256777044238889312262) (lf 8043735291414593568844) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341807) (lf 891787497976676360) (lf 4228341807) (lf 4228341807)) (node (lf 1810649) (lf 9002902910864219226148) (lf 1810649) (lf 1810649)) (lf 3342709)) (node (node (lf 52228882915343) (lf 141296640016396) (lf 52228882915343) (lf 52228882915343)) (node (lf 40136939708425) (lf 891789700221157388) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528440148023) (lf 134148203823154) (lf 66528440148023) (lf 66528440148023)) (lf 8855211858086892765208))) (node (node (node (lf 92919001325701) (lf 7379454321087469649950) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611185293) (lf 10805133362) (lf 11611185293) (lf 11611185293)) (node (lf 22683500628) (lf 9002704744784033169430) (lf 22683500628) (lf 22683500628)) (lf 3457297)) (node (node (lf 113810124972175) (lf 8043708253324154880046) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322647) (lf 639585921259388936) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060556427418) (lf 84670583029786) (lf 122060556427418) (lf 122060556427418)) (lf 3522881)) (node (node (lf 963870386419851410) (lf 9298140911126400680014) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 1107960283312078856) (lf 17114325167) (lf 17114325167)) (node (lf 16712081609) (lf 882796790993535014) (lf 16712081609) (lf 16712081609)) (lf 3506557)) (node (node (lf 270361) (lf 88520216100878) (lf 270361) (lf 270361)) (node (lf 50032947060747) (lf 6051225688587089690638) (lf 50032947060747) (lf 50032947060747)) (node (lf 69827377979483) (lf 107759522103364) (lf 69827377979483) (lf 69827377979483)) (lf 8043699234030272217112))) (node (node (node (lf 1812062219) (lf 7822257243650597011486) (lf 1812062219) (lf 1812062219)) (node (lf 7583703087) (lf 1157559257807093828) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269854716100) (lf 9076545764274534137878) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3277083)) (node (node (lf 82209907429036952849072140) (lf 9298140896832749518900) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 693629116787933192) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 1107970178647932954) (lf 16980353229) (lf 16980353229)) (lf 3342667)) (node (node (lf 32437673615371) (lf 17247862817) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105529) (lf 7231862344203410636812) (lf 2105529) (lf 2105529)) (node (lf 13429788193594314162220) (lf 891803992932794406) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 9371648630159615164432)) (node (node (lf 94569275629700) (lf 88520752971798) (lf 94569275629700) (lf 94569275629700)) (node (lf 100344237589254090412032012) (lf 738668411596603406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1153060609204125884) (lf 1107994367904022598) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 7379409283991684235292)))) (node (node (node (node (lf 9463472261) (lf 7822230220953321111580) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 88521021800474) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929432590) (lf 7305793436785970806798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105597)) (node (node (lf 95118293049483) (lf 9372080983420424912926) (lf 95118293049483) (lf 95118293049483)) (node (lf 168229171789875) (lf 141303619682412) (lf 168229171789875) (lf 168229171789875)) (node (lf 8120901717) (lf 82471559970838) (lf 8120901717) (lf 8120901717)) (lf 3211559)) (node (node (lf 151738242203676) (lf 9371873833230728282170) (lf 151738242203676) (lf 151738242203676)) (node (lf 4094009373) (lf 891787497708077064) (lf 4094009373) (lf 4094009373)) (node (lf 778329) (lf 90164919943204) (lf 778329) (lf 778329)) (lf 3244397)) (node (node (lf 8043618171440365453450) (lf 1157507577001721868) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5839069255) (lf 1098955282677383180) (lf 5839069255) (lf 5839069255)) (node (lf 1675407238955171892) (lf 107757106135090) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 6862891440528599253016))) (node (node (node (lf 4765048839) (lf 8043699236229295472668) (lf 4765048839) (lf 4765048839)) (node (lf 1532079) (lf 91270270238758) (lf 1532079) (lf 1532079)) (node (lf 7583965201) (lf 78072708431886) (lf 7583965201) (lf 7583965201)) (lf 3383707)) (node (node (lf 7527046286980976582788) (lf 9371864818334892130348) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134152768102564) (lf 630578719588712456) (lf 134152768102564) (lf 134152768102564)) (node (lf 6241869899) (lf 747682205505208346) (lf 6241869899) (lf 6241869899)) (lf 3391797)) (node (node (lf 118207768879251) (lf 9298140910026889052236) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309023) (lf 9076689871766028861448) (lf 4228309023) (lf 4228309023)) (node (lf 1777873) (lf 1098968476817113124) (lf 1777873) (lf 1777873)) (lf 3449251)) (node (node (lf 86441664234464075638292494) (lf 88520082276364) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 13490512069) (lf 1107962482066817036) (lf 13490512069) (lf 13490512069)) (node (lf 136905775308983) (lf 134148204101682) (lf 136905775308983) (lf 136905775308983)) (lf 8043591147639215128600))) (node (node (node (lf 110511187435657) (lf 8043555122140730982430) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 10805428274) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7852433477) (lf 7231862349700968775702) (lf 7852433477) (lf 7852433477)) (lf 3277077)) (node (node (lf 113811198828687) (lf 9371765743541136310324) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287310998) (lf 6051207670890045292552) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6241869853) (lf 9002893898167406329882) (lf 6241869853) (lf 6241869853)) (lf 3227973)) (node (node (lf 5972893719) (lf 8855419056655101018196) (lf 5972893719) (lf 5972893719)) (node (lf 96718788214909369626001440) (lf 7305550241306580729868) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16644964552) (lf 91266847490086) (lf 16644964552) (lf 16644964552)) (lf 3441023)) (node (node (lf 1319065) (lf 88520216494094) (lf 1319065) (lf 1319065)) (node (lf 1486237360290619402) (lf 7305604285601620901902) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1702429936701104218) (lf 107759522381892) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 8043708241229526974488))) (node (node (node (lf 10403029131) (lf 9150422816960100646942) (lf 10403029131) (lf 10403029131)) (node (lf 3288670225) (lf 108862456283206) (lf 3288670225) (lf 3288670225)) (node (lf 5839052823) (lf 82468338548758) (lf 5839052823) (lf 5839052823)) (lf 3391773)) (node (node (lf 97316511015053) (lf 8043618185729653817398) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622761) (lf 7231862342004387381256) (lf 12416622761) (lf 12416622761)) (node (lf 8523604059) (lf 1098962979259269146) (lf 8523604059) (lf 8523604059)) (lf 3359055)) (node (node (lf 10404369013426366930954) (lf 725157614459142152) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9445588753034933305504) (lf 9002749775282748817420) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 7584210991) (lf 891803993872318502) (lf 7584210991) (lf 7584210991)) (lf 9371720687753653223440)) (node (node (lf 3691323431) (lf 88520753266710) (lf 3691323431) (lf 3691323431)) (node (lf 121509793800333) (lf 7231871352502177021966) (lf 121509793800333) (lf 121509793800333)) (node (lf 69827243663455) (lf 108859839332422) (lf 69827243663455) (lf 69827243663455)) (lf 8043492070646436053020)))) (node (node (node (node (lf 13221601413) (lf 7896026204447548293148) (lf 13221601413) (lf 13221601413)) (node (lf 12416524455) (lf 1157532867380150308) (lf 12416524455) (lf 12416524455)) (node (lf 999913480378695822) (lf 9002893891570336563214) (lf 999913480378695822) (lf 999913480378695822)) (lf 3195139)) (node (node (lf 112709673787525) (lf 7822320299542938452008) (lf 112709673787525) (lf 112709673787525)) (node (lf 4094074931) (lf 17247977580) (lf 4094074931) (lf 4094074931)) (node (lf 8120901657) (lf 82471560265750) (lf 8120901657) (lf 8120901657)) (lf 3506473)) (node (node (lf 47830836387863) (lf 9298140900131284402234) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 1107960283043086344) (lf 12685107357) (lf 12685107357)) (node (lf 1056857) (lf 7305793448880598712356) (lf 1056857) (lf 1056857)) (lf 3441009)) (node (node (lf 85837127663781805736280076) (lf 1157515273583230988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027664488512367419398) (lf 882782500026875916) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139104664330421) (lf 107760327360562) (lf 139104664330421) (lf 139104664330421)) (lf 6641539518842936737816))) (node (node (node (lf 40133852274697) (lf 8043744272225569259548) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 141298385141798) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 1107963581578461198) (lf 14027448465) (lf 14027448465)) (lf 3326217)) (node (node (lf 25840603766799) (lf 9298140892434703007788) (lf 25840603766799) (lf 25840603766799)) (node (lf 30239992635415) (lf 5534662808028219293704) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087579) (lf 9076545766473557393434) (lf 6376087579) (lf 6376087579)) (lf 3506487)) (node (node (lf 100615985488019) (lf 9372026965513663807564) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325111) (lf 1098953083654324232) (lf 12819325111) (lf 12819325111)) (node (lf 1712289) (lf 1098968476817391652) (lf 1712289) (lf 1712289)) (lf 3187075)) (node (node (lf 122606218076311) (lf 1157515273717448718) (lf 122606218076311) (lf 122606218076311)) (node (lf 119310502125705) (lf 6051207674188580175886) (lf 119310502125705) (lf 119310502125705)) (node (lf 1144050661371592886) (lf 135247849963570) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 8043600154838469885976))) (node (node (node (lf 900803498022609028) (lf 7822230222052832739358) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702671) (lf 10805526578) (lf 11879702671) (lf 11879702671)) (node (lf 7852433477) (lf 738672809643114518) (lf 7852433477) (lf 7852433477)) (lf 3211543)) (node (node (lf 927837191354318991) (lf 8855355988668131672116) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655861) (lf 7305586267904576503816) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 891797395863027738) (lf 8389369885) (lf 8389369885)) (lf 3211591)) (node (node (lf 972865490711134344) (lf 9372026971011221946454) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564833) (lf 6051207673089068548108) (lf 1564833) (lf 1564833)) (node (lf 136355549610152) (lf 7305793449980110340134) (lf 136355549610152) (lf 136355549610152)) (lf 7822104113566684741648)) (node (node (lf 1315079681447624741) (lf 1157515274254319638) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 44535388921869) (lf 9076491716680959082510) (lf 44535388921869) (lf 44535388921869)) (node (lf 2072701) (lf 107760327704644) (lf 2072701) (lf 2072701)) (lf 9150666008041444212760))) (node (node (node (lf 1269899) (lf 8043699237328807100446) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 141300532625478) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068487) (lf 7305793441184017317910) (lf 135804653068487) (lf 135804653068487)) (lf 3408159)) (node (node (lf 7674638256168252850316) (lf 8043744286519220420662) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 738665113061720072) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 1107970178916728858) (lf 8523604047) (lf 8523604047)) (lf 3227987)) (node (node (lf 120407194837147) (lf 747672313591545864) (lf 120407194837147) (lf 120407194837147)) (node (lf 178126521434181) (lf 7305658327697637818380) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523735119) (lf 1107976775717699622) (lf 8523735119) (lf 8523735119)) (lf 9371765723749927010320)) (node (node (lf 100617059377319) (lf 1157560354231730198) (lf 100617059377319) (lf 100617059377319)) (node (lf 120960239378572) (lf 747675610851360782) (lf 120960239378572) (lf 120960239378572)) (node (lf 115457138711704186097745982) (lf 134148204101706) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 9371657643955939688476)))) (node (node (node (node (lf 1543577607) (lf 8043618171436002656284) (lf 1543577607) (lf 1543577607)) (node (lf 12416524453) (lf 1157559255659610148) (lf 12416524453) (lf 12416524453)) (node (lf 122059683840142) (lf 891790798793261070) (lf 122059683840142) (lf 122059683840142)) (lf 3318163)) (node (node (lf 95118293049477) (lf 7527082324569524437036) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074917) (lf 141303619731572) (lf 4094074917) (lf 4094074917)) (node (lf 14564384921) (lf 738675006250450970) (lf 14564384921) (lf 14564384921)) (lf 3506477)) (node (node (lf 47830836371463) (lf 9372026963314640552008) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980091061) (lf 882780301003620360) (lf 16980091061) (lf 16980091061)) (node (lf 1827033) (lf 882795695105933348) (lf 1827033) (lf 1827033)) (lf 3539313)) (node (node (lf 990895282853224588) (lf 1157532865769537548) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14362935495) (lf 891789696999931916) (lf 14362935495) (lf 14362935495)) (node (lf 1135043461982617780) (lf 1098987168514752562) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 8043492068447412797464))) (node (node (node (lf 9740205152083120300038) (lf 9371927859933582409756) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90673421238059478307602444) (lf 141298385240102) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399313) (lf 693636809342795798) (lf 14027399313) (lf 14027399313)) (lf 3211535)) (node (node (lf 43432789794823) (lf 9371783754641110941742) (lf 43432789794823) (lf 43432789794823)) (node (lf 101717107859607) (lf 639585917232857096) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072629275) (lf 84667361804314) (lf 67626072629275) (lf 67626072629275)) (lf 3375425)) (node (node (lf 819742003801809042) (lf 8043744299713359953998) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819292335) (lf 74774978854920) (lf 12819292335) (lf 12819292335)) (node (lf 909351) (lf 1107975676206366756) (lf 909351) (lf 909351)) (lf 3342715)) (node (node (lf 8191210140627843072142) (lf 891790796242821134) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490495625) (lf 675618014397382670) (lf 13490495625) (lf 13490495625)) (node (lf 16712130805) (lf 891820483325509700) (lf 16712130805) (lf 16712130805)) (lf 8043618169236979400728))) (node (node (node (lf 1138699) (lf 9371765731446508404766) (lf 1138699) (lf 1138699)) (node (lf 12819226767) (lf 107762944655428) (lf 12819226767) (lf 12819226767)) (node (lf 120960776315076) (lf 747680006481952790) (lf 120960776315076) (lf 120960776315076)) (lf 3424537)) (node (node (lf 26939175854093) (lf 9150539922645040398388) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639541) (lf 693629112761401352) (lf 8120639541) (lf 8120639541)) (node (lf 14832853149) (lf 891797396802551834) (lf 14832853149) (lf 14832853149)) (lf 3162443)) (node (node (lf 1269787) (lf 9372081016405773746266) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 693631311784656908) (lf 1548449) (lf 1548449)) (node (lf 68726792233005) (lf 9002893904764476096550) (lf 68726792233005) (lf 68726792233005)) (lf 6862891436130552741904)) (node (node (lf 99517413531813) (lf 882794047717539862) (lf 99517413531813) (lf 99517413531813)) (node (lf 51132458688525) (lf 7231862345302922264590) (lf 51132458688525) (lf 51132458688525)) (node (lf 114852675792889672658288700) (lf 1107994367903744070) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 6346391615862070296604))) (node (node (node (lf 24740957921293) (lf 8043708244528061857822) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 108860309192774) (lf 11879686289) (lf 11879686289)) (node (lf 999917878962077846) (lf 882787998524538902) (lf 999917878962077846) (lf 999917878962077846)) (lf 3522847)) (node (node (lf 10335994003) (lf 9372062982216054931510) (lf 10335994003) (lf 10335994003)) (node (lf 11585104751533025091610) (lf 7231871349203642138632) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967070927) (lf 747687703063347236) (lf 14967070927) (lf 14967070927)) (lf 3359063)) (node (node (lf 102815008776339) (lf 141296371859464) (lf 102815008776339) (lf 102815008776339)) (node (lf 117111478853765) (lf 9002758782482003574796) (lf 117111478853765) (lf 117111478853765)) (node (lf 13577380161132323012656) (lf 1107976775717978150) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 8043699229632225706000)) (node (node (lf 12215238823) (lf 88521021210650) (lf 12215238823) (lf 12215238823)) (node (lf 44535523139655) (lf 882783596854001678) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153061708849987774) (lf 8188182602) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 1204357) (lf 7379481341585722294300) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 141297579819034) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 61028197556239) (lf 1098956382189010958) (lf 61028197556239) (lf 61028197556239)) (node (lf 1056889) (lf 134148606820462) (lf 1056889) (lf 1056889))) (node (node (lf 9887797121271134789642) (lf 9298140884738121613342) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 32439284441139) (lf 10805526602) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401685) (lf 891795197779296278) (lf 5973401685) (lf 5973401685)) (lf 3309861)) (node (node (lf 151736094523416) (lf 9371864826031473524794) (lf 151736094523416) (lf 151736094523416)) (node (lf 8389107771) (lf 9002758780282980319240) (lf 8389107771) (lf 8389107771)) (node (lf 17114587343) (lf 747687706284572708) (lf 17114587343) (lf 17114587343)) (lf 3490145)) (node (node (lf 8043492070650799079562) (lf 141296371974152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 116561924366468) (lf 76970780409868) (lf 116561924366468) (lf 116561924366468)) (node (lf 68727597867061) (lf 1098969576731738150) (lf 68727597867061) (lf 68727597867061)) (lf 9372026932528314974224))) (node (node (node (lf 4764852231) (lf 7822320292945868685340) (lf 4764852231) (lf 4764852231)) (node (lf 1433773) (lf 891803990382395425) (lf 1433773) (lf 1433773)) (node (lf 5436448785) (lf 78072708153358) (lf 5436448785) (lf 5436448785)) (lf 3482023)) (node (node (lf 7527046280383705464964) (lf 8043618180232095678508) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103366442524836) (lf 6124949611188743929864) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564270233) (lf 738675009471676442) (lf 14564270233) (lf 14564270233)) (lf 3277107)) (node (node (lf 10256777044239291965446) (lf 9298113888429124780108) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341791) (lf 891787500258377736) (lf 4228341791) (lf 4228341791)) (node (lf 1810641) (lf 9076689887159191650340) (lf 1810641) (lf 1810641)) (lf 3252619)) (node (node (lf 52231030431771) (lf 141296640294924) (lf 52231030431771) (lf 52231030431771)) (node (lf 44535120453641) (lf 76973196525580) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986667575) (lf 135247849668658) (lf 7986667575) (lf 7986667575)) (lf 7379508360984463310872))) (node (node (node (lf 110511187370117) (lf 8043537107742221467678) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992653) (lf 17247584306) (lf 12684992653) (lf 12684992653)) (node (lf 22683533396) (lf 693636814174634006) (lf 22683533396) (lf 22683533396)) (lf 3490065)) (node (node (lf 113811198713999) (lf 8855364992568851546158) (lf 113811198713999) (lf 113811198713999)) (node (lf 135801968320663) (lf 9002650693891923230728) (lf 135801968320663) (lf 135801968320663)) (node (lf 14765744282) (lf 7305793443383040573466) (lf 14765744282) (lf 14765744282)) (lf 3547567)) (node (node (lf 1253401) (lf 9371927887421373104206) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 5682236762817187397644) (lf 516153) (lf 516153)) (node (lf 16712081577) (lf 891803990382493734) (lf 16712081577) (lf 16712081577)) (lf 3539325)) (node (node (lf 270353) (lf 141296774234126) (lf 270353) (lf 270353)) (node (lf 1486237360290627659) (lf 6125012664882062114830) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69827377979451) (lf 1098986069003157572) (lf 69827377979451) (lf 69827377979451)) (lf 8855355973274968883224))) (node (node (node (lf 5033287691) (lf 7896044219945569435678) (lf 5033287691) (lf 5033287691)) (node (lf 3288703017) (lf 1157560357318737988) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 747680009703178262) (lf 1761367) (lf 1761367)) (lf 3293467)) (node (node (lf 82209907429036952849072136) (lf 9371927873127721943092) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 693629117593239560) (lf 12416639145) (lf 12416639145)) (node (lf 14832738461) (lf 84669778198554) (lf 14832738461) (lf 14832738461)) (lf 3391821)) (node (node (lf 50029859659787) (lf 10805583994) (lf 50029859659787) (lf 50029859659787)) (node (lf 1450145) (lf 7305649320498383061004) (lf 1450145) (lf 1450145)) (node (lf 1639378441399271468) (lf 891803993067012134) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 6862900443329807499280)) (node (node (lf 98967322140804) (lf 141297311105046) (lf 98967322140804) (lf 98967322140804)) (node (lf 100344827939109294114947084) (lf 9076536752677232869390) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140754468700348) (lf 108859839316038) (lf 140754468700348) (lf 140754468700348)) (lf 7526983236581629083676)))) (node (node (node (node (lf 11074084997) (lf 9297969746852769595420) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 141297579933722) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858267791) (lf 882783597256802318) (lf 114912858267791) (lf 114912858267791)) (lf 2105593)) (node (node (lf 112710479093899) (lf 7379508369780556333096) (lf 112710479093899) (lf 112710479093899)) (node (lf 168229171806259) (lf 135250735710316) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973385241) (lf 82470754942998) (lf 5973385241) (lf 5973385241)) (lf 3309863)) (node (node (lf 1237015) (lf 8043735281518988918842) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 74771757154312) (lf 8389107757) (lf 8389107757)) (node (lf 778273) (lf 90167201644580) (lf 778273) (lf 778273)) (lf 3309933)) (node (node (lf 8043618172539877081226) (lf 725164211797442572) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4899528711) (lf 1107962482066341900) (lf 4899528711) (lf 4899528711)) (node (lf 139104933028053) (lf 107759387836466) (lf 139104933028053) (lf 139104933028053)) (lf 7379400274593406222360))) (node (node (node (lf 1122313) (lf 9298077833243826683932) (lf 1122313) (lf 1122313)) (node (lf 1433739) (lf 141298384846886) (lf 1433739) (lf 1433739)) (node (lf 14027448525) (lf 1107963581578444814) (lf 14027448525) (lf 14027448525)) (lf 3178761)) (node (node (lf 1171471) (lf 8043735273822407524396) (lf 1171471) (lf 1171471)) (node (lf 134153036538020) (lf 630578721870413832) (lf 134153036538020) (lf 134153036538020)) (node (lf 67626206978123) (lf 747682207786909722) (lf 67626206978123) (lf 67626206978123)) (lf 3359031)) (node (node (lf 100615985504407) (lf 9371927886321861476428) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341879) (lf 891787501197901832) (lf 8523341879) (lf 8523341879)) (node (lf 2105561) (lf 1107975676206071844) (lf 2105561) (lf 2105561)) (lf 3473785)) (node (node (lf 86441664369572614550798350) (lf 141296640409612) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 110514274869385) (lf 1098955282677874700) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654621749462) (lf 135247849947186) (lf 139654621749462) (lf 139654621749462)) (lf 9297969744653746339864))) (node (node (node (lf 110512261177481) (lf 8043564129339985739806) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 17247879218) (lf 1433647) (lf 1433647)) (node (lf 696389) (lf 7305649325995941199894) (lf 696389) (lf 696389)) (lf 3293461)) (node (node (lf 783713206245908618) (lf 8043618184630142189620) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107986675685179542) (lf 6124994647185017716744) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820701) (lf 9076680874462378754074) (lf 6241820701) (lf 6241820701)) (lf 3260741)) (node (node (lf 84628054252200188107210760) (lf 9298140914424935563348) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 639588117866725388) (lf 1564861) (lf 1564861)) (node (lf 16644964520) (lf 1098969576328544294) (lf 16644964520) (lf 16644964520)) (lf 3506559)) (node (node (lf 1319057) (lf 141296774627342) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 693632415188598798) (lf 1679437) (lf 1679437)) (node (lf 13946306041455445753914) (lf 107760327688260) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 8043735262827291246616))) (node (node (node (lf 1155211) (lf 9297996769550045495326) (lf 1155211) (lf 1155211)) (node (lf 7583703081) (lf 141300532330566) (lf 7583703081) (lf 7583703081)) (node (lf 7986667543) (lf 82470620250134) (lf 7986667543) (lf 7986667543)) (lf 3473693)) (node (node (lf 114908697043081) (lf 9371864823832450269238) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 7305649318299359805448) (lf 16711622837) (lf 16711622837)) (node (lf 6376087583) (lf 1107970178648227866) (lf 6376087583) (lf 6376087583)) (lf 3539279)) (node (node (lf 10404369013426501148682) (lf 725162012505718792) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1613893) (lf 738667312890281996) (lf 1613893) (lf 1613893)) (node (lf 69826572574799) (lf 91266713468966) (lf 69826572574799) (lf 69826572574799)) (lf 8043564121643404345360)) (node (node (lf 2751782919) (lf 1098966829831716886) (lf 2751782919) (lf 2751782919)) (node (lf 120960239378628) (lf 7305658328797149446158) (lf 120960239378628) (lf 120960239378628)) (node (lf 69827243663423) (lf 1098987168917782598) (lf 69827243663423) (lf 69827243663423)) (lf 8855148809891132719132)))) (node (node (node (node (lf 13221798021) (lf 9371765730346996776988) (lf 13221798021) (lf 13221798021)) (node (lf 11342766217) (lf 90170758610980) (lf 11342766217) (lf 11342766217)) (node (lf 114363102445710) (lf 9076680867865308987406) (lf 114363102445710) (lf 114363102445710)) (lf 3227907)) (node (node (lf 95118293082253) (lf 8043699242826365239336) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557187621) (lf 141303619682414) (lf 3557187621) (lf 3557187621)) (node (lf 14564384981) (lf 738675004639838234) (lf 14564384981) (lf 14564384981)) (lf 3375405)) (node (node (lf 30238247673863) (lf 9371927876426256826426) (lf 30238247673863) (lf 30238247673863)) (node (lf 16980091067) (lf 74774978379784) (lf 16980091067) (lf 16980091067)) (node (lf 729121) (lf 882795691884707876) (lf 729121) (lf 729121)) (lf 3457393)) (node (node (lf 121506572230797) (lf 747686058225090572) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 882782500161093644) (lf 118211393167559) (lf 118211393167559)) (node (lf 138555110105300) (lf 108856617779250) (lf 138555110105300) (lf 138555110105300)) (lf 6862900447727854010392))) (node (node (node (lf 40134926082057) (lf 8855419025868775440412) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416805) (lf 1157559255793827878) (lf 59926672416805) (lf 59926672416805)) (node (lf 16174948557) (lf 78073513754638) (lf 16174948557) (lf 16174948557)) (lf 3178765)) (node (node (lf 43432789811215) (lf 9372026947921477763116) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258023) (lf 5682236760618164142088) (lf 65424633258023) (lf 65424633258023)) (node (lf 8255135819) (lf 747682208726433818) (lf 8255135819) (lf 8255135819)) (lf 3522871)) (node (node (lf 118208171532435) (lf 9298276018015710412876) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819325103) (lf 74774978576392) (lf 12819325103) (lf 12819325103)) (node (lf 9445732885817342951584) (lf 1107975676206350372) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3219847)) (node (node (lf 105014032031887) (lf 88520215904270) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490512009) (lf 6124994650483552600078) (lf 13490512009) (lf 13490512009)) (node (lf 113643749955258445950812216) (lf 8188182578) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8855256894083166552088))) (node (node (node (lf 900812294115631236) (lf 8043591150937750011934) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 97318524477583) (lf 17247977522) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704738771141) (lf 738672810448420886) (lf 134704738771141) (lf 134704738771141)) (lf 3277079)) (node (node (lf 927837191354310794) (lf 9371864822732938641460) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655833) (lf 675614719083724808) (lf 3825655833) (lf 3825655833)) (node (lf 14832853205) (lf 891797395997245466) (lf 14832853205) (lf 14832853205)) (lf 3342663)) (node (node (lf 972878685320454294) (lf 9372081014206750490710) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105535) (lf 7231799293808627335180) (lf 2105535) (lf 2105535)) (node (lf 68727060930637) (lf 882796791396335654) (lf 68727060930637) (lf 68727060930637)) (lf 8043465042451602014224)) (node (node (lf 160531650773029) (lf 747686058896179222) (lf 160531650773029) (lf 160531650773029)) (node (lf 59928551710789) (lf 693632416128122894) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727732084845) (lf 108858899513414) (lf 68727732084845) (lf 68727732084845)) (lf 9372026936926361485336))) (node (node (node (lf 1155085) (lf 8855355976573503766558) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 1157559257941311558) (lf 11879702673) (lf 11879702673)) (node (lf 122609976533143) (lf 882787995303313430) (lf 122609976533143) (lf 122609976533143)) (lf 3440927)) (node (node (lf 7674638256168252850312) (lf 8855401025763917086774) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624059232307) (lf 9076536749378697986056) (lf 67624059232307) (lf 67624059232307)) (node (lf 6375989279) (lf 747687701452734500) (lf 6375989279) (lf 6375989279)) (lf 3277139)) (node (node (lf 102814874558611) (lf 88519813251080) (lf 102814874558611) (lf 102814874558611)) (node (lf 178126521466949) (lf 747674508923813900) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523735087) (lf 91267652993062) (lf 8523735087) (lf 8523735087)) (lf 8043618164838932889616)) (node (node (lf 100067236446375) (lf 88520753365014) (lf 100067236446375) (lf 100067236446375)) (node (lf 120960037978252) (lf 9002758783581515202574) (lf 120960037978252) (lf 120960037978252)) (node (lf 115457138711701987074490430) (lf 135247849947210) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 6862945485923151052828)))) (node (node (node (node (lf 2617319431) (lf 8855274910680699322396) (lf 2617319431) (lf 2617319431)) (node (lf 11342749833) (lf 90170759004196) (lf 11342749833) (lf 11342749833)) (node (lf 7583965263) (lf 891790798927478798) (lf 7583965263) (lf 7583965263)) (lf 3326211)) (node (node (lf 112710479093893) (lf 7822230229749414133804) (lf 112710479093893) (lf 112710479093893)) (node (lf 7852171301) (lf 135250735743094) (lf 7852171301) (lf 7852171301)) (node (lf 14564368585) (lf 738675008532152346) (lf 14564368585) (lf 14564368585)) (lf 3457327)) (node (node (lf 47832447049751) (lf 9372081006510169096264) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 882780301137838088) (lf 12684992669) (lf 12684992669)) (node (lf 1827025) (lf 891802891139465252) (lf 1827025) (lf 1827025)) (lf 3178869)) (node (node (lf 1302559) (lf 891801246301208588) (lf 1302559) (lf 1302559)) (node (lf 14362984647) (lf 891789699281633292) (lf 14362984647) (lf 14362984647)) (node (lf 2023543) (lf 1107994367903711282) (lf 2023543) (lf 2023543)) (lf 7379454317788934766616))) (node (node (node (lf 9740205152083657170950) (lf 9372026939125384740892) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879686309) (lf 107762944606258) (lf 11879686309) (lf 11879686309)) (node (lf 16174948497) (lf 7231817313704694988822) (lf 16174948497) (lf 16174948497)) (lf 3375377)) (node (node (lf 43433863667727) (lf 8043699246124900122670) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 7231763262812585050120) (lf 135802102669479) (lf 135802102669479)) (node (lf 14899970267) (lf 84669643505690) (lf 14899970267) (lf 14899970267)) (lf 3408193)) (node (node (lf 963857191877664914) (lf 9298122896727891165262) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819292319) (lf 1098953083654619144) (lf 12819292319) (lf 12819292319)) (node (lf 974919) (lf 90168141660196) (lf 974919) (lf 974919)) (lf 3391869)) (node (node (lf 1318945) (lf 891801246435426318) (lf 1318945) (lf 1318945)) (node (lf 7969930299079227113608) (lf 675618016679084046) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712130777) (lf 891820485607211076) (lf 16712130777) (lf 16712130777)) (lf 7822320290746845429784))) (node (node (node (lf 1006739467) (lf 7379535385880762466334) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 141300398391364) (lf 105015105872015) (lf 105015105872015)) (node (lf 134155184308437) (lf 747680008763654166) (lf 134155184308437) (lf 134155184308437)) (lf 3490073)) (node (node (lf 26939175854089) (lf 9298113875234985246772) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825541145) (lf 7231817306008113594376) (lf 3825541145) (lf 3825541145)) (node (lf 14832804045) (lf 84669643702298) (lf 14832804045) (lf 14832804045)) (lf 3244363)) (node (node (lf 32437673631771) (lf 9372063014101892137072) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105533) (lf 693631316616495116) (lf 2105533) (lf 2105533)) (node (lf 1639378441600868428) (lf 9076680881059448520742) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 7379400270195359711248)) (node (node (lf 99517145063557) (lf 1157532866440626198) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551710733) (lf 7305649321597894688782) (lf 59928551710733) (lf 59928551710733)) (node (lf 114852675792889672121417788) (lf 108859839037510) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 6641539521041959993372))) (node (node (node (lf 42333143965709) (lf 8043735266125826129950) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 141300532723782) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568621101206) (lf 891795194558070806) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3178789)) (node (node (lf 3557007385) (lf 9372080996614564446262) (lf 3557007385) (lf 3557007385)) (node (lf 12685107355) (lf 7305658325498614562824) (lf 12685107355) (lf 12685107355)) (node (lf 14967070879) (lf 747687705345048612) (lf 14967070879) (lf 14967070879)) (lf 3318163)) (node (node (lf 102815008776331) (lf 88519813742600) (lf 102815008776331) (lf 102815008776331)) (node (lf 117111747289221) (lf 9076545758776975998988) (lf 117111747289221) (lf 117111747289221)) (node (lf 13577380161132188794928) (lf 91267653271590) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 9371864802941729341456)) (node (node (lf 1384489) (lf 882794047985975322) (lf 1384489) (lf 1384489)) (node (lf 52232104534087) (lf 891790796242960398) (lf 52232104534087) (lf 52232104534087)) (node (lf 140754602934462) (lf 135248118464586) (lf 140754602934462) (lf 140754602934462)) (lf 7527046286976412385308))))))
set_option maxRecDepth 524288 in
private def p23777 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd340bd800b120e05c4193887a9d4314cc1b58369009e03e2477c60b0c1e1844294836b06be067441888ef0a9d28de0ad87ca91df182c51b88d70c1a24ec30889350a660dac1b481dd03be087c45680f911de1dfa74ec6110c1e08442a74a319d3a28c251bc60f0c1a0a442cc860b0c1a24ec30789390b0e28da74ec2cb152f0adc1f44a378c22183c2a78211146e14f454b4a7386e63a540eb48fd82f6241a47dc6270e2d23ce48385c9125d02261b4835f01120784478c00d04990226299836b06d2002c47881dd00ae022403980f491e30da41af806f049923be0c882350ab201f405689a6919b1844307854f00a21532452c6110c1e287410f85549123183c30585b090bb16ec1d4872f0e321b62408c103020220423bac01300151c56006800a8e270744158448d843e07921f4ce910c16183c47e861111f6183447f848d11de155c1f488f30b0a2a34374844f14bd1ba6307860d06ca0d7c2ce8387002e0a9a1f4c81706de182c30888fb091a23bc212860d11fe155c268860f11fa18041b2835f0e2a01dc1f486e70dd2188c31387130e8615fc1a5826b04de178445288910b06161c46681dd05611c56305848d11de1c54017853306d60da407c8ea90ee9205e297852908b91ee607d800a891b12343dc8a8d102e183c3068596902f14bc2948ea28f73182c30788fd0c1a23fc29785290b061614479837908c9123638a802f0c16184447d860d11fe14cc29785290ab229cc4528e9d0eea1ee41fc80770142205c24688f311e23ab442e48f18e2a00bc305860f11fa14bc1b58365092a23c242ec60d0c1623fc18884d50c2223ec2168271038e183c47e860106d62172246c60d0c1623fc18884d50c2223ec2168271038e183c47e860106d61614246885d8b761ca439586230c4a19b43218705032a039428c815d034a02bc73b885c8f73182c30888fb0c1a23fc2ac88a50e2a00bc297852906d60d941af837911e6056c3dc81011d413aa6305861111f6183447f8557134e01fc74588168e2b14bc2948a730e2a3aa422e4a738c16183c47e852f06d60d941718eb311e3056c3dc47158c16183c47e88f3091a183447f85850c2223ec38a855711de1564452860106d20d7c2dd872b0c4a190c5398e9d13021dd4138859d11e23a96749824c94e7182c30788fd11e6123430688ff0b0a18042dd872b0c4a190c30888fb0e2a155c4778559114a14cc2948eab11e20ef41fc48f180ee026c3ba81c71d491c56305860f11fa184447d860d11fe18044be83b7077a3aac47887150c4a1cac7598a7311e6161424685ba94e7182c30788fd12fa3acc1db83bd0c2223ec75588f10e2a18943488a731d6212543dc80511122150c1034eb385c20b8c44880510f713ac64be83b7077a182c30888fb1d5623c438a86250e56183c47e86010a5e14a4757c5bb1d5b160c23248f18c16184447d86010a6614a4290857f084a107c21688ef11e21dd41fc80eb08353aae13782711122013c3ba4ea98c16184447d860d11fe0de44778557077a25f2753c2711d4b10b40744ea386f21172750c8170142067274fc7410e7d3a76299836b06d2026c07c4e9b8c1e3a66308854e9d2f1b4c31081da9d2b1a1c368c6ff0da10126024800a9d2707742a74e918c1e3a3e308854c9d1b161c528ca5114393a2e294836b06be0672528c29714a13a261af835706053a1e03383c89d0b01c40c74e8388921bde00186f70e221862740c1b3030d39fe345862f8e6a18ba73ec29f03b539ee25b844682ff0ce40bf81ba9cf3181c24484eb0a3139de1ab8521037539d60e5819882f705ec0bb800a9ce701b40534e6f8a3239bc3824e718a3217cc3a487009cdf189439585b89cdb072c18a833506d939ae036800a8317127c22f4189831600240c4499d933626741b64e698d7e0d323d9c2b90f650b4610982d09ccf01b40514e2b8c561c2a32ace2b0ca93996312872a8e0f146433687410e0518a631487070a311a76268855d047a0fa434e86eb8e121baa3a4c74b0e91398e39b86549cc312e46984e5f888e05bc72ec6f50cc71c9c3314e5b80de002a4cac27b063207744c9c99513260db250fca1f14420db272cc1dd06320aa20a9c1cd02a51b7e36f86549caf34bc29c8d2a82b307340ac4e558796394e34486f49ca31bfc39d4e4f879e0f2a2fbc6030bed39363a0866c8ac3181430485609c971d043894e498dea1ce6393873887330eb41cc4e4780de091405146fd8e961bf2376c74b0dd91be6223861d8df2163430e87228caf1c4432b48c38c22183430588cb1192155c4614e45801a0fe2721c36906be005c00a824c9c3b38741e646178c2e000a720c06b1c51186e001861d0c3518f639b863c9c7f004400546df8e6e1bca344c7270dbd188631086889c7b1b243784e0f80c2383a325c7350c9538ee030819302d938e62c385851c6f0a3471684469c6b1bfc37c4e338e221bda718c3ad0a9938be224828f1c5b1be437f86a89c571cdc3524e29802a002a713c1930219389615a89f49c471a8c33fc7350cfd388614c828c8c6f1cd431b46a78e221a9a70fc3cb1c3b000c36f87270c2d386e70a83729c331bfc3714e1787ae0f2a70ac6dd0d931cd43644e1383b2000c33f87350c253846034823b07be383e0c980869c1b01ac00546d58e6e1b52705c55b0aba2562346c7370d19) (q (ReplayFast.packedGroup 6 0x40407c89510f0e00cc01a8899123a032c0e881dd116e01f4757826906de0de40ba84270d39032e300836506be032a064c52f06d60d940ab81370c16183c308853306d60da4064878701f2012c02685548193182c307861112be037c4aa80dd11d204c406482e102522262064c60b0c22037447480df12aa1afc0e1860d0c1618444b083110c021ca4307895f091204c41a687030a5e0dac1b2835f02b604a4064800f01970ac42c185ba81930dac1b2852f02b60364305860f0c22257c244860106be015c064800b13be0aac2c185b68193182c307861112be1224306896109aa070c09b86010a661484064888b09e60cc428c88c9084e108415089491c4a032c1d7841481931844305852106d604bc1f483230656246446480c902fd04a61b583650a5e056c017860b0c1e18444af84890e061904306896109aa070c3008051008a247421585191cf2039c279895b015e222c09481811ced04c6308860b06ca0d7c1368269113222dc0ee82a681bf182c30886bf0c1a258418881c30c1e257c3008131025a04cc44583e905b20cb41a6860b0c22183c297836b06ca056c06f81b10f0e012c2aa41b18c22182c136826904c6226445b88c9008a089400540df8c22182c02680510f0e09b444c40dd8d7e19d4306860b0c22258418881c3026e183c4af86010a660dac1b482dd01fe1f5c53b850d091212444aa891d1c5a04c4099888b07d20cb41a681b1015e03d43c380df0c22182c2978365069209b406e889903620144445813102b1037e30586110c1e257c53b8491123a12244aa850d01fe1f5c16e86bf0cea18344b08311038604dc300898d026204cc44583e9065a0d340d8826d01be2264028896a94ef182c308860f12be0b7430689610b0e1ca4529c6010b75277e305860f0c22257c096812b12aa16941f441378c1a182c308860f026e392c3eb859913bd1a4e38c8692826f04dc1b2835f1d3a0a9a505c0fb1cd51976396865c93cf0a9c13546458c8a29da4efc60b0c2214bc294836506be0aac22f89de93b31b041a648118a520dac1af8171033104de308860b0c1e257c4f389d900de002c07d8811111604d409b83e912aa16d42d28a0b14a63a2455082fb12312046305861113b2279c037800b1c961f5c40885830c1e257c17184950c023aac31187290b753aae306860b0c2225841af89d913ce01bc00580fb0a520dac0cc883f0622135472587d7038a01dc290866d032a3aa60b084c312b5204630586110a5e14a41b5836506be03ec155845f033220444a849d98c16184472587d713b23a8e308860b0a5e14841b2835705920fa408c89551d33224423f49e78c22183c1b4836500260034110854e93bf254408188e893b32764308860f1c62279c4f585330a52277c1f783d702e927664ec854313c53a5625e895a9c9738b474a86110c16183c4af81291c9604b409580fb111620fc4aa83e90b6a1694505815f1d12246235bc733057618ac35b4e959d1a396a357c74b0d5d3a36297836b06ca00340ad4e4b8a520dac1af8e2d01f60662716c36b06ca14bc0ab47078e0e0652712c5330a520fc2322c981074a2992313c6270c89299e3a58672830306040054a378c221834305888d0aae222a518c60f0c1a182c2d785b10b32119c159829112cb111446bce2d051521ee297852108fe235c43d493988320e7a47ec60f0c160d941ab82c9059611e42d748d78c22183c30588fc90631844306860b1062235c4b0493594962a441b28357146124be53383d71509241e23e85ae91fb23bc2ab895f0b4a2552477c60f0c1a182c4b185a512ad235e2ad88b8906318443058830915b1844307855490f7294c7128a389063155c2ae88b68eff184430785330a5e0efc2a641758efe05d4306835f0c1e0d943e5c2a70b311dfe305860d127605d4307893906ca0d7c1548e8d11ad1ab61de83828d373a540ec46998c22183c10b854e8d2f096c0fc42a18c16184449a860d12760d7c1b48175049a22b42ac8a1906ca0a84525462d8c561922312c60f03fe3a62150c2a7052e235a0bace9b0c1e18440ba854c84d7183c306852f0a5211742ce423d84d61564187823d0afe392c34c417591de01dc0e8860b0c1a24ec3088935054200bc027877f038e09c421680e90c82188c34c817511ae07744568559061e08f20bac60b054201443e5804f0efe183c49c860d1276161c0ba42a18c16183c49c860d12760d941af82a10b06161c15588d68a1714cc1b58369015a02ac03580f6854323bc009860b0a6614bc1b5836906ca0a843bf80f700d6142c41880ab03ba235c07f8a368a1714cc1b4836b01ee02bc477807703a2182c306893b0c2224d4300852f0a520d941af8097115a09ac2ac830f12ca25f411e86970d3618b431386730e86056c0cc85e10f9605240ae850b13d606b40d9887a854323bc009852906d60d7c06c82a103ba02b4053806d03310a86305852f06d60d9446b8a3702eb183c305893905ba183449d830b0c2224d413881c711de004c0e886010a520dac1b2835f06ae125407f8831033201b475186230d5a1cfc1508175069a1b04312872b0b6e167c0bd800b120e03ec14382cd07d105d6305860d1276180447e887b02e605d4483892f05f2132c2ee48fd8c160c9c47e4ea38c1e182c49c82dd0c1a24ec1858611126a09c40e386010d7e) (ReplayFast.packedGroup 6 0xd7c158846511d616244a9417f8836252a065c60b0c1a38b43ed891f005e18443078555043e032c306860b0c1e258c171804301921804297852906ca0d7c15888eb053e06041b781030111032e305860d1c5a1f6c290835706d606f4446891f005e010c45289d5136a06a40e0860d0c16183c4b18491019210a402186010a5e14a429082e3022a255c241859f0b721cac397872d0e321c1436c85190752114c1b7808988ca254a040c41b04c21834305894b0192232c2b9860d0c16252c46580b91395011e3848646808b09c421680e48087160c306860b0c1e258c308860106d614a41af808100863a44022819d1082011c3ed82e3092a16ec395872d0c860224750854e8113070c01780c90c1a182c1b4835f0f12014c138842d043e032a023c8cd01010116040860d0c16011446687da808b01dc040802f0b061834305860f12c6032430081c505c612542dd872b0e5a190c0228ea70f11011630780811d221844027854e8087020401785830c1a182c307896301921844300836b0a520d7c0038011001a09ac0ce88410386010c48f85550852124402280410fb61e2417182710b761cac396864301d201f404488b880871834305835f0a520dac006819d1082070c007802f0b06183c4b180c90c020da402380430fb61e24171849504e210b42dd872b0e5a190c065c0e900fa093445c408186d614cc297836506be056c748817f019609ac1df80810662004c15343318c1618343ed836b0a5e14a41af8a0b03322104080845d12a5032e306860b0c1e258c1b583650a5e056c3ed849505c6160c30085bb0e621c2432f81c502fe043c0a78e910e561cb438287290e821b9c299852906d20d7c1b7833106f60de449d837f033a03e4420878901fe00cc03f88eb1136032c06e437f81921094306860b0c020dac294852106be01dc50581991082134c28c83e5098212c44ae437b8c1a182c748833106d60d94297815b0fb605fc294835f12a60e1c08088410332067404780fb06fd0cc61bd837d0dd105fe7488331075a3a6c0bf826b0a5e14841b2835f06ae0a9c10882c91d3105fe305860d06d60d94297815b0fb6183c0bf43318c1a182c1b583650a5e056c3ed852f0a4211f4307860b02ff16bc306860b06ca0d5c0bf422587c60fe449d419b85c20b8c44d80510fb50606214849110b905fe166822511fd04de12d80d6810306040cd817f0c1614cc294836b06d20d7c0ce808101f60ebc0ba80dd026e03e4005801106610ebe1bf8e2481bb03740ba437f8c1e18341b2835f00160dfc00b82a70b3902060c080811c4a183c306859706f23a3a040c36b06ca14bc0ab835f0a520674305853306d205d441889eb134e0204198834901f225f40a48758869300441d78382866320c4305852f0a52117452f844f1066020c45842258c1a182c477822512ad0cae518844b0b2d0a8638486708303066c0bf86110c1e14cc29785290a42060419588fd07d2224449a8349001603ec198847f05420fe4749860f0c1a16741bc839c8693078400b826a866303ec43d432b9d3a0602112c11913e906c60d8883d104a05a43fa41b1844a21c40b0891683370cac294835f06d6066c305853307ea05d41988831140e06c454a8a81097a20f2198c60f0c1a16641af861106d23a92195c5290a42130a16ec37907f105fe039817e845318ac33e417f80ea05fc299836906d603d4294835f0336182c1fa8175106206c44d380810ec906c65038193134d05fe03a836b1cee08a40d8817e844b058c0af888882ff14cc29488fd07ea05d40bf8891126905fe294835f06d6066c064860d0c16155c0bf8a371082057c48d41b18a4214cc1128419073607e41d681b084c70bec71741b183020774135418186d20d7c126413781021d94041876c810301fc040880481931844305852906d60d7c09b80c9033a20fa098c3af00a9037641889a681970da41af81dd0499032609b85330a5203241fa82a08193070c306860b0c22258426a83110262032c0ca80dd0fae03fc47480c9021e04dc299836b06d20d7c03f80830f0e22dc07a824d03ba1a5c75140cb8c16184406e87d701fe23a41b2835f019619b431187290c16184406e87d70c1e257c24a82e314a505fe50183df132104c6064810f0c22182c294852106d60d5c0ae81b91d52222a094c0b713910376064810f1c59032606481370a6614a41fa40c9819204dc308860b06d20d7c0ba824d116e20c404189a68197160c15540c9826e14cc29483f50262032431180cb01ba205c094413181960ef406e412f80e6002a094c175001e1cfc306860b0c22258418884d50c1e257c30089510b0a17841c381370c22182c1b4836506be0d5c08087d7009a1e1c03f89a507ae267206fc0710f710376065821f1159032e308860b01ba2544065860b0c220dac1b2852f02b61f5c07f88e90a660da409b80f90f0e247445680df03ba01f445b40dd8c22182c297836b06ca040406e40df8c161844299836906d604dc07c87870a5e0d944b5803501bb056c3eb40cb8c161844299836906d604dc07c87870192188c373866d0c1a258418884d5038614a4290881706de0de40ba807f084e06541f2815d135e131474a40c98c1a182c30889610622070c09b860f12be1804299852f0a520dac1b4865b0e52037447480c90fae1254171814f005e))) (q (ReplayFast.packedGroup 6 0x182c29785290a4212fc11285af0b6211f409d8139058e0124198818b06f5012630786110a9e15341b585330a5e14a41af835704620c0c024800b030e0efc00a819c844b105429985210826183c308854f0a9a182c2978073044a16bc2d8847d027604e402480d100160efc00a8ea0844b01cc29985210826183c308854f0a9a0d941ab82250d32096c0cc81370efe034c75084911c810896297852108f614a425f85330826089220dc2b3051d105629d85290a4212fc297847b1532106c4e5437b8a8628d2112c37b044a0cc62a18a3c844b0d5c1b282cb084a0cc42008a85044a291a198c52f0a4211ec20a8181066206a4744457394fe182c294852114de12fc24184b7128d04de0398136892304d416644298ba6394437144258a52148425f852f08f6124451784010829066e30c80028333096c0fe418b8a52148425f8533082606042418401148e271c039819b0a52148425f860b0852280c21282fb0ade245a0c0c18103321834305818a8ab701cc06b44f3801a282a262c4ab05ea38ba1bfc37f147912462628a38890712442418a74898b11ac5154491880e1024537441b8a4214cc057841b153629d4541849108061052248c46b14e9120e2018a8288a7024c1264429897612dc50144278a52148425f44258c22183406489590b8e244220ac60d0c1624fc4a085c512790fa62f585d287cb01a41d7c4bd07990ea67468e8a86ff295c15a89f886f70d5c1b282cb0c1a2a6c51a8a99149e0adc23583e911f2171c2e28e2e86630cc41bd8a78866311ac198437b88de278a1a5c45d0b2d0cc623689f485c3174c7248448844b17ac54b41a981f606cc0a2419b81f606cc0c741998b961724021418b8302251c2e38944830318343058909121a1714485417f8c1a05d448285c5120505ee45385c7116902fe4d783df152902e605c876b017e1dba05cc0b70172213a0bcc92d125615644554129887e0a1407b40e7835e19cc3a5863f0cd603941a5819481bb18242be40cb8c1a0bbc2c885c2811f072c0ce408d8622177a044ca670cb1020600886ac809704cc174849d02ad010e0658081009601ac057860d0c1603241b5852906be010c01780eb00161e2404781c704e210b407388410c7e06640bd881102f21d2c0ae891b111a2574339832709de06ba021c04306ca0d7c305860d0a5e0224294846512a6183c4b180dd0b12023206ec60b0c1a0dac1b2852f02b61f6c02180890a5211944a9808106be26040808149108227c450581988103022400680130101032e306860b1d162104047c08900861834305852f0a520d941af846512a60414046c2ab11d5022674883bd02fd0136308860f1c61012e026804b1d220edc1d6808180861834305836b0a5e14a41b2835f0562056c23288eb0fb6040c4a9404f85c20822026c04b0c1a182c307861106d614cc1b4804d0f1203dc1db854c809b012c02683b7009a003c06c821f00ad0136026860d0c1601dc027817f123d013e305860d06d60d94297815b0fb6010c3078963019200d409480cb13010136305860d06d60d94297815b0fb60744021852906be0674420810101fe254c4758465009a01f445c81dd1d3501361b7860d0c16183c4b180c906ca0d5c4b581290066247c44d8379132a0372025c60d0c160dac299852f06d20d9402580f70f12013c0ad87db009a3a74040404f8096182c306853306d20dac07b8789011a2104044852f0192183c4b1807706ca056c3ed836f0252247c0478611009e153a094c495085a09c40e3803501d20ea432486c70db50226305860d06d60d94297815b0fb6010c2948088811f010c306860b0a6614bc00a8013077e0604322891e811b1834305808f0316223404681290015062e306860b06d614841ab81bd0376282c094c015013e02741bf88b8811f001c021860d0c160dac29785290a420d7c0cc8a0b02f2117c23e895d12a611044ab408d8c161834299836906d6012c07b878901921484046808f082a22e449d894b0ab604a20bfc0430c1a182c1b5852f0a520d941af815b0fb6062c1558953020623aa027c0430c1a182c1b2835f1082040407f895311d60de415881dd01590136021860d0c160dac294836506be0674158884101fe23aa025c60d0c16183c4b1804b0336012c02783bd0662182c306804d0f12071c01781a90e12191c07380e902fe1c5c38c872f0c1e258c30086251136014410f87db092a06042dd417f80ee0324306860b0c0214cc294857d0afe05fc1128a5a8353182c306804d0f12012c027802f0c1e258c34a808103d6085c44d82e1040d013602583bd0c1a182c1b5853306d203d402687db03520dec4a9837f1172025c080884086ff182c306893b008603242ad8a8d0196297a1bdc0430a5e14a423241a98c1a182c021852f0a5202640d443318086183430580c906d614cc297852906d210b42128789127603d402680990fb606a6420808982020222027c0c90c1a182c13782711136013c3c4417f8c1a182c2998521081205fa065c0430c1a182c297852906de1154044404b8c16183406587db0c1e18442aa821700961e24040c5330a420da41ab80808197032c087860d0c16183c4b1891f09220324214802f0c2218040e282e3029e197c33087090d8e1cc436d85bb07520dbc2aa821f0303010c306860b0c1e258c297852906ca) (q (ReplayFast.packedGroup 6 0x29cc25b8235097e05e2456c049009a298a1e8ce9d009223f444888ac847b07442bb84b70a52148425f8049009a297c29983ef0c2218342978a8d08b61134492894f129a0f641e88945047a09144574947802e0792195c60f0c1a0caa463c3cd07f623bc1cf44438ce6110a454c2b5051515de2bb88a891871b441ba45778a6614a402683ef0c22183c2a6854f1506251c540860b0a7215dc54285b10b5e07d41cb88c30aea231a165c4790595251e4a38a2e813f14cc294809f07e9252648a815f1075251e29e8a828e0f1c1c54a489f8ab2227a0bfc60d02ea24b42e3817e82f318443068178928b0da41b2835f06ae25141ef899d07ae251652f83d9134d250e307860b0a5e14841b2835701f611fc16485b0928301bc05348a991522a0a49fc4b9088d24f6344891f80d20f3248ec44d06e9098e353828a819312ec13140438192155c02142e18bd60b8248dc46f154119b6034866c9233091400981e4922f0acc0cc490d879e0d2438348e5801e2392383ca8907ae29aa186c1c3061a020c383490b84521462477c4670891239e4778a9a91cb083c0f248e3853e0762458c60f0c1a182c47188e51162239a484c08f030d241e74b837291ff0b340fd46b98d721b3a47bc3d90c89231e2b488c691df14f474e8a3c8bbf3a7c2ef48eb80e2061404880ce91d30f3c466c44b0c91232e25b84488aef15dc2b680c891930134024485b809a29aa3dbc8f70f6e045442d469180be1a4245cc3a10a99179602f85e4916f0d941af89e69163171c71c48ad9532150451a48a98a7629ba452c20f03f11dee03b88a900fa1dec750839d0091226e00b838291330ecc1ce849b0a990d0e13c857c83770d0c0dd405180a20bc40ad488d937226ec29b488b803e00a456a4889828e0162318c6310dc921ee2ee88719d3e39a242ec2b303f5201610881fa84ff087c1db880503ca0e6c13f87268cb7008c32d484f863209d41b642b7856e0a2a420c3df07ae2e0a397c3df07ae2dca1b8c3710d9a1a241e483fb0e5e0e7a41fc4a302ad20f613f857c906710cc1cd4831803e16da412c68907951af635e867c843b0874151c2a303cd1e262378788902f119c3224811802638321b8c37107420e74397c4670e5d201610f83b70aa11fd622287db8742119c1ce47d7842207e23dcc42f08311e2615c86ac8dc70ef437147878aa21dfe13c87268edf007430b476d87ae0dda32dc6170e5a1a2432d4765851e1d66353819a815b02b400280a88e970bac2b942d385720a3a167c2d306a20b3a3a0c6bd06ed196e32d83c88d8f1504363473f81da028a39bc21503f11cd636483728e5f111437a86f10d121b241e4865b06e11cb635e83728e57085415e81fa8e5300740cd4727886615f2390c3a107011c7e1e687199ca6111a38bc44500361bda388c21303f11c3600d8bba8e1711442224669897219a2384c3bd07091c1637b84448e07112c22346ff8dfe1912380c6310da51bfe233839f073a0fec1d08e1b07911ba61d5839a8dcf0eb41cd46e380220e1236dc5391a011b660108ace8d8f14fc29c8d668d8b119c36046c39cc6049a35cce33089118ee31d86b88d830eb41ce46bf85320a2a35ec6c900051aee15986b183fe07ea356c149003a049432b819a8d57186c354828a8d4306cc067469f83fa07e40db869d85ce0b3234cc29b05151a5610581f887db0fb41c3469181b6021233ec3d7089e0dda33dc3cd0ce7119c338c3fb073d19b625c839b073a0fec2338669879a394c2fa466787361bd41fd86890799199600e861a8cc338d43434659852e196232fc4510536259232dc3a107f60e6a322c44f0c89179600d80db0c2e179404246598516194671181da8c9f01b4714464d852208d40f4455f8baa15e42af4649802e0e1a323c01703d119162228e3d06ed19061ef83c88c7f004c50545f589721122073c1c301cd08f6302823c811b181404645bb8c0e16ea2dcc6070b7106560e181948be7180c2f941c78c0617d2070c1c701c1038e0e380e281d3071c07440e5838e03920a7c1c5029d177630285dc8c771c2433d45b78d7616da31cc6bb0d5518d635d86688c671aec32846318d7618ea315c6bb0c69188e37f86668c3f1bfc32746198dfe18ca30ac7190d3d184e39686b08bff1c4439045fd8e2219922fdc7110c99179e393870c8bcb1c9c31c42738e6e09ca2f1c7370c61178639a871e8a331c2c28c45df8e0614622e1c7010a310d36361834c84e71a8413940038c26000a2dbc61f0005167630a8002835b07040d641af838206ba0d5c1c10355162600b8384808b071c02245818026391a2bfc2ed1cb103e60e780f881e7073c07940f1839e03c207bc1cf01ed03d60e780f4837b07240de41b9839206e22bec6110b01056e0e6815a82ab07340aa4157839a055a2b9c60f0b8506ee0e481ba8923182c2ff44838c1617f2212c60b0bf5107630685e6882f18342f244158c1a178a094c1cf0251012e0e6804a86f7081c1a686c106d71cb43484331869a146471586c48463112c22242258d7a0d320cec34d0d8e1b120c5c0fb03663a120c0c41d0a3e105a024c0490316270c53f8a750c2214cc2948521082629bc25f84b7090615cc0c089430ae208b4462418b833a062c307860b0a5e14840cc82c7120d06760248a750a7a28aa0c5c04914ea14e453c40498c1e) (ReplayFast.packedGroup 6 0x1fac0898790812f05dc0548077012e027411e817902ea1844297852906ca0d7c21381e102ba027c0c48a5705ea0cac54e82ab08be0f44228829b0bb638e42ec819511b62154276866b0ad20ccc3a481c683c305d42bb8a0f00d212e40f088ef0c1e182c2d741e1809215dc0ba86f50d120f2c026c04d0e0d05de11e817509e902a604b85330a520fd404e81750aee02fc4d7842700c602a45078e89097205c6416887502be240a054c097084e02740ba818914ae0bd418786a9051e0b4c1598891154102663ee884d02c6212204bc52906be39d404e810f02f205d42bb86110a5e0d941ab809f00ea002c0bb8157012e08d42ac809900ce273c119825b05920dfc4a187b68133027c0bc80970ab2157411a8175021e0274297836502ae3a2c02485770c2205c404c887701521f1a0b8c0490a6614a40bf8e72812f05d4087809d00ea295c745819106d20d941af835702e2025c0f0830b048a287a187c17902ea01242bb86d10cca261c1a4867d14d50c2e14b865903b61a1c30f861b022e041a0f0c17514ae15dc03389cf048a033c510825b06fe19620b8c175021e01d400581770aee183c305836506ae05c403389cf0466096c4a182c906fe16bc48d88a282e3027c2978365021e02740ab81e1009214cc294817f02e107860bc8175009218442ab890d095e1e920b8c17902ea01242bb884b0f4202a608881490d7a261c1a48a6a813f08f40ba860d0a5e14a41b2835f14ae027c1958a9d0556117c14d845111bd027e087860d0a5e14841b2835708fe2a84166846f0b4623e204ec10f0a420d5c0de81b900e202740548171001605d4306852906be027c1d481e10e0e1f240478149001a261a0f0c52906be005404740a98092013405440c581d60152054c0a9013a043c0ba860d0a6614bc294836507de055c22e87070f92040449340a9813a05d430685330a5223241f78707105d0276087852106ae06e40de807102f205d430880a906160c3c188840d018a002c04e848903c2390c3ff8557100507860ba87070ffe202c0f088b68153043c2908357037a05d4054840d09120274024804d02ea14bc294870714d61174227882a813b043c2908357037a06e4038800b091205e40ba86110a520d7c1d4808f1c82003404e8707130e05243e385590f411226299852909120fd227ac5a1154103160ba8a9d0b0e16140bc810f0a420d5c0dc81bd00e210340058529097e13d43548571031a027c294835f011e004c04e80c48ae305d417a828d14ad13d630f810c881b043c290835703720d941af817114ae103419582ab07a1103652b810f0a5e14841b28357059a11fc55082b908de20521e8c52f0a52117c54e85850b0e2032054c10f0a5e0d940ab84d5021e14841ab81b902ba05e40ba85770c22183c299852906d20d7c05483f507a216142ee874505420654080810507be1f1c3d485591d4a1e821e8c0a907a2103220fc0ff0f851036299852907ea05d40248577017e10342978529153a117c2c388d287a30f4405485330a520fd4308860f09ea3a4c20f44f582ea26ba20fc6110c1e107c2bb817907be043c29081750a5e0d941af81e50556295c195847f154211bc3bd441f83be153a1e8c10f0a420d5c0dc80a90a6614a41fa84d502ba05e40ba836906ca0d7c12680c50bba1d141508195054e01241e8840d809a09aa1e8c57702f20f7c50e823b14a22272062c61106ca0d7c2c1858705620314450855d11a903162ab8559113902a626a8191021e14841ab81b902ba08f40ba8077032a19ac33782a10dda189c3a285dd0b0616142c3810f0a420d5c0dc81bd00e205e402483890c2214cc294836506be0f4405483ef002a028c062839b06f20aac44f88da815302bc308852f0a520d941af80ab0152005400980c508ca0ac446c88db09ea107c2b7840c87a3043c2908357037206f4038817902ea1844297852906ca0d7c1e885710016005400984650562234c2ab88da8ae3043c2908357037206f4038852f0a520d941af8007014a0aac22f80eb0f5612be0a4898687a301dc05786110a5e14a41b2835f01360f44155845f008a236a244ce4107dd0f46297852906ca0d7c155845f0ee50aa60ca80450c4e19ba11ec0490a6614a40bc804302ff01341f74179952a05d62948521097e15dc25b817507a20d941af81791d3a286429c8a9114960cac0bf8a8c82f301240ba83d10c22183c2a683b70a9e0da41b2822102f22a442f5893482f305d411e832b149505d62998529009201341f786110c1e15341db836906ca153c2bb852102ea08840bc8945097e12dc12288aa82f30f442998529009201341f78521055212fc0bc42a982ea0f442998529009201341f780430bde17b4308860f0a9a15dc306860106d20d5c25784bd0b8a24cc49b85710af615bc460892304c203341cb80af10f224a40e081af0912242a0bac3d10a6614a4024804d07de010c2f586110aee148474e82a9142a0f5c25f84b70ad224aa021c04302e922ae308860d115a22ac45a855711650aa64578e9d07a214cc2948049009a0fbc2bb836506be109c0bc83d7125e29041958a6502ff0aa414c88b082f318440ba817902fe24ac1118571117d22be25b8576915b08d4308860d1c1605e21e8c5330a52012402683ef0c22183c2a683a10a9e07fc2bb852115160f4445683d71436)))) (q (q (ReplayFast.packedGroup 6 0x45e3ec87711336001c0028363039e07240e5835d06ce0d5408b82f50ae206143af87d5131e1e644b48165001e1e7c00141178fb21dc44cd81cf0396093c3af81170202266414488c30d51093e3ec877113360d8c1ae836706aa093c3cc87c9132e1a3c3e587d5056625a40f9800f0d161e7e3cf89928f931f643cc877113360d8c0e7835d06ce0d540e687dd12d20d5c02d899300921f240fa87ca8fbb1f643ea81170ffe1f7435447ff851226623cfc6c90cfe0dd408181d8851303fc1444799839e07340ff803300b625a22b8c007000a07240e582f502be06144c741178d1e001c0e481cd056604f44c581170d6215c208bc1c9039a046c08b87988ae3001c0e681c9056604f44c5879f0d1e1dc44cd87ff041e077c4b48149007e1e9c2f181050ae11ffe0e681c90d1e1dc44cd8363039e0d741b38355132601243a987990f861efc08281d90d0e1f7630d80b10fba2622024c10101fe01223eec00506951e7e0e481cd108a044c3cf424f800a073c0e4824e8d1f1a3c3ecc1cd0ee2266c3e1844f0f7d1f0e298852b08b91a3e34781cf039a016c4b487710a6214ac08087d900661f0a3ecc531039e14ac22e87788d1f265c00381c9039a1a3c159813d13160ad44cc468f83fe00140e781c9039a1f643a987990d1e093e12780b5019e2622347c77113360d8c1ae836706aa1f744b4800f13261a3c0f985430052267c2a0898b073a11e44d5468f8d1e1a2c368867f06ea04140ec47dd803e00fc73f81f28fb307fc3b8899b0a620d8c1ae852b06ce0d5408080ff0092264c0ef845d11a11f56017877113360d8c0e781cb06ce07343af878f006200cc3fc87c9049e1f2c15981f50442265c0ef81f310121a3c08188c28f9707340e5878f03921f94003813d1026044c4c547c9839607243f281cf0ebe00143e44771800e00141b181cf0392072c1b381cd002e004400a89690ee21d7c3f2878f029200cc4c587f9027a08840fa87c9819e1f544034771802200544b4877103fe1f223b8c011002a25a400b8007000a0d8c0e781c906ba0d9c0e687cb029203fc4c5813d054e1dc4429888f044207d406788bb0fab02d44c447cb802a005c3ea47c9802a005c3e487cb0fab0d541b3836306ba264c0e682a713320a5c3d347cb86c6073c1ae80ff00660a9c3b847c986c60d740e687c88f8f0d8c0e5835d06ce0d540e687c7002e00544c9822112d2265c10087f90f931e7c07f82a7111d1f1e298836303960d74295836706aa07344ce8a2512f2004c509822104021fe43cf81010f87117444a45ef886a17ba3dbc2ed05ca07ea3d7c4bb08911ea60c284dd011d1e961db839a8f43009c201837f86fe185a242c271085a0372240c4850a3a12023c8c4bb088d092e28d852708310926124824b02ed1dee2228e3d06e91c1e035825f019e0cfc0fe46ed858207f221ec46d088904a631986d281e70844337812901e610f42a8469b8026084433781e5025209242a8843d01ed19be107800f0fae079c472866583f60cf417280428c4b0ba40fd46118c22101c2048d968c23368c2018d9a89b7136c20e460f86821242306c1df03f1182e12c817685d7084417581fa8c03088c3eb427f801e09fa2f7c277018e03d22f6c44d0671177e27d81790932125c2c445a38a0a06ea2c6c5d70b19161625b871e8af7177c2ee457789ce023a2b8c6cb06e914de0f482ed03c914ce122801312320bb40f4452f8c6a1b92294c00f041e0fda285c50b0079148626f817887ef079418c81e687e70fdc29383f28a2f090c2c08013063607a2283c5070921142e31586d289eb0e941b944af829200fa254c4b708191226235866888b70c840bb4453842e07e2213c407079910361e683d19ca611221d4c6cd06ff1a24743436d867e14240c08419037a10c409d839c86d312f42e943658422154a1afc6330df50d5e0e781cd001e083c029434b839e07241954339861e0dda195c25b019d0b4e16989b700ce2912187ce3d088d0c2e2a18a4285a70b4c12d8a230a7a2932169c1cf0392033a0c1c33909fe060c0dc42af84fa114a156c5110a2a145c2e3832910f50a1625482f302b509ae14280f8847b12a40ab41e188f20e7a0e3c215057e07ea021c043109d05fe0218e6c82f3010c29b417780860db20bac2af06b20ab205fc949110d02a646f87af0202203a04fc1611045013631c828c80931a6c1ba40438a6614a4024817f009205d4026804302ea0124308860f06d20d942a7854d076e239c110404382ee05d44648a6b013e010c4fc80490c22183c294835f0a9a0edc74e80bf046a02a45058e750a1502fe0ba86110c1e153c74e81ff14e6288204fc1750092216c2bb817502f226bc03180bf0c22183c0e383fb07921b74364809e838f012440b839e82f302fc0ba8015002629ac510862502ee0dcc369862111c6076454e829104d505de308860f117102fe0ba85770e0e005405f409789f20ccc73840438086025c087817902ea01242978365121a05644c381490c22183c30687d50aae1f62021c09702f205d4308860f0a6614a446483ef008624c42b48a9a815305e40ba89af0476288204fc8b906e5025e04b809f0152183c306852f0a520d2a054c60f0c1a0d941af80170f95027e0ba860d0a6614bc294836506be2a7446483ef08b629ac383844d124e161c15588d2813b) (q (ReplayFast.packedGroup 6 0x1dac1368033060a06fc29a83670c060ca41a68193008e03a42168326819707240b8815f039e1dac2d080bf037e072c1ae852b0bb215fc1a382d705c60b6c42c888510ae151c441842d0b5606c4065859f0b5a220427885f30e9e18a438e85f18b22105a065c1c90396057c2d581b1039e1dac21683050a6206fc065874b0e3a221c2c18a9f0bba1d0c3a288fb0c5217c424245ab8a460d542d584828aff07240e5857f065220060d885958a460d54248457f82e2057c0e781c90ed614d41b3857f04e20c9a2bfc17102be17640e781c90ed60c142d081bf069a011c39988730afe152c44245878bba221a2bfc17102be07242c388570b42073c3b581bf0bb20c141a680470e6621cc2a48883033a1d1c1ae852b0afe105c2ca810110fd161e0b880ff0b4115fe0b8830502be02fc0e481cb0e3a221c04685dd0b0e15642c188570afe0262399c0350856181e0c980e88bb3072430486071106151c44243278afa220a0b8c1cb02e220ec134c52b06ba10720b8c1c903961fb419385a1060e05c441c82e3092a072c0e480bf0a460d545498269090606c40e481cb0fda13e430281cf0ec606fc3fd883704e210b40ce83310e6617642dd47fb8a6a0d9c2be42698c0a072c0e78763037e14d42cf85b90e6606741348271100220f441b41718b4202fc54981cb039e1d8c0e48813106e155c2ac81711002014c4c28035006620a42a587fa80a7073c29a852b039a20542a583bd1c8a014a40ac1cf06ba0d9c0e6805b00aa087c47848138396073c3b181cd0a8e15143fd805b0066261205fc52306aa124405f480f839e07243b3827110d51e5e0e481cb10da0584410409f8392072c04f478d8392072c0e6878d02c21e5a022c19300891c760af84d5110d16860e481cb039a1e740af879282f7181c17184951cdd02fe295835d083a073c0e481cb0a6a06c405f880f0eee204c2d0826904e205ec41e89108b43072c40e852b06ba107448a84d50622072443484f9066607343de81cf0eee180c0df8815033a1d442fb871d122216844898545120210ac24983308e3b06fc0ce871d039e12143bb4815839221a427c81cd0f7a073c3bb8603037e0b7c17188931226151c488842d0a960374480871b092618a2409c1c9039606c4295835d083a02fc407853506ce15f42b48910817f07240e585cb0b8e02fa407c1c90396171404fc09f10dd202e0e781cb06ba0d9c126806f002a0292214ca01131e0f7c50243af80d20bec25e83af0bd610a2404c21703f601642a982e90479201e087880382ba03f23ffc39b073e0e84233877a8ff324f437a41c1838a070423681228fbb128c0ad47d9827614140dc40a1814215da13ec27d01f1116603285b688af115c22c81788cd301a433447d580ce1f0a3e5c39d08620e7a3e4c319054d1f1e0cd85fb0d4e04340b1828c8f87006c2038e1c8f7f1b941e647a7800e0014740479f889e1e661ba878f8d9e38cc3bc425d801e04ba12ac25d04aa05da1f6c01507d90f163bc83c506ed1de622784468ee300347064769896e18ee2238e490ba10bf619382fd0c7606ba3afc52b0a4612fa3a9c3ad0aa11a3e00380a48d171a2c02f806713451a2e4e2806313110b4e02e82d285970d8c0e48355039a04f4165813e8cd70bd41464651889e0ce22b8c5d70df1093e0e781c901a1081e2a1853b1465077e328828c80930e940244117852e0a32088c5bd0b31040e533866a8093073c0e581cd0ee201243af875302021f0c3bc40e186221772024c0490ee2045c00981cd03961e3c1b1835d0f861efc08282a70f4d012608b800d00261dc4003800503be01244bc8031029227740708103052e28fa081c1cd039204f415986ab147d038600381cd039201243b88117001a25e40a489dd027a00cc002801303be14c42918363039e0d7429a852b0f8e28fc153829710a6223c05881f5019e2232024c005000e045c009800d03be07240e680490066093c07f811112de04fc07081030d1e25cc2a1854112f611e44c140e18392045c009836306ba0384059868a81c300cc13682df01c2190c1b581ef040d044608b8005000e004c00681df049e03fc024803306c607241ae857112e61a3c08181110d151a3e0e781c90d1e0cac4b6468f86c607241ae868e8ae3001400381170026003402480330ae11a3e058868b854e214a2b8c53d12fd0a262de8552849f0014003811700260034024803303be0d8c0e5835d049e25da081c1cf039616dc001872d0da619fc1e78375015a040c11a81da8093077c1b181c903960d741b381cd00921f943fc8221051207d409e881302260a9c0e58809052e276a144c1cb03921f940ef8363039e0d740678807016a26dc127c2a7052e20220efc363039e07240e58367039a25c40a4803313a604f40ef87e50ff208840fa80cf049e201a0efc1cd039225c40a489d3027a00cc1b181cf06ce03fc0ef888f10a608840fa80cf1176093e05a89b283bf0d8c1ae82a6822f1dc41b181cf0392072c1ae836706aa266c3ec81170ed21f943cc884501fe012442981df1325045e00387d9022e04444c581cb039e0a243af8999039a072409e82b3049e0a3c35486d10ee2266c08083748513001c0e681c90fb2045c088898b027a00140e780b3006226244b480cf00b607d44cb853d1351093e3b8899b039615c43e1844f104d) (ReplayFast.packedGroup 6 0x121625c83ca871b0e34241c6870d52118e21881d888c31b3c719843c871b1b4471a838c886307fc42e828a885b14ec6194429842e01621fcc6fb0da60e36222838d06e90f461e88bf686f30de45fa43d18a7a30ca1bcc53b17dd0dae2d7860f0b650d361a68bd886cf1a1c0ec434d8a7a2f921a5c53917f10d1e19886fb0be90cc603485b6865712e448f4329828e00fa193c3a101590c361db839c860f12e40348e1e860b07b414542f3853222a216fc4630a4a118216ec55d03b50b6e2ff868485630f5c2f642ad898600d2138c29904d70bec25d8e3684d31bdc223423d866a0b32113c0670f41082e269830c841301a424440f381e6073c34d40cb885e032a0e0c02b0381077612c81f8837f094c34a40c5801a03120d8c0730695069e039832a834b0cfc3ec40a1863e02820d1c3570cdd067621f826a82f70bcc11e4051894e01420b8c1fb03fa0834105860a82c7002c02a80fb02af0bc40ab40e98642138420e40e1854a078a06ec29703b1032e2188382817f132428d84c6816b0b1c0fe40ad88f20e7204fc2990c3a111204cc1cf039221f43c080b51189025e0118e1c80a700c430d4045839e07341de8054806b07240e58189006a28340e481cb031200d402980450a460d742958355083a02642488097125a172c49d40998a460d544828491012f23cc2e285c7120502362de854c80ff16f42a740538392072c0c48035141a14ac29a83ef03960fd400a81cf00de028c11a81c9031200d4502858113f62804022852306aa27f414b81db0d0e1a0c70c85e70ac6089c50484910ad615b42b483c7117a17242b3404f87a20f2a022ca01140a073c0e583cf08520f5c0568581101627fa01ac0530396011401a8169039e07240b1875b0ff61fbc21682710c1207343c580bf06ba14d4295804f082e1fcc26583070b2a06c41948a930aae1f9c03f848f09261fa43f2837907dd01fe0e481cd03961e2c29881bf0b860cc43a482d705c617cc3f087f10b3e1d2a027c0530396011401a8169039e07240b1875b0ff61fbc21682710c1207343c580bf037e160c13487f309960c1c2ee87450c52123c24584950fd21fac3f88593064e1f7c0d882db055900d60e781c90a6a0d9c01a8767009e10b42be886a809f14d41b3857d008a1e340278797092a06fc0e481cb006a1f8c266817100fe06c427686290e36073c3b3886b0ad2121203fc0450f1a013c3cb81c9039600d43f184cd0a4606fc1aa80530906167c0bd4053896a0112027c171039200d402281cb00a601fc02784eb09da219c19381b080ff072401a81cb008a1e34247848b09262194433885f064e06c403f8545101e07244358053039e1d9c29185350a96210c01980e9008e1c6c06e856f10c60e5c209407f8392073c3b381cb0fc614d4295807700fe0b7443040538392073c3b3842d085621ac2a2885e809f01140e481cb006a1f8c26681cf0ece1e340df86290a321d14316804f10d6151c2a2884310be09b4399404f808a07240e580350fc613340e787670f1a02fc1ae852b0af209c40278583082e027c04685570ab2218404c805310ca025c07f8850812f07240e7876706c60d7404b807701d200cc15881dd1085025e1ae85350a560d9c12683f903ba0de42a840538392072c08087e2809f07240e587e306ba14ac070886f082e163c0808864806b14ac1ae841d039e072c02281610eba1fec40f842d04e207242ca81b10c06013c277878d017e06fc04f84cb152615642ab87fd103600d43cb82e3092a0cc431485db0e6216ea01ac1cf03961d740298985006a00cc40c854b0fed013e0e581c906662002022c04f0a6a0d9c022857d122101160e6804f0f7a025c4898171039620740e78777039221a40df835d0a56011420e8948808b09c417183110196069c0d2834d008e0112065c31109aa10b4138849505c60cc428c81a30c5a011204bc171009e07343de81cb103a073c3bb81c910d202fc2988363037e0d74295834701960b7c16b82db112623b446785470b5624440d8842d09f2067420b85730a9625242cf890109aa124c04b419d839a1ef40e5881d039221a40df85830b2616444878949099e123c2bd4171817e259a065c04f09e20d1c06581cd0f7a072c40e81cf0eee072443480bf037e0d742958367069a39a44ec8047033a3a7c1b58901060a224c0198101121e05c420b89490a8a1354046820912220744216855901d2229c03b824c860b013c278834701960c12278c1c910d2072c199832d036216ac47643478396013c40e81c910d20d7429583090622233c2f88948860b07343de81cb103a073c3bb81bf069a06742a58900833b011c39941718b06163c4a484d50bb9032e0e7877704da09c444985471221013e05f81cf039206fc0e585a102e2057c182876b009e143428a8511091e122c249849510fe2204439888501960c9c0d8834709e206741368271108e152444144f183920b7c2a58846868f14c41b181c90ea21d1c2f9859f0ae6160c2c78586864f148c1aa85a90905032e0e481cb06460ca442c85ab0361013e0e4817102be073c3b583050b420d8c0df81cb06ba032c423803304da0b7c19381b10ff6220c304842d068e0c8c42c85ab110a064c07480ff0c86215c732836b0b76013c2c18712868f0b7c1368033069a011c30343278b420b7c0e781c902be))) (q (ReplayFast.packedGroup 6 0x343467e882104ca18cc12585391a5e14a43d08af108ba05240858291053607cc6964561889e043c090800708b60f5c33e86cb0d9a1b3c2f186891c66110c25b864508ce341c1ce8697074207fc257852915f1116e0048a171a1a33f4410825b0d2e066431c82b305ce14e434c828f051634bc69682f50522084c2de82c30466116c2cc432785f60a3a09bc397026d0bf629c8d2e84cb113c3ff412998e603ec66240878252193404341f38b7a166a090c12103e6113c13283d70cfa1b3436786891c66110c25b82fd01f60c9629e8cf085fb19f4366868907ae113c3678e33088612dc29e8c9484cb14f464480fb19c107ce227859502ba14f407e8dfd0f221bc42a086c91bf60c9c1ba412190ca201c43683d70052113c33e88150d961b3436986cf1cc61a3434485e70c7238cc22184b7095a12c429e8db7089e00a400382b510e6134c1478291052a0a4c0f381e905fa07fc11a812103e6159c2b18561038a0c942ee826510e121d6148810a90db14f44368da310e70ad4437c8210c721a62436c53d1b46150429e844f0ffe001c15a88210c5618e4145829103ce07a40ff827b1bf2043c6fd872710be023459983a1095d21ae12281e890d316f42d74867878a0dc2432c53d10c734ac33e86cf1c661de425b8d3e90c314f4695443f876e085c0fc855100ae10fc1a1485f843e0edc1fb857e81d316f40f4859b01d2166242dc3b10af921660bb825510af0c04119485385fe091c1194529876e20221fbc17b0aa509d6108866503f6079c0f283f706aa14d41b182ab107a01fc166420f8a52229410788e503f6079c13a833d0f6e05da428c5411961163614d858c909f14f429c8cb4823705bc08d828e8ccb1f5c10881e70cca0792021c7b70085213629c8d748f7f16cc2d787bf073d12be00e84ae893b101c74340c5893a0312066c01b08b1014602880b5019a078428481ba9097176c68f4595897201a41eb8594819b078402880cd016921263108820868b0d142834051858e11e402880ac82870bd4147405183f601440a14847804a1162422c2b50d55210e18982aa8ecb0ad43b24837829220dc394483b8c4218e424548398292042a41bc5fb02151046208840f02f120be23a8411073d127624e8156905b1a1c06e465b87ae196a399c733051d0f163688e35078920a63f186c282c7058c02b45958b2a0dda2b4c4b90ad1209e25c80690b6e15a637d86e50bea119c2b447f989721fe43bc48259b5614f46a5481f903e34ca411c5b71043113c3f2481f8a7a33fa40ec061169d206e69588198a7a33f2221c443078d205e29e8ce0902b019c35e4813803a2ae2043c3e30326021c1bb480f87c6017c3a0480b8a7a2e82400c0290e811ff61eb83708fd70f5c3f547fb8a7a33da3fbcd490a7a368a3fac53d1b351fce0b7811f051d1fc62fe816e8fdf0edc33647eb890a19b436e873587421cd232dc0670cb5134e32283770da618cc31c84d28fd3068472f47e799ae14f465547e58df61b4c2c747e3889e16423f0c53d19411f7e29c8ca48fb3008c22c47c78b661efe1a085068f7b0f8c2f247a1876611cc1ce45e5847617921dac47307691e5e03484b91c2d121603484848f2b1144223475987ae1d623c6c3df1c2218c41e5478b80d2100c37b87be8f0331b407d8cbc8eef31a407d8cb88ed7313407d8c988ecf314407d8c9c8ebb38d436146a58d4a0a3a083c1c3038a041a3adce3509051d6603484b91caa1d46226893e82530f8c0948e268e5b14ec6fc45198e5a16dc28c474f8a763282380c44d071d0e2e36986e507ae0f241c58372810f1c04043474b8a1206e23a4c53b1b211d1e14f8dac8d4716dc1fc43938c961a8a1c7c393071e1dea3a2ce2305191d0e228843c8e7b0a64241463d889e0fe2060c63d01811cce0b786230d51123e1d0848e8e63186c361471d8a76332a38dc53b19d91c4e2a18d008cdf0084337456b8ad61112361c29709051a9636186a48def009c22c469d8df61de234dc2bf03f91a560a3810a8d0b330407d8c708d07096c05a467198aa03ec650466f80562b42330c5430c8714ec6ad41658de638bc7318165024d18b616381fa8c5314ec649461d8a76304a307c21710b9182e691853d19f5181e14d810a8c0718e439e45f38bae237a2f8c7c70df6111a2edc4b900d20f5c2ca867c8bb3198447145cb874a24722e4c44f06e9171e015846d068d17161d2844d08c116ee1d2844f08c311841ba415781d6001c0ab45ab897201a41344157818a055c02b45a98a36149c209412982520dda2d0c02b0dee10f22cac8250d99139e28d852508f9029e05180a709ce39d22c8c6d11c6a163e3fa83748b0f119c18640ef81de10622bfc007076e01622bdc1cb039e028a286c31b063214341ad831b063203dc05145798c96042a2b7c21302ed15b625b85708ad7119c2d945698ce2247a2acc7590519151e29d8bd08a8b0e9439645198dca0e2c1e4451586a60d8410988fe8a230d142d8450d815610e405144f1866a05da277c1fd0d3a07e2276c21703f50cde19a8336876b0ed41ce4337866e07f2269c28b0232042a267c11f02321e52266c1550f55132e13b80f684c730cc29c8c3883b30764131868489932ffc261c53b180912d61a28490892717a42d844638c4218e4231448f842e2222245c29908c512260a4829f0215) (q (ReplayFast.packedGroup 6 0x1fcc09681490fb6019c0318c2f175a0914299891903d2054c10c87b110b20a9416f481b856e14a40418087089e35f415c846f088a1bcc0968e63160619ce00e8149024915fe1ec8b78856f14a404182b7010e37dc2a08d6e856f113c2948083010e001c2bf867309721c642d5877907b2007c37d86390fe60adc14881e9048a04b455747f3810e04b459d4673810614a42bf80870a82195667480fb192115fe32a80871afa35fc6bc82fb0afd195632a85390fe1195665a80fb18c915fe25c8579875e19cc170412d90be0c3410f812d0afd14a600382650cca14d429181b10831133610881e4855333a43fc8df6846f0a5c23141558caa0a2a041c2a90af213340aa881b089e0a5c41084d30c6618841e7810d03b6020c11b435f852e0a2c31c882082ab13342bc844f0552043c1b7800710521e84294815515e205241af82df02ea34b414d87aa8dfb38d43bc44cd8af2113c04387f3099a214441086330c42207c14b80dd021607fc0a3857e899b1e8422782a9010e0dbc0a4835f05be05d426682970df91fce22782a9010e20a469c84b70ef21fcc3788af30c960524085835f0dfb0a6c69a44cd821e00bc0a484cc86bf1e84227836f0b7a08e43df829108ce042c1af84448af30aa4087868d0af221c4043885f160515e6154868d010e15e437e8df28af30aa40a4868d10da021c031857910e3021c132853d10e6116c7004579889e001c6bf8b79096e09143bc81e90de20a442bc486d821e1f6c42f808716062cf459880290b1d219e1c9810a90a32c0c29e8b388fb7113c00381490fb61ca40ff85fb10ea079a3edc01d0e52000c719862f088a1f6c257471989721c6424247f3800e10fa3b2c0290ec91dbe70d84848dfb14f46b7467b803a1dbc0cd8e830cc61a9c3f9437187b20dc22c7c4b70ac716dc74186e50cf511c6226858e8463119c11842c58dfa11c2138c44d04e10aa62b1885103c20b141fd87990552219614b844f04d50aa63fc82a8858b21440f0884f08f2158c162879890a3158c40187988fd716f43df4799810e0a5c41086210c72118c06e828b03da317c07d8cae8ac7158c3f580ad03c203ec3cc83fb10a11e661d0808719d6337c22784b70f31214604387f90a7a37ca3f5c563010e14f4647456390ca21442b18479058a0782283c01b16110b161fd87eb0b7a16cc2d782c50a0d219642788519006158a156c3550a560d7418182ac909f03ec028484d896e1f523ffc9f7000e199462b47eb889e1fe46bb8d730e3f0a6c135470f84ca12dc1fd871e8ac7021c2b180fb00a232ba2b1c00718a609d462f41078502069a043c1070e1e021c3fb4107810e041c0ae856300a21c3c3c7cda30f0314e46d3470f8fd6041a35cc5b10b660964315c5030921158e401810688370b1c07e42d785ae14f42a08dfa85af21346b840878836021c08382970fd6113c1358d77055314f46fe42a1909e2144677429d8a72354211cc5bd03e61664270845c83a70a5c34b819903fe0acc0ec4107820e08e414e87f71042113c04383d70cb61ae4322886706e212b4233870f0002018c1ce83a103a60c3457d853d16250a7613281070472113c0878087000e0dbc14e8da30a72369c21f87a102aa116c16f81d1161e36940ba8149053e1eaa14ec821089e021c1eb865b0f1e1ae4322886706e212b4233870f0002018c1ce83a103a6001c21f8b1683a718cc3158149095e042c084803b03a60a7415485628473113c04382970836134c1e783e307ae208411bc297000e002431986210c7204340ed828b032208d415a80ab16ed041e08387810f1e04a2083c8210836021c14b844f0c66188431c810d020e042c06e81db05160a3416b8239047608dc0f683230fe214e415d86b50d5e0a84112851303291fc663080fb1961106e4148086823b04740b741a188360662090c06500460684090819a8f8f14f4703478f896e1ae2366c29108c51b2e25d82fb00ca008c0d087f103351ae61eb86b907f60f1c36e86e10d9238cc1b987db08911ae61cd839f0742119c35c837288b704e42de839708871f1c2d741398b7a02342a982830e4d048632b8126810f116c04380070cca1f5c10885350a4614c40d8834303f6153c20c839f027216b423f40878242116c04383d708861b2c33e82650d9a0fec34483c7096e1d9e63380fb196d1b2e090845b0fd6021e3658007010e199413a80fb1401021e003844f010e1994108891913451b2e221800718ba113c07d8cad1a92021c5bb82451aee07a4148826a810f001c03080868c9b28243324561800e2a1c332420f86ae083a221c44f0ac219341eb867d0d9a1b3c3448e33088612dc3468d848c9b1a346b88561889e043c2b083d70cfa1b2c36985e30c6619141b8846700c60e741d085dd0c991a3608785dc8c9b113c087800710be193414884d30216052457d464d83ce07a40ff8245095e2a9a2b0c10f0ac2177600382748ac30994227810f000e3524410862b0c6614e46ba885f1602052408582910536079c6b981ff043216f425787271171116e4318561089e116c1eb867d0b2a1b3436786891c66110c25b859b98ae03ec653445b8ac20484003876719fa116c4108be108b2006c21f8af08acf19f425b878e8ac3113c09085610ace0f5c33e86cd0d9e1a247198443096e0dc40338be88acf113c087800706de) (ReplayFast.packedGroup 6 0x2cac10b81fb0566032414786a90c46047430d43f780d2108c1f38183897201a41fb844b03e60a442498d6d05f6060a249c02910890fde0e283f686d716f4249844b03e6214418e841d0a36139c1b544938b2a07146f34423889a09c41fbc5ab005235b21f3cdef0fb635a21c7c21f001e079a09cc7a5076e04e21bdc29705150ade29e8b6a838b16f417d84bb0f2209ac37a86fb05221ce431c8111051e175415984930b9d0686030876482f705ec6fe817b09760bec15b81a1089611340c18df883430bec3c881c50df6309c31c81a0856f0bec25d8d71056a0a3c37e86a8838b0bec25d80650fd105ee227817a830707cc42882910baa0a3430185d082f705ec0c184671bbe0c3459b853d1aee0adc0e28c2a830705ec22286fb0fb230ac0c181c584b6074c3eb8d30830705ec29e8d7682f7043c1b784bb05f61e44135863b0dea1bec14885d50e7218e42e9828f0bd20acc08882df038a119c08c811f0b6a05ec3e787bb03061e6a0e2c26b052212ec17d863b0baa044429e829b10ca34b46b98211038908de69481a3165d083e29e8d06838b217406441c185f6046a0b4cc8501f633620b2c46b0ef505363ad87788253377429c8dd8824f14ec6f940878cae05a4093407b805611b40b28448808f011c03d814d010e0704094859b000e150c3b387ff01f628343324129810e011c03d814d0382113c094854307f208dc3b341c199ba03ec643414d80f6053404382bb1b4105360a6810f00f6001c2a1844f0b7610f43788e350d920dd41d081c1038a083c4048af8841f083c4c28664838b341c584821f07ee01620e0c54300f61b0c139414d810e01ec003814d1a5237b453d853d0cca35b20a6c08700f6011c2278a7d052e134c0718d6d0d86187c3688e35021604341ba8779088a053408c842309d60e3a03dc087008e01ec0e081c505f314ec34241c5997603ec63541c3838607120e0c1c100f6011c1f384b30a760be41bd44b38a8607021f3c1c10c7a01ec02382370a860f8629d87f0838b071408441c180f6113c02380870382082c17b437b8ce217743f842f981f6001c658864d0ce10bde63f80fb19a509d662d80fb1955070664080fb19a9052e64180fb19ad01ee0a5853b00f6113c6d5820b1b45052e03d844f010e36641058d9680f701ec2a1814b0381094624b85b28383113c087800703820944105853b04ea35c2128c0070a7609d46bc41c1838214ec43141c18a7634ca0a5c44f0a8610f43798e6303821bec31c86f10d9219fc3258007052e08dc06e85bb06ea0a340ed810b03fe099c1d082f705f2051c0a5837b00b225d203dc07b04a20f8212fc2c304be07f21f0c10f089e021c1f0820b1ac61a3468f43e1810e001c6b282751a4109460f5844f010e02ac411820b896e0942055c53d1bc101ee023807b089e0a5c26983cf010e001c00483e707c20f5c1f18d630d86187c71a810b021a1de4222814d023206442598659041608d405589a087cf021c6b286c31bae12dc37e407b889e0a5c26983cf008e021c0038009056a00a414586590d5208d430f86d11c6a186c085810d06ea1de403d814d0322108c25980ab1342082a1d1c53f0a7636d21c7c20b0cb10a4e21b8292865f07f4187c5b10b66140c25a42958aa60a4e141857c84a30c3c3b6404785260944023844f052a18f411b832f071e16aa197c5611a610aee29d8db6852b011c6d485db1b610a4e128804704e6150c12842738a763612128c047010e379c22785951bbd038e29e8dec808f038c023884b04a2011c42584bb010e1de437d86f7099214fc29d825b1b6a02d4638425188da00ac3d786fb0662081629d8da281c7011c42585430a763532023c86510e2212c40382fb0976113c3bc826b0de61bd437886fb05260a5433187390d9218e437b8e3b0ba60a3c19782fb097618ec302853f06ea0ddc15d853b071e0e941d184d10d6a1acc35786130b56011c37586930c2a1d3407183e7040a09442fb855d0aae143c139822490e3150c425486d8a7635c242fc53b1b0121462de859686070cd418146c78d8e20ec6b5484b89761de437886c9089e021c00388510eda365c536882310ca19944254851810e001c53888511bc2199429e8d6490a336644328d20909f14e46cf483b8a7a15046f5482599ba159c66a48239bb214f46b147df984614ec61a4799842e1a5a3a3c4bb1bbd10fe3ef8ca084cb019c02f8b86810f099404180871b5e021c29c8daa86bf019c41142658106021c4128083010e213c63781eb000e113c1af843f16220994410814908b618cc3a3810a8e1f113438740f7850203da212c50308490a7614e8d4c8db712dc3bc435f800e29246a586651a1d0aa6011812d80ce186a041c083025a1b6c15482b506be19562a0879885531b6c0418541010e19540ae808704ca0fec154481f852e20843108639060b0c1406e47db85f61d923ccc53d1a791b6e0968083010e1f6c3cc86db052e208431c828b057235f236dc6db1a091e663ed8083103e021c13283fb1ade35e43cc8d7d075e35fa40fc7db025a021c67f481b8a7236123edc087010604b441487db1a6d1fce29c8c368fb714e469947b1889a20ec3f245299cba38ea15bc01b08b21f92096c083010e206c2a08df7056e206c2a082b50a52020c08782cf021e03f42278083010e0dbc0038009151e))))) (q (q (q (ReplayFast.packedGroup 6 0x27da018c031009226c429185350832148c29584bf006a08b404c4031809200c44f781cf039201cc02980d113da14e422d89f280a701240e781c9034e0dfa018c58306ba00c41b182aa8063022401885830a6214d4295805300ee119405483f103960734469841f105502a6024803113ba014c1ec89e481130124018845513b9014e024898b00a6274c14f80490062160c298852b08ca072c1ae81cd13ee105c05485d713d1014e0e581cf0b0100c602485830a6214ac228845f00a6022401881aa829f0e842c44031815e114402481cf0396006c06d898b002a00c418589d10006399c33f82351cfa16044e94089839e072c0e687730ec203fc3aa40538092014c4ed403182ba012429181cf0a5607344f284c1097216ac3c180310f9d014e02489b10a56160c298845f08a2073c0e481cb039a0a6c40688550ee61eac0af89d100e202244e9814f00a60b6c01981ab8dc625ba0a7c0490392072c3af8079006a061c4c582f5000e15ec11a81de81130124228852b0b0614c422f81cd05361eac0e5880d02be073c3b981c910aa079c2c4854b11ba014c03c85811315014e24a82e30536114402986fb0c7216dc34c828d00620c8c0a780890355014e24a82e3088a111c27584ab035a00d433b82f50cba0a340a780530d510dfe2fb89d6861701244d8806713c90b2e14c81d88327018c32040b3889e1dea024c4c5039e072c52280b3133201bc0c989b700ce0b2c52180270806012405283cf06fd01264cc800d002a25dc0248a3e859713145228193136e019c059899900de07240e682cb027e002c2f78467001a27f44bb84b90c290b2e2628193136e073c0598999148a073407d80b9008e27f41e78a3f026210c44bb4193898a02cc4cc806f0a46073c0e4852b034e033c12782cb000e03ec2bd84c10c2502ce2628a450a46073c0e481cb0a560734031830b01f627f426081930972011c01a87630fda1e4c51f82f50d2600c40598977136e04c4127430b898a0c2c4fe85f580ea17ba185c30b0a4614ac0ae84c08617131452281cf0392073434689fd0616288c0d3813f136e119c2fa86f50d122934209c4070655093e291853500e6104c127430b898a07ac18546af889e1d02301c1c90396180a022c01100891a9625b89ac86170b2c1854693833617f471d468f89563a0a024c5310a6a0e241df80488d1b07240e58075030d1a1614b89b282873a0c30d84ab0d52050c01a467b895600d2309c2230069131626280fb055913160e481cd027a04fc233861305660ab40e481cb030a13140c3466388321b9a32bc3ad070919363af80348c2b006c7414161875a16220afc1c90396203442a816102be38da309c075055b148c1564605875a02b2301c071030d0f061e08e828bef150c4f040b9839e072c004868e8133073c0e480b9013117be29181c9039614ac25f81868863006c18341d5886207522f4c46d1d05177629181cf039214d420980d08a8b00842a245db9c6a386446345b98d6e16e22e9c4df08bd11fe280847e8ba3192c41c45cf8bde016a2e6c28101f1166e5f88bf508022fba22ec38308b915be2b0874719a5158625c84b719b90c7e18f82328abb01bc122823289e30b94278455788a20a6c43386988a43114438f42db91c60b6c2c5450f87721542269c4d3097212ec6e544d399a212dc66444d189a2329c25b8c9c89a312ec730436d86da14240dd81fc83cf005c0f344c99ade355c1f18b76896b113c2288d5c8967033c3a580d289370acc46b4493896e1732211c44d0ef50fde280841887630e141c184970a410dae1d888330a990d1e11d81da866301c442c42b9800e23aa157c543107506c60368852826300440984183852e07620bdc297092504861db8552823b10ec41e40878a7637ea03dc11d00f6021c2dd812082d7019461341678d2e06c412f82150add04862e3846d166e1b2c06489171585021e08e85c700f611b410b84ed0d2e0acc09080c9185501ee08e807b0b8e21b203dc02b08da0ad4043807b02d6059c3524087856a00ac236819b1d06021c3b2411d830611bc15c80c9024205ec08e810f008e0abc3f942378f4a0c341db82170a02154c24d847e83070474087817b046e011c1578331030601943658dff168a12e43e18e08830730a40c18c3a86630c34276846705660daa157c69704b606640398211042a002c166834f066e0cfc11982af019d08de0bd823708de0ae409080c906620d1c6ef433188de0ae4064801d184a1e64597423782f6047411b8ddd06621b943cb8de4846f008c00e8c230f322cb20bdc11d02f608da0d0c5391ae105ee0bd846f057203242a0881a82f705ec6c481831ae905ee023802907ee068417d817b1bfd06863b281a100ba01a45d487751a5d0fde43283e78a7a38221b5c0c9024230ea193c639064d08de08e86c6838316f410b81f900fe154c21d834282f7113c2d5411d823a07040bd41c584221a5a0e0c1830cda15a41d083b706621dbc00e83d71679060e25c806905f615a431a86390237046c198411d82f60dac0c184b900d2070408e844f038a16ac00e8236838312e4034844d0ea216ac37a86fb003a198c31c81c1046d060e25c806903060f9c22687510b561bd437d80290cc618e40e08d6c86d705ec03484b907ee108c08e810f06d5108e13887591bcd04766f782fb0cf6) (q (ReplayFast.packedGroup 6 0x139420e4393802e047a1b1c51f0a5a11f21aec00509fa13fc06b42218b7a02342a9828304410cee2d985b1067618aa1adc451053e1be21abc0610d25046e17d8069097a0f3437086e50bfa1a9c08d4355821a0644335818c86930e1404684370201050e1ce814307350c561ce847f0735023e0f3818b062a023a143c435050d0d1629d8b1286672ad455e807b156d0cc6035873e862314ec6134057842e015a185c067084d030602f801b01b603042ce4303833e119c0a242e9872a11041e6412b862604aa171c4a50ae50b6e2a9885b0a9d0946008830d0dc60d243d2849709be1404065809c81eb16942c540c38b7a07cc270859881171284128408985160e4c41c405783f20ef400886e30102022402b84390016030c04580f4829f005c32381e5052207fc41c84af0896053a169c18f030e0c542bb42ad87c613d2143c0c7099509f620383d91d0d09de02c883f0b1106ee16380b503760512067c0cf049e035a137c3e30476241a130c06103350956189830284a71354188819481eb09dc07a4097880e019c04b41e78f4e037a03ec43900f900c600b81f903f6079c0f2833d0061093e21a85cc84930d6c1a78261046509066c082991a9908ae0d9813c8447316c2358c64840f18241378224839f14f46c841cd852e36920e5c297171907261db80ac835b338c25b8cf2835313f41cf4179858e11e41cf839d03fa07ec2a583450b6905de1208253046505c61dc8382828714041c1842f026104fe1db80568087019c20184a8806300c4021413180620ec2095c03109e1047e0188664823300c4198411380621042080c03108ad03fe018817081e700c412440b980620952054c03101e5029601885de813b00c40bc409b806205da027c4b7009d0226276842902560ba441f407d813609f2024c00d1cd501160d981a9006b04fc174815a8063040415680890396073c03e806d002a02941e780ff0b6e1b9405480890396073c03e82ad00da00540518245006200d402282b500920a5c508404581fe040430d86a90062050c147846d05ea19ec0224049855a02240e581cf00fa01b400a80a3014a0f3c0e482b3050e012402284ab03fa088c0c44035855a02240e581cf00fa01b400a80a301fe040430d86a906c609143e4803103920734355828d099e0bd401a40498712148c024853108fa00c4236802b01fe16dc372861b0d5207240e581cd015216840a1828d020a0272054c0ff015100d6347803480fb01f429a852b07e902a60548a4480fb00c405c807d008902e605c86a5134502e615680b90232011425586030226093a08cc1cf039202e40d38206817303fc01880b90232047c4e284b71399046605c82ad01fe022401881cf0392072c0e681190c36167435485e3035a0114255818905ea12dc52a8a7b02621d94147898514760acc06d814901cd06b615680ff0b6e1b5c03a85ef000e0224018840307060e842368394823f3a0c2368044823302e415680ff006207240e58119008a12ac0c482f5148a186c3548765051e28b4159822d03f9046605c82ad00ea03fc04480310392072c2db86fb023212ac0c3800705b60e1a08cc03100fb11b403e41158b6e1b5c1ca40b9811200c40e781cd005602e207fc2ad0392072c02e875f030e001c0c481cf01fe08ac05140ff8d1603fc02e85dc81ff0ab40e481cb00ba1d7c0c380070312073c29a852b01fe033c11180a307ea044e00380890a6214ac1d6845d0cad03fe04485230a6a198a022c07d0ebe07240e5803505ea022401881cf039a01140988113022a03fc3f641138ebe044c0e4804906c6073c1aa81cd0f6a0b240d381ac822700c40e481cd023e04643ce4045808a017453680670bba26fa022c0450b6e01f408986fb14da1b94171800705a50b8e2fa82ac85a7393c0448703070d06b623385230a6a24e2089c6c50111011603e846701121b0402241018112073c0e681ad0262011205cc023017204c44df40e78d6200e205bc3ad070101f6156815d011201242988523039e07240e5852b06aa073425f803505ea0c2c23e81010f3a1e4c3ab80b7015e01c430180d1019e001c1cb822309221f0473387a30fa610ac1c2807d066613e4073844b134626b426a8768816f04040e68089039e01242918531061611f4098852b097e0d8c0e580b9016e3a0c02e868b05a600542c0857b0f921a143d640b7839e07343ab81c90f3a148c29a80b708321f32080c1cd0112073c02485230a620c2c23e81310a5612fc01a82f5006207240e5814901fe25dc3f681131c5d03fe018814901fe0404171430b8a4614ac25f803505ea00c402483630392072c1ae8355039a1f444408835022623d4164814901fe040447082e306ae0a9a022c089008a0c2a1bfc40107c90c2e018802b003a25ea171ce3712ed0b6e225843c83bf12dc32841ad8062073c0e48029003a02e40d38972817302e401840898a6a14ac1f78088835716dc34e415f801e123205cc01d004625b2044c2ad01121d7c03a81c90396011c0c340a994aa026625b83ca81130ab403a8031147e29740448a250132193417a8764813307240e5875f00c6061c05c899a811329a452e8523039e072429a81a708322984044853b14b102260e781c9034e26e42038067073e119c254407788961c82018c04900622792029c0270c3500c60248031096e) (ReplayFast.packedGroup 6 0x5461de8150861f09441d6822085e70bcc18743678b7a110a192c7a508720c32179c2a100621f84265832505e6150c66c844d04163352179c0310a7a0d9c676844d1cf61bec31c8cc105e6310a265c4610b7a04e422183250a7a339c6608ae51886082c26584b086cf11e41868ced15ca330410083668887078423c84428843113421044a383de07c40ec41ed9c2607b435544618a8614f466b430f8a7a332a08ac027022909e6002814282830f643a040b1827a168c0a04031894602c410884a3016200c405884a319920c3c13c8ce308c2334c0d1821115c618b42e28c4088c3332413c8ce30162128c40282b310de32f213cccc9061e02c413c846119a509e6251830f04f202c2194c14103fe0ca2230c4a303462b8c1d28211089e18b42308c4084f3084403f40b1993a09e418784cf19c602c4251805715c61b040bc846718820a7c385845109ab174437844cf84f2128c18780b1091716f4360848b06d6071c23a821309220404091448b8dce07e43bf875284f33274664830f04f2338c24580b084f302c46648279094616f40e38cbd00fe084c24881230896164441644918586026c28881fc84f302c425181ff00ff07e403f85bd04f20b6a245c4a308561a1c354848b19790d9e22682990b220d9a0a8c01100b205441c140cb800e0e74065847502610d4614c84b0844316f4110855306a20b9c08184910b61132e148844b03e513163d0823882cb0e940b243418b7a0d0443442a782460a9c0f940b18162334a260c01702850c3e1878ce48963080415a81d8868316cc1a0821d0591128e40b8cac861f14e467041f58b7a0dac23b846b19320e8424f821303ea07f4161812308960dd43678e33088a119c3f541f58b7a07d4187449f83f20d0c03f40558946127c02a42d185a2026a257c51d02b512b63d4818e894b14ec582440b8816355a08ac06708060452250c3cf08960f2c7298e7a89331b04373843988ce0fec254404f896e0f5c02783cb08ce1b7439a839c828b0bec1464035806a051204ac2810872025402080f8892f0ad404444958c8e14dc421448d85f60a52141c2830a921c9c1cd447f87d6226a22fc5270a5a117c23ec3ab070210bc374446588ea119223bc3ad08d50e16003838482ab19cc14b815488e7112436f867288b330fc0118bca849b0cf419a8353069e09341194441854a026a210c7010d450e0e1c285d30705105e6868c9d00f63142205c4b71ac10ffe0348067168d0ff61fe85410a7a2ec21fecb7f0a722dea191c53f16a506a623b81a882cb11340b242d98b160c8c16c85b887eb100c1d282e88673113c25c8338878f091c0378248878701c406b43bf8e5608542e085b30206154c1d3c49908f90cb61a9832c872b0bc40a9434980ca006c22c85f0865b0a04259431d896e11442b8426784ce238a178c2f10c490c2625c84bb1b5105ae034816a809b15a417d804c85ab019c00d8730852b0a5c3a280dc852714f463c42878bb21e5213bc539182d09b6233870a84cf1a1c71a870a84a714f468c4229879e1c62112c2c301fd081e29c8d1a8407154c149854c83f70f5c3b6837308960e8422041c387e60fd426f8708835f16f403f855308760efa065c0cb0dd10656008827682ef0e9420b404581f60112092c06f02ed048e2de8597063a07ca081c5b30a0616c2073c09b01e608644a340e5800e050a068c383069202342de851f052902ee29d8cc0816314ec67040a380d201f629d8cb080730084379846d1cc600e40cf8149024500e603e80bb00721bcc23680b10742028a058c02108e1028e003838508960524378864b10721bcc731802108da049437d85b702460acc29d80210bc6039c00480d9016203441c98c05052e2f9201cc0bb00fa008437d85b70de61b5423686f10cfe192c73185e3005e001c00483fb072a0e8429d83850896052408481250246064415981fb03fa07fc1438039016201e407280a3046a075c2c0819917c9039623980dd171502ee03e846d008e14ec37980210de219fc73180070292049415981fb03fe047c68c80dd1b2101f603e80470cc101f601086f30daa11b4003807d072a0e8429d8543070a0e0c22583cf1ae21bec2db86f50d12018c0348067078e12b425886f10c961bcc7318149021220e4092812306120cb40d78103032901f601086fb0b6e11b43798e630bc60fec29d80bb00c601a41e1806707fa0ffc2a18149024a048c19681af0cea19e45338e4d0c4e01f41d084af007609b4072407d82921bc4325800700120e141c1844b021220e40e182d50612094c0ca8513044a01f40688bf480fb0524378864b0dea179c37985e3005e036403e8039029e099c10182070aca33fa05dc53b00421bec2db846d021e1bcc73185e300420524092812309ee02ec114840b074e108401d4229865a1bbc1148803035d11ce1c98b6a88e305242f18e63095e1aec092446f87be018c25b8e1e88d70a542a6445d85361172232c4730139117614b8d3a8447088c237846d1ad5115e658853b19550b1616285c2888321442af808c85d316dc36b86e505d20fe2218c4b90fa90b0e16182bf0135072e14d81ca88571b4471a8470885312ec2948790884f316c29d8c60883f0f642f644178042142c27a44118106002a0a1c3ad02850fc611d83df0d210ec6228844f18f5072e0e58b6c872f))) (q (ReplayFast.packedGroup 6 0x31f2077c049001a01b427983b5061a0edc3d2847502c6055c07743259a3a142c192427183b209be137808309f205b4024830d08ce1464322416d80c205b2137c4f900c232a413783b51ac20c341db87a508ce11e41fd84a900ce018c5f68b7302ae0122137c4f909d108de1ec823682430c3427685ad024108de03186fe83930f6437f416d84fe013a030c2510fde018409cc4f90fed01863f7823700c207241868479027201ec64682711915018611b816d0fde020c272830d08ce15046ff8ba90976032403081f11d0508de0b687ef04de372c11b82b50b0e0322137c7ef06fa05b63f7815d0a3e020c03d84e504de105c0b6805116ee35dc0d1c44f05f610a20b6c26f0fde05b40d18e5684df147c03d87ef0a4613e40e8808309ca31745bb80ad0742140c1378d6e8a471fbc09982d68a3f1fbc27c8d56882f31740d18c50839309fc3f7815d0392105a099c04b026508de0e48c7682db09fc67e413f81360964376404b861a0edc3d2804b09d904160b68105028904ce18683b70f4a08dc276821708a604cc09f85ce877f01a41df45198e5e15fa02dc20101b9012e10b84530096016a289c06307f90936039825b03321cdc12682cc8a1f004c435450b96ca018c68b4503852e33f225ec29709790da62f5836885e30b340db818e80b7031c02d4293852631620acc2f102b10b8e171854e89ef0a5c03282fb0ab1045e17d811688ff14e461443ab875611fa21bc437164113d629e8ae8897b0a6c68144378a722c7a1f2c53d1a7d0efe17d84bd0e650ea60318b4885cf0f5c1734373817a0f92173c3a906e5070e21b81c285a30b9c16842bf857e0efa187c48b061d0ffe03183fe88e3007423844f1825a1b0a275c5391abd09de13b8c1289d3357c29c8d5a89c7008c40944e18e1a2b4a26fc4df157a008c56844df803600745dc440f881e1ba202ac00700a9132e2258694898f101424382c480ab01540ab445988b236420f3c5430fe9023e72081e709c6023a248c1eb0a86208a230cb9316ae07245cc44598a72364a1f1c3e31be5110e1008266878b0ef400880d0860b017c5ce42cb859607be0f881ef03050b2e227829705960f1434386a9060910fe5588251174110e629e85431b8110d670a83768867150429e8db4884b14f46e94229810208a437143878a7a37121bec5411b910db625c878a827f00343d2830d027e14040774351802a050a183c5ab08960e1c1e78306865f0eb43364229889608a2165c29703d90a86034806510390a16023876a81d703ec71f405581d601520ecc53d0a82374a0dcc01f158106b629e8dc0827b00a463a40d7803e2c62046c0631c39013e06b82a1009e04f40d281ad00ae00c40468285037213d4197408d8d2e06640ff82b309d6023416581d905321c6a197c4b70a762b9462180210bd10b2e1658cd8811b01cc12d825f0966059c02b812301fa04bc720837d0119069602b848b0d82050c373845f002a11940d2824a81af013c01880d70d82050c3738467002a0fec66284a900c62d720d6c04f0542015c09e8031058e01440cc82850a8e019c0d6432d80ce101c04a428595c2335c2b087d5179904f609e846109be04f602782a100ae0cb436083ad01ca050c37380150a02069420c836d0a5a0dac219850f062a0a140ff813d0566060c01884d115b232843ea8bc4865b0a84027832d00ae00c436081430dce140400a8425198a330c56e8b5d198217ac0d2824b08322f24263843501b612dc3c241a58d2e066420785cd034a069a196ccbb0a7e330a127c2b303eb16f419741b999ba05de29d8cf081af02ec65d409180c612a203fc01d0ac5013e1508031009e01fc26984f1193205e465c809100ba019c5e5825f105e1a5c0cc825b037207fc15980d703b20a6422d8ccc812305e461f856308b2007434b821715bd01fe02782a100fe00c4023809104be1a5c0cc825b00e607fc16384b3001610e406c804107ae05dc22141ad8a762f446788403033b009c04ac4b71c39024601884f50a76339c5e883d7087d01fe018807f104902360ce808c80ff00c4150804f008e02fc0fa817901220d443d884f7035a071c22d87eb0b7a01fc1cd846704260e84248877b0896048a048c17904be20bc34b812f0332096c03981b905060cb416184b301ae22640208095049e024c089845b012208cc16f831709d106b662281ad17a6008c2b14351987a32fc32d8bc883eb013c15080311936134464f83d70bda07d4651404f86a2013a21fc0270a31095e12b871086a314fc1a8404f887e013c2708cda809f013c26544cf8036019c2b144cb8996333a027c2a10062013c28184cf09ef019c5e7856717ad133e27b804f998633a467a84cf009d140e0cc82b30d2e07fc29c8183198113de29c84f719e113e610b8453076e1e1c3d244f7809e339a27ac0670a8d13c638e8cc689d71d3c64d44e580de1c52270c53919ad137e29c853f19ad133e03381d317a9048610b8120899714e4665446199b60d4629d8cee85e7007435542a180620a841798461196e115c072830f19660d441d684b70cce1e52230c2f3195200c465b8567195d0d460338063178e39045ad42f385e60a8429e8ca106a21182250c6e3094202021a8c0310c0a094418784cb198a311c573835119e5132e25b8ae519da080414344438a762b9221cc53b19cd) (q (ReplayFast.packedGroup 6 0x390407e86831a4e0ebc0fe83fb026a156a03fc0111a5214846928aef09760bec0b68e3b003a188c627873b05120da4693403b8076012c01d80111a52004468f860b00ae3454227820b1a4100ee062803b00fe344c18180c1019f3424227820b1a1d03063fd8aeb06a22d8c0608d0f18960074237407f818a00ec067807f041e14f4049ccf90596082c67f407f82ba01d403f81390126081c5768ab9042b113c20380670b09081e25b84cf17ba113c1058be28127096c0d8821304b61cdc0d88697033201d40b3851505a2046438380930822081a109c697042604fa09ccd1d15f204e45f4801b06bd04e612d81b10a72059c6a1407f803201fa06dc01f0ac501fe208800b1a3a142c5768285096e01fa067c03b018a0d4406780db041d048e225883881b71264031853d16c1033e06d80cf04ee2a92067c0cf042a1262067c0c10332033c159827716aa05242ab848b16d9036e57c8b6f00c6036c5f4801b0351036e5b78063018209c2062c03b002234a4062860a81970fb442881230839031657784b70faa2f7c12d80c5036214e40b38d26818b2bbc25b87d517be2d9c0608c4f003a11bc69040c180ea031201dc30d0076343440c8d17089e2bc40608c510a72052469787e50c6620e43038291098a34b2060c17905f900ee18f830d15e204e462881490a7234bc1a88be100362da402f80db0b3a178c01d83a10736032c060413997c203ec3278b690182078417e40c187f6092c060819f02720c9627e84be827301d409c818e863f343440c830d081e0d4412d81fd05662bc40fc80750b9a069c06981b318a209340a4855708b634b2186c0111a3d0c0e6898aeb109a2f6a165c44f19f109c657c8c57003a06a2117c0110c1505c61f58170842b019c1d44181802a396a008c53b0e2614ec6958d3f096e14fc69e8011071234cc1eb820b0bda112c69d88510246059c26d839717ca060420189208163147428085090069004629d821518aa11b469580b11a3209c469f88cb0072004457a42158a7634ac0588d19021e19c403482cb04522bd2058c53b1a3234ac0588c5508da085418f8be4842b31540158e41042902c629d8d19060602c429f8d3d0e2608bc05a40b19a562f94186871317ca14fc69e80b108ce0c7e0218d3e861b34ac013864f042b08545b543038a7634646958e4116d601cc71f8af50042085669f846f1a6504fe395813e840701cc12d816705fe0c7c0c641bb877616fc10140b19c7e0b1c05a862d037602c410a84ae85e313ec25f852508f50b560e382a685a70b1c194862c8597344401082cb08da00e4222844b0d5a0e142ce82b5074211c468042cb800e0c1c33842b785660c0a0b6c2fb02d90a2616381f484f311442c642718a7e34f2008c011077a02041e282030b7e0e0a137c5bd067505b625d835681df2afc01184e08123024404781eb02da03bc00f81a900d2013c03180e50c9e0ff20d4c5b70df61b941d686c10dce119c1fd826e81df039407781a900ce018c5648e41156506a607781a881231504047c08f04e205b436086e70286119c1fd80151b1202445bf427182da050c00a86c104f2023c077827105aa04ec0a1801518762d4c13bc063093109c60b68143002a023c0778ab300c606a624c8b4483270fec1cc408f84e205b436086e70286119c1fd80150326023c28984a8832705b413886c108ce064c3ae88ca832705b437383fb075a1b0423381a90a72050c00a829708c61b9414481931765023e36084670dce0fec0a180151702018c3c48c6704f203941d6832f035210340278bfb095606cc0478276851305b40a180150d8209e4077813b186109de16983808353019c00d85b70e0a1b940d440f580ce006c09986ab0e0a1c8c07a427181de14e4582853902da03bc14b84630df61b0423388cb168109be22281a98792112c1e7838082db05b416581d902db06a40b682370a723624227820b1af908de6c281c9889e082c6bc41a982da13a20d0c2fb0af1033e07780ce831712dc267416d905205b2067c69704b60664039824d0566033c0cf81b3077e013a0b6c0ef086e0b540e982768243062c0d981a90241058e038818b05e104ee34b825b0332093409d80ce82730bfc4844133803604b2090c4bf09ba0612062c69704b606cc067406185221312025c16302720126128827f0096058c030804f009203ec02387770052365425b8047061a0edc3d2846707f63a0c0468067170603145fe404982c60184027804900c60c343d2846707f623dc2548d94809301245c18b91089e082c5c4404b84a209fc0b1804b008e13e46a2404b80c2013c0248163024204cc031804b16e104ce024804b02d90486030804f02c604cc024817b009204840b6413382c601840278049026605ee0338063169504ce030804f0092058c099816d9a8a07245b8416384fe020e12880ef01062184041881f01de020c0b18dc9061a0edc233847918ee0ad40c1865f03fe0a246e341638a82020e03080ef0062058c0b68d5719fa140c041804910422ddc31083471add05b60b681211a5d05b641481211b91058e0d0859f026503be12880ee82af386424140ef84fe03bc0b6826f010601241658237056d03be13f816d04de09c4077859f07120c940ab80631736118418684b7052e0ad423388d70891055e18687a508ce11e41fd84a902f6) (ReplayFast.packedGroup 6 0x4d41a880c2826b020c025803d018600f413283ad0d821b9c23385010f720e0422587170096126458740c39b1a062c585408f8316368a041c03d1b52012c0338b170036020c6ca86bd1b61020e0d48da8807b00f44148083186e309c0f5808f1826122c09a40839052020c09a8137091616f43f58c0f06d6119c23288cb01861b3437d4137812211fa09ac113182a303c14c84b708c604a637d8794810707ac60c8c2b02260c3c04740719c660bec25d87af02520a3a01ec829010600f40388b1f1baa062c6e24071807a020c0388135109a020c29c8dc902f21e840e38c7702b20a5c0a481390eb604da09ccdc702ea0b7c22887aa826f1fac11882a6826b006c2788dca80e307ac58d8b23011e019c25b859f00e2158a094c2b702dd01c60778179164100f60a180150d821b9c28084670106044c20c830f08fa024422584450de21bec33f8639007a006c2db805f00e100f65568b31047600f205ec6231c32186c0b780bd123d04961ec8dbe824300ec5f241138d821b9c22f83f68223011c585410781ca02ca082cb2b18421f546f440ed87b210d413e40d38046007456040cf810e04a2066c03b1a79029e07680a6816f00ec695405183fe18b201ec29703a9006629d8b32801300240cc82b300a20064023803d009e02dc20d804703a6116205bcd171a1234741938568807b0024025825b0e6e1a5c0288019008e03ec059803d04be02dc0668c691b1a363c585801d08de2e0c0d8809b050204940be81a6819b011c0e980b2816f074c6ca403d8012012c0288019008e02cc07d869703fe0a0c12d873703320934166810504ae22640d88707060206dc0898315023203640cb83a10a9608d40c484ab09ae136c2cb81d70d021a1c2f18e35088e10dc1d8801d007902ce01d8d1880a300240728018806b00ec69f40098032011c004814d0069002600c80d100a205346cb8d9b1b42002429c8d9f00ae1a0c58680b318d500266cb84b704b6002402780b704be1a6c0cc869703fe0a1c6ce80cd04660bfc0be8107058503363e4827b01360c8408840b7831e366a028c01900a2053410280b7000e1a0c1838021019e015c58a405181a200640e982bb040a0be4236853b119600e402840c985660dea05bc00700ae19bc18340b3800e0332028c0571625010629d8daa806b364429d8d8a803300d4020801901a602cc02780511a7e032468840b38076014602781d306120144034825b03f207fc039866d0ad2152c31a862103ae08d411982f5066e05bc277819f026e1efa028c0b30f1d006601a807300160104028882f04b6012c0b38203036212fc00c84d909ae02da028c25b0e6e07f412682cd06020142020c073006a002c12d804b04261a0c02080d30032091c11983170626013c09081351b4636dc6d585671b2104d60e980c91a7d048601d825b03f207fc0e98309050e058c336854b0a7216646dc40d3806a012c7208134808301cc17f8120806b034c01a8041027205360e980d08273366c6388da30b8e3302069c68301a201040e981391b350346008817e808300ec039825b006a013c06984b900d205340d0812f0a76063c12f84b30d2e074c02081ff18d62c3414380d11b390686341853b031f074c42740d3809e01cc12d80d30976063c097816304be12cc0cc869700820acc0e98d9718da061c587418f8d06058e0e9878081a714ec6ef4035825e00d434b807304b6059c12b8217040606c41ae80d3097d053601d81d30a76368201ac25b006902ce0258b0f1b1a31b4227814d074202cc1ba84670da61fac31984891b4905363d0804b161e0e741cd846702261114378864b10720a4414f80c31b49046e14b814c81a31ca4719811b1cf5033e10484010271021e29f808680e32ea429c8ba6806b095c0fe873708a600d4082823d0b520c940b1403580e206cc01a80cf01a1061e236847282ff00ec691416d85c6154209dc29708c618f209cc53f1b69046e22582d481f314b42df83bb08d5034e29385a901f2034a082c69f078503460c7817f030d033e17884bf0a3a011201ac51b0a4a11ec01a40cd803a0c1a060c01f00522b32049c4510c0d00fe06883a1077200fc0ff849e80ff14bc71d405184b606c415c8125036e1cdc04d403b80fe012c049803b0606343201dc09300fe00ec268804f019a013c028834d018a2ba457888470dca0c2a028c04f00a2031457881a1080e046c0604051809e2f8403485630342138c0288be6819b2be45f484311a61031603282fb0976006c066861b03361bec35485fd020a1e42028c0511769030657b80511599024e03f803b0182024c68680cf192e01a424c4093818201fc01d84d1009e0314064881900d213d406d809281930bec0cc82b301920a3c23386a90c720e7436885690742172468b413580e61b040d2813a818b00ec060807f09a2013c17d85210d820cbc2338d2d05c20c3c69740c180fe00ec65380c11a3a113c69885951a710306653832f1a6101fe01d80111a1634a403f8c9b05f6030468a8047089e10a42728b66818308a468f407f8022342c694803b19362bbc0608d1500fe2f7c2188d1e8183148469284bb05f6113c3bc826b0c761bd414885d50e720fa40888d2680ff00445778d0b1a5200ec64d807f19f6007c0b68b67002a0c1c68f407f8022342c694803b1936096c68f807f16ce)))) (q (q (ReplayFast.packedGroup 6 0x3684031805e827b0a6c023845506ee17b436984ab0c6618e41aa413b984205a40974135802e04d209cc01f0ab104de29e8d91002e150c29e84331b22366c09ac0f9075a0e0a099c0471c1904c62a1853d0286366a08ac063022904b600f8b3282532cac00f86ae824b0f7c0924105961a2e1400f81048193004c0644127892213046e2412386c60e9c0984121808e10e2061c0390e8500b601680c2823700b44454119805a04f206bc02d01ad045625b806481eb018c41b40a781ea0982035c06b002603cc053809a821b2b5457080df158104166d08d9908de365a056c479015a0ecc02240f58bf6389a076c07510ad03ae5cb8dd508de3732069c047025d033e15083ff0061032607981e4818b1214474893e8117022c04a40c3803e2cba05dc0630b1d023e012808e816b0a440a240a98a7a2d0204ac21f077a0652048c919048a086408c408f805a06e2045c21f02a1021e00b84948107074404840778152000a004c009000500fe0908003007e015e01d8d00807f00fc02b803b00ee34ac03380251a7e346425b86170d120f2c1eb8d3280ef0c3c32a40578022000c02b860a80cb20c4094405f896e128202bc8610a7a015c03383e51a321c3c69d405790c2019c012858f0b6e1b046a086fb04d9010617f83c6807f000c117401989fe06f2001c00300220064047803f0276000a01fc003007e187400cc0190006010403382048083000c01f8019004e16dc02f804100060e2c1024019807e0064001808b00ce14ec02b8dc5053211341c640578a760e2406781c11bf100fe02b80198006006401f84c280bf1d24001403f807e000c00c8345008214ec03240518806019c0ce403f800600fc02f80190746014429d828918e1017e001803f0032017a028c067004e066c1138e33079e014202fc53b1b6e36ac6d985d7096e0d6a01fc0030032081201ec021074a0ba42a2839107810066001803f0032017c01e853f0a760e243ef8c37051207d425b8bc10566061a02fc0190622000a028c46d087a01dc08a40198006014400c4053852e048a00cc003007e0064043805300be020c29d85bd012a02d416386b8812b16ec6444083803214ec5d38dc501960a240fa844b19120acc14b808880a7014c35480c903e9014601384f0807f00fc001842d0a7630dc0418c2c807f000c01f802701760254033853b00a102ee39681eb0a7637140618b32807f00fc0018027012a00fc0018127000614ec0418dfc812b04b439e403f807e025400a8a0b00061cb40698628812b000c06280bb0129034e29d846d0086381a04ac0271bea025470240c5804e2cd45a1809580ce100c04a40bb817617941ef872c81870e9414c85cb089a17140b284230da61b3c23486390bfe388416c86be817714ec5d740659b2201946d1409787223a0a032c403074a0b9a01fc03f00ca02ec001406580ca00fc047c4c30005019601f800306da0812028c0271bf237441fa8b3e807f023c001803f00ca151c028800280cb019c0328030807f025c01f819b0d4e02f608b804e812f009c27b804e811f000c04b808f00ca05da04bc0030116023e29d8c368117000c02986c280a314ec0b5403f804200f629d8ac48007000c0bf804b000600ec6958d3f17ca062c57a4003807e00f40018bff1b4201d46cb8067096e01445868d9b0c22025c2c28c6b089e03ac6c5403f807a000c65d8bff1b42365c0458d970c221fe401f408b97fe2c34028c84d1b3500fe02b8d8a800700f4001803f00a23092038c5fd0d4e01c2028cc1b096e015c08d8c0c807f00f40018c1b184a00fc5a68c1f096e1b0c08d8e350a72303473d87951846112c0658c20807f307c4de89c10a72018c25b87310d86034c70c8e3507960f344658e7b07ba0f54263400d893a37b2001c03d000601bc028803f001a022c03384b701ea1b0c17d80bc81170a5c361861f0da204d42278375091e042a01fc051007a00fc25b8067052e022c00d8133109a1aac74187231bc20acc2d382791bd607d4082408b9652055c185403f80a2000c01e8b25003603146eb804f164a01bc14b80831bb600fc6de808f0d0e1aa406e828b019e07fc15982bf035e022c153408f889e011c14b861f0da238d4085810d06ea1de40c880370956063417a8294807f0a5c01f86a90516093c067403f8c3200540c080cf05ee052401f4051800600f46ef8051165e00f46ef86c31bda38641548413190e13cc027405180ce0a5c00d80510d5637bc1598ded0a7207d46f84003807a000c04780c302ba01d4076413580ae36f2076c0ed01eb12dc3618e191c6a0aa41858779029638fc6e040ed81da183c32c40c3809e15bc03282fb022e1aa43118e190c3638ec0b783731739023e001803d052e030c00d808f0d0e076c076884d174211bc6f040ed973a08ec6eb40c3852e2c945558b2700ce12dc1ef81570795023e00d861b02660c12001c03d174a377c0018b2f00ae370c22780ed1bd9000e02f8ddf0036000c31b83f11bcd01462288297003603d441b8e131be2014464340838532118c3928278807b00f40418c0b1802023c5fe844f0416300a047c03d0106300460586c10dce0d4423383fb02f612a2041c04b010600f40618135011e012c09a836f109a113c3f286330f1e05e43d08c6d10720a4414f8239039904d658782151625030e041804b007a) (q (ReplayFast.packedGroup 6 0x1dc00183d080ef00345fb839307a2098c60a842d1842011c00181791786301c03d8bd300da2d4413f8077038e2b1c0a9801d089e0b7c0a488210eaa18cc2db80790211031e10687b703c501b60368774817b008400d8c1a815703ec11540a9808e356a040c5410101029e0318b6a806b15040068035061e0f9a01ac03504a202a201ac7c7006a08043628266813f01a43c6408983a20024042c0311a9202245b88063010a351402984991aa5022601880851a8a0d4402940858062352c6a4844f0416354a029c031008b353429d8d468063029c02280311af235c46c2829703a2159c6ad830f017900c605380450062012c0e88605061e1b041a884bd08ce014c042809f093202240318b78813f361c5c08c6708a203d2044c6c108ce0d4424c88cb00c61bc45be85e104f102166b78d771ae611442eb809e80a72c045818b09063a2c1a020cd73109a361a018c045014e074402580c90062355c6ac8afd052e00de6b08e7b0ada1bc46ae864b06ce20e462c4031809600dc018804100a635fa020c20b17f6021440a403183a2012c6b78b011aee2fc43de829706922ddc018804101120b7c0ba8d73082a17ca044c5bd06ce317441c80890c960acc378856a806f02ac2c887e50d0e18cc0638d7f160612dc14b80dd021600dc3cf40c783a21f9431980ab07ae082c2ca80c7009e0a5c056883918cd032622584b503e60a9c2de82ed06c20b6a063c1df161102ae5808d77052e113c410826b0c6600c441c80ad18b9014e5f9884d160501160228d71008a14ec6b14045808a02ac6b38c61005636140538d790192356c23688cb0de2192c2378b7b018e0f140658053160903266bc8d85096e11b415888cb1b021bd437885e70d9207ea055c045014e02ac29d8d651ada316c0648d6905320c72064cd6d1aca0f1457f8297003a11bc5ba80cb0896135473d40ab815614ec05ccd650ace35b2055c6611aa901160228d670156356c6bc8d85014e02e4063c241017b0c746c040b99af2361408783c5160a0084028846f17ea2dec00a8e41060e1fc2055c237008b029c05c859f03a214ec6b680c901f2031c34386a90e7602ac3708e33119639ec233844b0dc62bfc4268bef008a02f2055c4b70a760c2c5f780ab07960f342ba8493052e0b72063c4b7144e28a40878e191c6a0c2c4658e7b17de121c05583cb018e0f32064cd6d0ace3552063c3db07a6101416240b98a763592053c1d100120a740e88009014e020c16b40ab821e018c0348b7504ea3902053c1d10012023e0478d670a7e360a047c53b0d8d02162838bfa810300340664035801a00d2035c05f16190196006804e80c30344006c00d098201ac29e808103d60b5c006806b009601941b38b331b8a32242278061092d020629e8da300d7003403285410a7a01ac287802d010a076470485671c0501ae29e800d00961304035844f022a2ecc1058baa80d72c7c00f80ea805b143c01683530b7a01ac040855c810b0eac0b0859308ed020619e851080d704ac137400d801a1242016c013043a03cc06481e904321102006c543001a038c0d6853d0ace3782006c02d0a86079c006824502be038c0328245002624640b880f712820f3c2a0806b010a019c0408c22810b20c43728098805b150c0f3800d00ca143c2998919054a02e42ae8085005a04ac13782ae810b019428782a50a6602e42ae82f505220a343548e191c6a024412a826f0a82031466d406b81022cb2016c0b90aba0914009835305020cc40358941032e05cc0164081802605c42de80e901960a4422581011cf6126c081402d87de10bc06a400d8922150c006853d005a0f640ef8dec805b2e942b38b9e801b00342a180651726370c6df8063024a12dc23783cb004a046406b86dd181a003c063815f0c6e01cc11a82431c1e021405c8cc701b21a82014c24301c100362a180ab0922150c0538065010200a4047802d00c60f7c23785b70dca0034612402d969a2aac5d0884d174900a600b80af10160f7c069801f005200b408684b705f601fe03f848481a711bc0714081802e0202063c21b0545029e2a181051b2d020610f838f01021b8c1de859303861552045c21f071e0ef404582ef0aa501960f5853d0a8601940538dd9009601bc009850f0a660b5c09a82ab1b8a034c28640a780ca14f46fc80650a8614f42288dd9009604b40638ba71b460a6c09380a70061049e6d1807507c604f2063c0650a7a049a043c01300de031a032c08700de004c03280c7808e002a043c0650a7a113c04380c7022a2eba063c08700ca113c2a18ba300c60f640a0812910020ce4012800f0275021e032844f018e021c08ac06306e1021e032853d17162eac227875907ae082c0438b5e818f019422785430a7a2e8403183d902820ddc0f886d30c721a646cd408780ea04f2032c5430a7a07ac03280871ba201940f5853d0a86021c22881371b9a0a6c0a84087848a191c0438533052215741558517078e031c3738de11bd20c746f640658a7a01946e884c10a862e8c6f18def00c611bc02f801f165501960a5829b08a2150c032814d0092055c6e78b95022a2c720abc29b08a214f40a8c56d1ba905366e1856d1b7d01962608543029a2e7c6f38063096e017c0328b26829b0a6c22885430a7a15b46f6414b8a7a36442a1853d0982366a082cb85020a) (ReplayFast.packedGroup 6 0x7c043853b16f6107c6ad4057803e021c03e80430a76356c3ac8d78805b00b40428057002e0222016c02d0082021c031801f0842198400f4031803e021c0458269096e00ba016c02d019a007a016c01f006200bc29d80870392356a00fc0f3003e0744260802c803f03d404f8cab00ea028404a801e813f00bc6b280a1003e021c04f80c50202351c35480b50c8d027e043802f096e028400f8031013d028605c8086812b005c0054093854a0242045c0270042000c039806b0016005c57e408980ea002a003c00701610066003801880ff001c2564071800e01c203bc00705a501b60038e3e80d7001c12e4069800e1dc202fc007025d016600381848017001c0054055800e0632029c20d01bd00f61ac82bd01fd007e00f8d54807314ec01e8b04805f00e406b802f1ac1013e00480d2809b032c2cd4047847e03da015c3890055011600680c08087001c720403981ae1304079403789820c3a018c007030100be1b78089005b007c0168057010e001c408844f005e04545bc402f889e159c08a8b80805b000c016802f010e019c00d85b70df61b9401883d904fa02646c240318db62e02017c0870006019c025844f01d100b600380e3007d007e043801f18b200b46a2804b0816001c57e8b7300c6133c00184e903c202b41fd8ca906561b840388d60805b001c037800b002602bc059401f800e012c57e801d1a8a021c0188cf9104e32a40368b7300c6102c2b14007800e00b40a1804d00ee01a40178039003e33ec0458afe803f01dc0268087003e11b401c8077009a00bc0208037008a010c46580030de2178402382791605011e017803700d200b40268077003e043c1de86e30116017c02a806316c100e603b804d005e010400f80c300ee01340178041006e001c0168143008a007c0a480930c3e1c8c13c8d64805f001c0168143009a01dc022801f021e011c0178053043a043401c8149009e0b3c11180d51ad5013e00f8149021e00b4003821d01fa050c03b8059009e119c09184e706c6029428282b3059219cc19a8653031218bc32580a1029d00e600f8047006e013403b846d0072232c043405380d2001c0168143009a01dc008404780d2001c0168143009a01dc0088007005a050c0268077003e043c10e8095094a2bfa01bc077000e00b40a1804d01ad00b603b80470cc2013403b8047003e35546b0804b1aae2bf400e805300d233e46ac846f16e6143c0168291096a00da034c04d00ee00c40224053809a01dc054804709d501362a1800d009a014c0348047087214f4026804700962c7a034c045052e12c400f4053808e041c68a404d801a001c0a180d1008a007c2a1800702860ad41bd829703061aa425881ff0c3e14f40268b28808b011c022853d1b2201140038130808b011403b800701d633dc0a18052808b01dc003800d01d6050c0224059803e043c0038340809f039400f810f000e16f408181230b65013600383bd0dc6132c02c401f80d6001c0a1804d00d601fc023800d01f6012c02784d3003e3634088806901b5007e0258047001a02cc00f80691636372c100848c803f012c02381050bb6158c354801f022e2c8a082cb1b1b960a5c17d8138809b01ac023807700fe03ec6548d59009a3582035c10900ee01ac0238643000e04140848077010e01ac183802104521292086c7dd02b6129c1c241098a8601aa082c06b0a8601ac03b83e080d701dc03f80fb0fce011c03b806b02423552035c07700d61244043406b820a04240688069000e0c1c00f810d00d63682086c00703de0c1a084c07701e9041603b8007001a021c6a38d65018a1aa408081e9052205146b64101801a08d41228b7507be383c318848481f306fc11240f78486089203fc0f701f2040403f800701ca047c21341018012312207cc08901ef150c29e8c8301ca01fe023829300ef01dc004404d810e02bc67c8d4500fe143c148804c80ff0bec25d8b730e5e01fa057c0311a89008e057801b0046137c56b8aa303462b2a062ce191c6a1e5c0628d5481eb022467d40f38112015a075c0471a8903a657e8371154d037e175854e8057046c01540d986320c4c124402b80561b6204fc09f010d035e1398d6c813f35945ba809f19f5023e157808e819b14ec5bd40a18322028446681088083217c6b4808700922c1c066800300823602066c0cd0112340c06b8c6301b22df40098133102203946ae40d9810e0124583801d010e018c2b184b71b0d035e06b8cb31b0e353c04385690c6a12e40448d03009a0bec1488e3b0a1e2df206bc0891a06021c31f80df16fa005c0318d5d096a1ff46bd40cd90be35a2043c087011233f2043c08701b2355c0668d7310da13246b1864508ce1fac16b408781ae021c6ab40d78026035a071c0131cb50336066842b0e4635bc6bb82791a91036600b80d79ae214ec0a18d6281ab12043d94019831a00640c240cb81aa032c6b140d58812100c6b840d380a600460088cfa819b21b46b140cb880e359a064cbbf0ffa2ef203dc57306c901e62378b4c80072fec0018bed00f62fc2001c3790192000c5f8807906f103265fa8251075a1304110834a80f32fac2c1804900f22aec5f68451053603243028bb71072192c3788e7b17f5032604184c1007d01e6001807917f501ee227820b17e501e625b82b117e501de003811e8007))) (q (ReplayFast.packedGroup 5 0xc021849900c610fc0e584b116b1002629e800d000e34641a880a70931001e0068d3e800b073c00040038a860006000800b0011000600880070012005c00983f30002001400781bf000608443eb8805003a1a5c0ee862d045a0acc07c804701e20e540f182910636006405f84d30036007c6c682f318ed007e00f83df10820bcc5ab401f9822373c4268dcc8037225c3be80330f89004600380010012003c00b8b1b163e084400e86970c5a2afc077832d1645001e00e800700020014004800f0026000c07c8047069e08443eb880503c61a5c316822d05660a4418d80190666008c2db86ab0df6113c56e893f161d001e0008009038a00040028009037e000c00d80070356113c10887d7100a004400e81dd045a0acc04d804703c60a4418d86ab106e00641848c3c803b000400482110022077400e40078006006c0008009001e004c003401d8002002400f8804800f16742f185b70da61bec0d5844f088a119c003801d07f200846eb880f1739008625b867d1bcd007600e83a50a7e01dc19182ad185d00766128c1d00f2306a003c39f0f96001c20c401b80020024001801b003a0084013803d02f200a4160801e805300244028000804f113c06440218036008405e8c250ace307200fc009000208440df82cd004e05b400f857c802300440634027800200240df8211005204fa00fc52d087601ea005c11f00010026004800080070004004805d0006004c00540038002000c0e280ce800700040df805d0422246400182430c02004404d825903ee0cfc03f401180a60bac08e8364800700041088697037e01740f18003100a1334306812b05ca026c070831b00b2006402a81b50c5a05b41a18527097d000e12c80ec800303cc001800f01120002001c027003e190c001801f0072021a001c08700c6007c00180130199000e043806300ce000c0088001003e087406680930a1d009e0088001010e00ac299850f054a009c0338091000500ae00f8087004e018c0664027803e0dbc04580870b6e00c4372844b0c920f3c04c802e800300bc00f8389009e009c0008087003e0144001802d00d62b6c57d8b05005601c4370837e805b007c0108027803e021c0518087003e12dc04b8e1c8023010400f8389010e02140168011009a0914013807500fa007a026c02d003e0e2422b801f071202140088041005a015c013806f009a021c334832b08ce1b847198751127e112c32189190c8e19242c483ed0a66036404783eb0376152c04e80e70bf216ba013c01f071201340018087012a12e4013853b011a2dea04ac01f005a01f202bc01f00ae01f40438075897201d400b805e80eb) (q (ReplayFast.packedGroup 4 0x2c0038009000200341878112800f00040038011001a0024025830f0d82119c0018001161e110c6d240118002004413b803480230024003800100960034001805f002a2aa45c88201096e0a1c1878b8c800f0024000800d007e01cc008806d0076002c02f80b70c0a00540228b6b0176001a008c001001a003c1294009802200240018dbb0026369c005805f002a09dc5c74013800600240008dbb002230240128da7096e019c7418e1d0016119c0c940118002150400784250001003e00080030a7a368c00080030a7a36dc2b38daa8017000400181e68013150400040038006000400484908007000400580090a7a000c6f68297001e12dc0338063183e2e840348b290402037434380431c6a1de421c400f8016000425181ec80170024030800080130004004800f00160dbc22787e310421aa40088291001a14f404084c508b90046319800d007e14f4145810b05660ad40f881470b5601940558c54801f000440f80088017012c0058849001d002e29e800d1a550026000800900160e1a007c53d00b62cca005c0010a8214f400682510d8237ec233847919122ccc69582b502a9002600080090106012429e800b1baa2c7c14b84b7040212c41438c7906ce3742005c083006e117c00586e707ee1b02005c083006e00d4302853d001a) (ReplayFast.packedGroup 0 0x6000400780048003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23777 : (runProg 6 (evenMask 217) (s23777,get4 s23777 0) p23777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h41 h50 h51 h57 h67 h74 h85 h89 h105 h116 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u116 Z2628 116)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s23777 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5097,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z992,(R Z6318 u101 101),Z992,Z992⟩,⟨Z1989,(R (R Z7120 u89 89) u101 101),Z1989,Z1989⟩,⟨Z3264,(R (R Z7843 u118 118) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z263,Z5298,Z263,Z263⟩,⟨(R u96 Z1244 96),(R (R Z6612 u101 101) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2239 u105 105),(R Z7365 u118 118),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3489⟩,⟨⟨(R u10 Z472 10),Z5712,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1506 85),(R Z6810 u101 101),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2432 112),(R Z7497 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3758⟩,⟨⟨Z659,Z6020,Z659,Z659⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6970 u125 125),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7627 u119 119),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z4878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5145,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1036,(R Z6400 u125 125),Z1036,Z1036⟩,⟨(R u48 Z2039 48),Z7142,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3328⟩,⟨⟨Z293,Z5439,Z293,Z293⟩,⟨Z1329,(R Z6712 u125 125),Z1329,Z1329⟩,⟨(R u112 Z2280 112),(R Z7407 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3546⟩,⟨⟨(R Z533 u9 9),Z5791,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1560 96),Z6846,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2475 112),(R Z7534 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3847⟩,⟨⟨Z735,Z6067,Z735,Z735⟩,⟨Z1818,(R Z7005 u119 119),Z1818,Z1818⟩,⟨(R u51 Z3004 51),(R (R Z7704 u89 89) u125 125),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4957⟩⟩,⟨⟨⟨Z179,Z5192,Z179,Z179⟩,⟨(R u85 Z1124 85),(R Z6496 u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u41 Z2084 41),(R Z7299 u101 101),(R u41 Z2084 41),(R u41 Z2084 41)⟩,Z3393⟩,⟨⟨Z322,Z5557,Z322,Z322⟩,⟨Z1403,Z6739,Z1403,Z1403⟩,⟨(R (R Z2343 u101 101) u105 105),(R (R Z7440 u89 89) u119 119),(R (R Z2343 u101 101) u105 105),(R (R Z2343 u101 101) u105 105)⟩,Z3616⟩,⟨⟨(R Z562 u67 67),Z5827,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1605 96),(R (R Z6880 u119 119) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7565 u125 125),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3875⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6135,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1873,(R Z7064 u119 119),Z1873,Z1873⟩,⟨(R u116 Z3087 116),(R Z7737 u119 119),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z5016⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5259,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1199 u119 119),(R Z6554 u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z7328 u119 119),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3439⟩,⟨⟨Z374,Z5638,Z374,Z374⟩,⟨(R u32 Z1431 32),Z6784,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2386 112),(R (R Z7464 u101 101) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3666⟩,⟨⟨Z622,Z5871,Z622,Z622⟩,⟨(R u96 Z1652 96),Z6946,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7596 u125 125),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4761⟩,⟨⟨Z926,Z6258,Z926,Z926⟩,⟨Z1936,(R Z7087 u101 101),Z1936,Z1936⟩,⟨Z3184,(R (R Z7787 u118 118) u119 119),Z3184,Z3184⟩,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5117,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1015 u52 52),(R Z6334 u119 119),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1996,(R Z7126 u89 89),Z1996,Z1996⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7851 u119 119) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z276,Z5306,Z276,Z276⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6628 u101 101) u125 125),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2248 48),(R (R Z7373 u101 101) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3496⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5727,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1531 32),(R Z6817 u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2436 112),(R Z7512 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3763⟩,⟨⟨Z667,Z6030,Z667,Z667⟩,⟨Z1765,(R (R Z6987 u89 89) u118 118),Z1765,Z1765⟩,⟨Z2962,(R Z7632 u125 125),Z2962,Z2962⟩,Z4903⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5152,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1076 85),Z6415,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R u48 Z2047 48),(R Z7150 u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3337⟩,⟨⟨Z297,Z5475,Z297,Z297⟩,⟨(R Z1355 u89 89),(R Z6720 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2287 112),Z7413,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3560⟩,⟨⟨Z539,Z5805,Z539,Z539⟩,⟨(R u32 Z1576 32),(R Z6852 u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2479 112),(R Z7538 u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3859⟩,⟨⟨Z742,(R Z6086 u119 119),Z742,Z742⟩,⟨(R Z1844 u52 52),(R Z7014 u101 101),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z3031,(R (R (R Z7711 u89 89) u101 101) u125 125),Z3031,Z3031⟩,Z4982⟩⟩,⟨⟨⟨Z183,Z5211,Z183,Z183⟩,⟨Z1133,(R (R Z6514 u89 89) u118 118),Z1133,Z1133⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z7307,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,Z3399⟩,⟨⟨Z340,Z5583,Z340,Z340⟩,⟨(R Z1407 u89 89),Z6746,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R (R Z2347 u101 101) u105 105) u125 125),(R Z7445 u101 101),(R (R (R Z2347 u101 101) u105 105) u125 125),(R (R (R Z2347 u101 101) u105 105) u125 125)⟩,Z3632⟩,⟨⟨(R u10 Z567 10),Z5834,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1629 32),Z6887,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 Z2673 116),(R (R Z7580 u89 89) u101 101),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3880⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6152 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7071 u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3115,(R Z7746 u101 101),Z3115,Z3115⟩,Z5027⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5263,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1215 32),(R Z6566 u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u41 Z2191 41),(R Z7343 u89 89),(R u41 Z2191 41),(R u41 Z2191 41)⟩,Z3449⟩,⟨⟨Z379,Z5649,Z379,Z379⟩,⟨(R u96 Z1445 96),Z6793,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2399,(R Z7481 u118 118),Z2399,Z2399⟩,Z3675⟩,⟨⟨Z634,Z5954,Z634,Z634⟩,⟨(R u96 Z1656 96),(R Z6951 u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u51 Z2792 51),Z7602,(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z4774⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6274 u118 118),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1950,(R Z7094 u125 125),Z1950,Z1950⟩,⟨Z3211,(R Z7791 u119 119),Z3211,Z3211⟩,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5126,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1019 116),Z6350,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2021,(R Z7132 u118 118),Z2021,Z2021⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z284,Z5362,Z284,Z284⟩,⟨Z1307,(R Z6684 u118 118),Z1307,Z1307⟩,⟨(R u48 Z2259 48),(R Z7390 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3510⟩,⟨⟨Z517,Z5743,Z517,Z517⟩,⟨(R u32 Z1535 32),(R (R Z6834 u89 89) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2461 48),(R (R Z7518 u89 89) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3823⟩,⟨⟨Z671,Z6044,Z671,Z671⟩,⟨(R u51 Z1782 51),(R (R Z6991 u89 89) u125 125),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2985,(R (R Z7693 u89 89) u119 119),Z2985,Z2985⟩,Z4915⟩⟩,⟨⟨⟨Z146,Z5164,Z146,Z146⟩,⟨(R u117 (R u85 Z1088 85) 117),(R Z6432 u118 118),(R u117 (R u85 Z1088 85) 117),(R u117 (R u85 Z1088 85) 117)⟩,⟨(R u112 Z2061 112),(R (R Z7166 u118 118) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3352⟩,⟨⟨Z302,Z5493,Z302,Z302⟩,⟨(R Z1359 u74 74),(R Z6727 u119 119),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u41 Z2306 41),(R Z7419 u119 119),(R u41 Z2306 41),(R u41 Z2306 41)⟩,Z3575⟩,⟨⟨Z545,Z5811,Z545,Z545⟩,⟨(R u32 Z1580 32),(R (R Z6858 u101 101) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2483 112),(R (R Z7545 u101 101) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3863⟩,⟨⟨Z749,Z6106,Z749,Z749⟩,⟨(R u116 Z1850 116),(R Z7032 u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7726 u89 89) u118 118) u125 125),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4995⟩⟩,⟨⟨⟨Z187,Z5236,Z187,Z187⟩,⟨(R Z1174 u21 21),(R Z6524 u89 89),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u41 (R u10 Z2146 10) 41),(R Z7312 u101 101),(R u41 (R u10 Z2146 10) 41),(R u41 (R u10 Z2146 10) 41)⟩,Z3420⟩,⟨⟨(R Z348 u67 67),Z5610,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1411,(R Z6768 u89 89),Z1411,Z1411⟩,⟨(R u48 Z2362 48),(R Z7452 u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3639⟩,⟨⟨Z600,Z5849,Z600,Z600⟩,⟨(R u96 Z1644 96),Z6898,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7586 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3886⟩,⟨⟨Z883,Z6234,Z883,Z883⟩,⟨Z1925,(R Z7078 u119 119),Z1925,Z1925⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7763 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5042⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5267,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1221 32),(R Z6582 u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2214,(R (R Z7349 u89 89) u119 119),Z2214,Z2214⟩,Z3456⟩,⟨⟨Z400,Z5686,Z400,Z400⟩,⟨(R u96 Z1456 96),(R Z6798 u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2407 48),(R (R Z7485 u119 119) u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3697⟩,⟨⟨Z645,Z5974,Z645,Z645⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6960 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2796,(R (R Z7608 u101 101) u119 119),Z2796,Z2796⟩,Z4828⟩,⟨⟨(R u51 Z956 51),Z6284,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1972 u101 101),(R Z7099 u101 101),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z3228,(R Z7796 u125 125),Z3228,Z3228⟩,Z5070⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5138,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u116 Z1028 116),(R Z6384 u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z7136 u125 125),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,Z3323⟩,⟨⟨Z288,Z5414,Z288,Z288⟩,⟨Z1316,(R Z6696 u119 119),Z1316,Z1316⟩,⟨(R u112 Z2273 112),Z7401,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3528⟩,⟨⟨Z522,Z5749,Z522,Z522⟩,⟨(R u96 Z1556 96),Z6839,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2471 48),(R Z7527 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3830⟩,⟨⟨(R Z720 u74 74),(R Z6058 u89 89),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6999,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7700 u89 89) u118 118),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4927⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5184,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1113,Z6444,Z1113,Z1113⟩,⟨(R u112 Z2071 112),Z7170,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3375⟩,⟨⟨Z310,Z5508,Z310,Z310⟩,⟨Z1376,Z6734,Z1376,Z1376⟩,⟨(R u41 Z2313 41),(R Z7434 u89 89),(R u41 Z2313 41),(R u41 Z2313 41)⟩,Z3595⟩,⟨⟨Z554,Z5815,Z554,Z554⟩,⟨(R u96 Z1601 96),(R (R Z6874 u118 118) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z7560 u118 118) u125 125),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3869⟩,⟨⟨Z773,Z6130,Z773,Z773⟩,⟨(R u116 Z1856 116),(R Z7057 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z3077 u52 52),(R Z7730 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z5001⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5253,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1185 85),Z6534,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2179,Z7322,Z2179,Z2179⟩,Z3432⟩,⟨⟨Z353,Z5625,Z353,Z353⟩,⟨(R u32 Z1420 32),Z6779,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2376 112),Z7458,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3656⟩,⟨⟨Z616,Z5864,Z616,Z616⟩,⟨(R u96 Z1648 96),(R Z6928 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2749,(R Z7592 u118 118),Z2749,Z2749⟩,Z4750⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6244,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1931,Z7082,Z1931,Z1931⟩,⟨Z3175,(R (R Z7772 u101 101) u119 119),Z3175,Z3175⟩,Z5054⟩⟩,⟨⟨⟨Z249,Z5283,Z249,Z249⟩,⟨(R u96 Z1236 96),Z6596,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2235,(R Z7358 u119 119),Z2235,Z2235⟩,Z3464⟩,⟨⟨Z405,Z5696,Z405,Z405⟩,⟨Z1479,(R Z6805 u125 125),Z1479,Z1479⟩,⟨(R u48 Z2411 48),Z7491,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3704⟩,⟨⟨Z651,Z5990,Z651,Z651⟩,⟨Z1749,(R Z6966 u118 118),Z1749,Z1749⟩,⟨Z2840,(R (R Z7623 u118 118) u119 119),Z2840,Z2840⟩,Z4861⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6292 u125 125),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1976 u118 118),Z7105,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3256,(R (R Z7812 u101 101) u119 119),Z3256,Z3256⟩,Z5078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z5098,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1001,(R Z6320 u101 101),Z1001,Z1001⟩,⟨Z1990,(R (R Z7123 u89 89) u118 118),Z1990,Z1990⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7844 u118 118) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z267,Z5303,Z267,Z267⟩,⟨(R u96 Z1245 96),(R (R Z6616 u101 101) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2240,(R Z7366 u119 119),Z2240,Z2240⟩,Z3491⟩,⟨⟨(R u10 Z475 10),Z5720,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z6813 u118 118),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2433 112),Z7498,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3759⟩,⟨⟨Z660,Z6022,Z660,Z660⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6982 u89 89),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2946,(R Z7628 u119 119),Z2946,Z2946⟩,Z4884⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5146,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1070 85),(R Z6406 u89 89),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2041 48),Z7143,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3331⟩,⟨⟨Z294,Z5448,Z294,Z294⟩,⟨Z1348,Z6715,Z1348,Z1348⟩,⟨(R u112 Z2281 112),Z7408,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3553⟩,⟨⟨(R Z534 u9 9),Z5794,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1573 32),(R Z6847 u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2476 112),(R Z7535 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3848⟩,⟨⟨Z738,(R Z6070 u101 101),Z738,Z738⟩,⟨Z1819,Z7006,Z1819,Z1819⟩,⟨Z3006,(R (R (R Z7708 u89 89) u101 101) u119 119),Z3006,Z3006⟩,Z4961⟩⟩,⟨⟨⟨Z180,Z5197,Z180,Z180⟩,⟨(R u85 Z1126 85),(R Z6498 u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R Z7303 u119 119),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,Z3394⟩,⟨⟨Z329,Z5558,Z329,Z329⟩,⟨Z1404,(R Z6740 u101 101),Z1404,Z1404⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7442 u89 89),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3618⟩,⟨⟨(R Z563 u67 67),Z5828,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1606 96),(R Z6882 u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7566 u125 125),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3877⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6136,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1875,Z7065,Z1875,Z1875⟩,⟨Z3101,(R Z7740 u125 125),Z3101,Z3101⟩,Z5022⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5260,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1209 32),(R Z6556 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2187 u74 74) u105 105),Z7329,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3445⟩,⟨⟨Z375,Z5644,Z375,Z375⟩,⟨(R u32 Z1432 32),(R Z6785 u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2387 112),(R Z7465 u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3668⟩,⟨⟨Z628,Z5872,Z628,Z628⟩,⟨(R u96 Z1653 96),(R Z6948 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7597 u101 101),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4763⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6260,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1943,(R Z7090 u118 118),Z1943,Z1943⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7788 u118 118),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5118,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1016,Z6344,Z1016,Z1016⟩,⟨Z2001,(R (R Z7127 u89 89) u125 125),Z2001,Z2001⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z277,Z5309,Z277,Z277⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6676 u118 118) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2249 48),(R Z7374 u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3498⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5730,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1532 32),(R Z6829 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2456 48),(R Z7513 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3764⟩,⟨⟨Z668,Z6038,Z668,Z668⟩,⟨(R u51 Z1771 51),(R (R Z6988 u89 89) u119 119),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7688 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4904⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5158,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u117 (R u85 Z1077 85) 117),Z6416,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R u48 Z2048 48),(R (R Z7151 u101 101) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3339⟩,⟨⟨Z298,Z5476,Z298,Z298⟩,⟨(R (R Z1356 u74 74) u89 89),Z6722,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2295,Z7414,Z2295,Z2295⟩,Z3561⟩,⟨⟨Z541,Z5807,Z541,Z541⟩,⟨(R u32 Z1577 32),Z6853,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2480 112),(R (R Z7542 u101 101) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3860⟩,⟨⟨Z745,Z6094,Z745,Z745⟩,⟨Z1845,(R (R Z7027 u118 118) u119 119),Z1845,Z1845⟩,⟨Z3032,(R (R (R Z7723 u89 89) u118 118) u119 119),Z3032,Z3032⟩,Z4984⟩⟩,⟨⟨⟨Z184,Z5213,Z184,Z184⟩,⟨Z1138,(R (R Z6516 u89 89) u118 118),Z1138,Z1138⟩,⟨Z2136,(R Z7309 u89 89),Z2136,Z2136⟩,Z3412⟩,⟨⟨Z342,Z5586,Z342,Z342⟩,⟨(R Z1408 u89 89),Z6764,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2351 48),(R Z7449 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3633⟩,⟨⟨(R u10 Z568 10),Z5837,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1633 32),(R Z6890 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 Z2674 116),(R (R Z7583 u89 89) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3881⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6156 u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1896 u33 33) u53 53),Z7072,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3121,(R (R Z7747 u101 101) u125 125),Z3121,Z3121⟩,Z5028⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5264,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1216 32),(R Z6568 u125 125),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u41 Z2203 41),(R Z7344 u89 89),(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3451⟩,⟨⟨Z380,Z5652,Z380,Z380⟩,⟨(R u96 Z1446 96),(R Z6795 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2402 48),(R (R Z7482 u118 118) u125 125),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3677⟩,⟨⟨Z638,Z5956,Z638,Z638⟩,⟨(R u96 Z1657 96),(R Z6955 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u51 Z2793 51),Z7603,(R u51 Z2793 51),(R u51 Z2793 51)⟩,Z4779⟩,⟨⟨Z936,(R Z6276 u118 118),Z936,Z936⟩,⟨Z1963,(R Z7096 u89 89),Z1963,Z1963⟩,⟨Z3222,(R Z7792 u119 119),Z3222,Z3222⟩,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5128,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1022 116),Z6362,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z7133 u119 119),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,Z3317⟩,⟨⟨Z285,Z5368,Z285,Z285⟩,⟨(R u10 Z1310 10),(R (R Z6686 u118 118) u125 125),(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u48 Z2260 48),(R Z7392 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3512⟩,⟨⟨Z518,Z5744,Z518,Z518⟩,⟨(R u96 Z1546 96),(R (R Z6835 u89 89) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2463 48),(R (R Z7521 u89 89) u125 125),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3827⟩,⟨⟨(R u10 Z676 10),Z6046,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u51 Z1785 51),Z6992,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z2988,(R Z7695 u89 89),Z2988,Z2988⟩,Z4916⟩⟩,⟨⟨⟨Z158,Z5177,Z158,Z158⟩,⟨(R u85 (R Z1089 u81 81) 85),(R Z6434 u119 119),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u112 Z2064 112),(R Z7167 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3357⟩,⟨⟨Z305,Z5499,Z305,Z305⟩,⟨Z1360,Z6729,Z1360,Z1360⟩,⟨(R u41 Z2307 41),Z7420,(R u41 Z2307 41),(R u41 Z2307 41)⟩,Z3577⟩,⟨⟨Z548,Z5812,Z548,Z548⟩,⟨(R u32 Z1582 32),(R (R Z6859 u101 101) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2484 112),(R (R Z7557 u118 118) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3864⟩,⟨⟨Z761,Z6114,Z761,Z761⟩,⟨(R u116 Z1852 116),(R (R Z7033 u119 119) u125 125),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7727 u89 89) u119 119),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4996⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5237,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1175 85),(R Z6528 u89 89),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u10 Z2155 10),(R Z7315 u118 118),(R u10 Z2155 10),(R u10 Z2155 10)⟩,Z3422⟩,⟨⟨(R Z349 u67 67),Z5618,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1412 u89 89),Z6769,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2363 48),(R Z7453 u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3641⟩,⟨⟨(R Z612 u74 74),Z5852,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1645 96),Z6899,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7587 u89 89) u125 125),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z4741⟩,⟨⟨Z894,Z6238,Z894,Z894⟩,⟨Z1927,Z7079,Z1927,Z1927⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7764 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5050⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5272,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1224,(R Z6584 u118 118),Z1224,Z1224⟩,⟨Z2223,(R (R Z7352 u89 89) u125 125),Z2223,Z2223⟩,Z3460⟩,⟨⟨Z401,Z5692,Z401,Z401⟩,⟨(R u96 Z1458 96),(R Z6801 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2408 48),(R Z7487 u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3699⟩,⟨⟨Z647,Z5978,Z647,Z647⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6961,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2797,(R Z7609 u101 101),Z2797,Z2797⟩,Z4831⟩,⟨⟨(R Z957 u17 17),Z6286,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z7102 u118 118),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z3234,(R (R (R Z7808 u101 101) u118 118) u119 119),Z3234,Z3234⟩,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5139,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,(R Z6388 u119 119),Z1029,Z1029⟩,⟨(R Z2028 u119 119),(R Z7137 u101 101),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3325⟩,⟨⟨Z289,Z5417,Z289,Z289⟩,⟨(R u10 Z1317 10),(R (R Z6700 u119 119) u125 125),(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u112 Z2274 112),Z7402,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3531⟩,⟨⟨Z529,Z5752,Z529,Z529⟩,⟨(R u96 Z1557 96),(R Z6840 u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2472 112),Z7529,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3831⟩,⟨⟨Z721,Z6062,Z721,Z721⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7000 u125 125),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7701 u89 89) u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4930⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5185,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1114,(R Z6446 u125 125),Z1114,Z1114⟩,⟨(R u112 Z2073 112),(R Z7172 u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3380⟩,⟨⟨Z315,Z5511,Z315,Z315⟩,⟨Z1385,Z6735,Z1385,Z1385⟩,⟨(R u41 Z2314 41),(R Z7435 u89 89),(R u41 Z2314 41),(R u41 Z2314 41)⟩,Z3613⟩,⟨⟨Z557,Z5816,Z557,Z557⟩,⟨(R u96 Z1602 96),(R Z6876 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7561 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3871⟩,⟨⟨Z774,Z6132,Z774,Z774⟩,⟨(R u116 Z1858 116),Z7058,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z3078 u52 52),(R (R Z7732 u89 89) u125 125),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z5005⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5254,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1186 85),Z6536,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2183 u105 105),Z7323,(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3433⟩,⟨⟨Z354,Z5634,Z354,Z354⟩,⟨(R u32 Z1425 32),Z6780,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2377 112),Z7459,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3660⟩,⟨⟨(R Z617 u74 74),Z5865,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1649 96),Z6933,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2750,(R Z7593 u119 119),Z2750,Z2750⟩,Z4751⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6250 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1932,(R Z7084 u89 89),Z1932,Z1932⟩,⟨Z3176,(R Z7773 u101 101),Z3176,Z3176⟩,Z5056⟩⟩,⟨⟨⟨Z257,Z5284,Z257,Z257⟩,⟨(R u96 Z1238 96),(R Z6598 u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2236 u105 105),Z7359,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3465⟩,⟨⟨(R u65 Z443 65),Z5704,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1485,(R Z6807 u89 89),Z1485,Z1485⟩,⟨(R u112 Z2428 112),Z7492,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3706⟩,⟨⟨Z652,Z5994,Z652,Z652⟩,⟨Z1751,(R Z6967 u119 119),Z1751,Z1751⟩,⟨Z2843,(R Z7624 u118 118),Z2843,Z2843⟩,Z4870⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6294,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1977,(R Z7106 u125 125),Z1977,Z1977⟩,⟨(R (R Z3258 u119 119) u125 125),(R (R Z7813 u101 101) u119 119),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩,Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5101,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1013 u52 52),(R Z6330 u118 118),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1991,(R (R Z7124 u89 89) u119 119),Z1991,Z1991⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7847 u118 118) u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z270 u2 2),Z5304,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1247 96),(R Z6624 u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2241 u105 105),Z7367,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3493⟩,⟨⟨(R u10 Z478 10),Z5723,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1522 32),(R Z6814 u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2434 112),Z7499,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3760⟩,⟨⟨Z665,(R Z6026 u125 125),Z665,Z665⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6983 u89 89),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2958,(R (R Z7629 u119 119) u125 125),Z2958,Z2958⟩,Z4897⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5147,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1071 85),Z6410,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R u48 Z2044 48),(R Z7144 u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3333⟩,⟨⟨Z295,Z5453,Z295,Z295⟩,⟨Z1351,Z6717,Z1351,Z1351⟩,⟨(R u112 Z2285 112),Z7409,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3555⟩,⟨⟨(R Z536 u9 9),Z5797,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1574 32),(R Z6848 u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2477 112),Z7536,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3849⟩,⟨⟨Z739,(R Z6072 u101 101),Z739,Z739⟩,⟨Z1822,(R Z7008 u125 125),Z1822,Z1822⟩,⟨Z3009,(R (R Z7709 u89 89) u101 101),Z3009,Z3009⟩,Z4962⟩⟩,⟨⟨⟨Z181,Z5198,Z181,Z181⟩,⟨(R u85 Z1127 85),(R (R Z6502 u89 89) u101 101),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z7304,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,Z3395⟩,⟨⟨Z335,Z5561,Z335,Z335⟩,⟨Z1405,(R Z6744 u119 119),Z1405,Z1405⟩,⟨(R (R Z2345 u101 101) u125 125),(R (R Z7443 u89 89) u125 125),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3619⟩,⟨⟨(R Z564 u67 67),Z5830,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1607 96),(R Z6883 u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 Z2671 116),(R Z7578 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3878⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6138 u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1880,Z7068,Z1880,Z1880⟩,⟨Z3108,(R (R Z7744 u101 101) u119 119),Z3108,Z3108⟩,Z5024⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5261,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1210 32),Z6560,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2188 u74 74),Z7330,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3446⟩,⟨⟨Z377,Z5645,Z377,Z377⟩,⟨(R u96 Z1440 96),(R Z6789 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2388 112),(R Z7466 u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3670⟩,⟨⟨Z632,(R Z5934 u118 118),Z632,Z632⟩,⟨(R u96 Z1654 96),Z6949,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2758 u53 53),(R Z7600 u118 118),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z4767⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6262 u101 101),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1946,(R Z7091 u119 119),Z1946,Z1946⟩,⟨(R Z3207 u125 125),(R Z7789 u118 118),(R Z3207 u125 125),(R Z3207 u125 125)⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5120,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1017,(R Z6346 u125 125),Z1017,Z1017⟩,⟨Z2002,Z7128,Z2002,Z2002⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z281,Z5312,Z281,Z281⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6680 u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2254 48),(R (R Z7376 u101 101) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3500⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5731,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1533 32),(R Z6830 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2457 48),(R (R Z7514 u89 89) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3813⟩,⟨⟨Z669,Z6040,Z669,Z669⟩,⟨(R u51 Z1773 51),(R Z6989 u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7689 u89 89) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4910⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5160,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u117 (R u85 Z1083 85) 117),(R Z6418 u101 101),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R u48 Z2050 48),(R (R Z7163 u118 118) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3341⟩,⟨⟨Z299,Z5480,Z299,Z299⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6723 u101 101),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u41 Z2300 41),(R Z7415 u101 101),(R u41 Z2300 41),(R u41 Z2300 41)⟩,Z3564⟩,⟨⟨Z542,Z5809,Z542,Z542⟩,⟨(R u32 Z1578 32),Z6854,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2481 112),(R Z7543 u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3861⟩,⟨⟨Z746,(R Z6098 u125 125),Z746,Z746⟩,⟨(R u116 Z1847 116),(R Z7029 u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3035,(R (R Z7724 u89 89) u118 118),Z3035,Z3035⟩,Z4986⟩⟩,⟨⟨⟨Z185,Z5217,Z185,Z185⟩,⟨(R Z1147 u118 118),(R (R Z6518 u89 89) u119 119),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u41 Z2144 41),Z7310,(R u41 Z2144 41),(R u41 Z2144 41)⟩,Z3417⟩,⟨⟨Z346,Z5597,Z346,Z346⟩,⟨(R Z1409 u89 89),Z6765,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2352 48),Z7450,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3635⟩,⟨⟨(R u10 Z569 10),Z5843,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u32 Z1642 32),Z6892,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7584 u89 89) u119 119),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3883⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6166 u125 125),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1897 u33 33) u53 53),Z7073,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7759 u118 118) u119 119),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z5031⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5265,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1218 32),(R Z6570 u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u41 Z2204 41),(R (R Z7345 u89 89) u101 101),(R u41 Z2204 41),(R u41 Z2204 41)⟩,Z3452⟩,⟨⟨Z382,Z5658,Z382,Z382⟩,⟨(R u96 Z1450 96),Z6796,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2404 48),(R Z7483 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3680⟩,⟨⟨(R Z643 u9 9),Z5958,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1658 96),Z6956,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u51 Z2794 51),(R Z7604 u125 125),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z4812⟩,⟨⟨(R u51 Z945 51),(R Z6278 u119 119),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1968,Z7097,Z1968,Z1968⟩,⟨Z3225,(R (R Z7793 u119 119) u125 125),Z3225,Z3225⟩,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5132,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1024 116),Z6364,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z2025 u101 101),Z7134,(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3319⟩,⟨⟨Z286,Z5375,Z286,Z286⟩,⟨(R u10 Z1313 10),(R (R Z6688 u118 118) u125 125),(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u48 Z2261 48),(R (R Z7394 u119 119) u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3514⟩,⟨⟨Z519,Z5745,Z519,Z519⟩,⟨(R u96 Z1548 96),(R Z6837 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2466 48),Z7522,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3828⟩,⟨⟨Z695,Z6048,Z695,Z695⟩,⟨(R Z1787 u33 33),(R Z6996 u118 118),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2991,(R (R Z7696 u89 89) u125 125),Z2991,Z2991⟩,Z4924⟩⟩,⟨⟨⟨Z159,Z5178,Z159,Z159⟩,⟨Z1095,(R Z6436 u119 119),Z1095,Z1095⟩,⟨(R u112 Z2065 112),(R Z7168 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3359⟩,⟨⟨Z308,Z5501,Z308,Z308⟩,⟨Z1374,Z6732,Z1374,Z1374⟩,⟨(R u41 Z2308 41),Z7421,(R u41 Z2308 41),(R u41 Z2308 41)⟩,Z3578⟩,⟨⟨Z550,Z5813,Z550,Z550⟩,⟨(R u96 Z1599 96),(R Z6860 u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2485 112),(R Z7558 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3866⟩,⟨⟨Z763,Z6116,Z763,Z763⟩,⟨Z1853,Z7054,Z1853,Z1853⟩,⟨(R Z3050 u115 115),(R (R Z7728 u89 89) u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4997⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5240,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u85 Z1177 85),(R (R Z6530 u89 89) u125 125),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u10 Z2156 10),(R Z7316 u119 119),(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3424⟩,⟨⟨(R Z351 u67 67),Z5621,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1414 32),Z6770,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2364 48),(R Z7456 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3644⟩,⟨⟨(R Z613 u74 74),Z5859,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1646 96),Z6918,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7588,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z4744⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z6240,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1928,Z7080,Z1928,Z1928⟩,⟨Z3158,(R (R Z7765 u119 119) u125 125),Z3158,Z3158⟩,Z5051⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5280,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u96 Z1229 96),(R Z6588 u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2232,Z7353,Z2232,Z2232⟩,Z3462⟩,⟨⟨Z403,Z5693,Z403,Z403⟩,⟨Z1466,(R Z6802 u119 119),Z1466,Z1466⟩,⟨(R u48 Z2409 48),(R Z7488 u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3701⟩,⟨⟨Z648,Z5979,Z648,Z648⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6962,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u51 Z2804 51),(R Z7610 u101 101),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z4848⟩,⟨⟨Z967,Z6288,Z967,Z967⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z7103 u119 119),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z3235,(R (R Z7809 u101 101) u118 118),Z3235,Z3235⟩,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5143,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1030 116),Z6392,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z7140 u118 118),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,Z3326⟩,⟨⟨Z290,Z5434,Z290,Z290⟩,⟨(R u10 Z1324 10),(R Z6708 u125 125),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u112 Z2275 112),(R Z7403 u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3533⟩,⟨⟨Z530,Z5785,Z530,Z530⟩,⟨(R u96 Z1558 96),(R Z6843 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2473 112),(R Z7530 u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3832⟩,⟨⟨(R Z723 u74 74),Z6064,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7001 u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z2998 u114 114),(R Z7702 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4932⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5186,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1121,(R Z6448 u125 125),Z1121,Z1121⟩,⟨(R u112 Z2074 112),(R Z7296 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3384⟩,⟨⟨Z318,Z5541,Z318,Z318⟩,⟨Z1394,(R Z6737 u89 89),Z1394,Z1394⟩,⟨Z2315,(R (R Z7436 u89 89) u101 101),Z2315,Z2315⟩,Z3614⟩,⟨⟨(R Z559 u67 67),Z5823,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1603 96),(R (R Z6877 u118 118) u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7562 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3872⟩,⟨⟨Z775,Z6133,Z775,Z775⟩,⟨(R u116 Z1860 116),(R Z7060 u101 101),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z3080 116),(R Z7733 u101 101),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z5007⟩⟩,⟨⟨⟨Z194,Z5257,Z194,Z194⟩,⟨(R u85 Z1188 85),(R Z6538 u101 101),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7324 u101 101),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3434⟩,⟨⟨Z356,Z5635,Z356,Z356⟩,⟨(R u32 Z1426 32),(R Z6782 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2378 112),(R Z7460 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3661⟩,⟨⟨Z618,Z5868,Z618,Z618⟩,⟨(R u96 Z1650 96),(R Z6935 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2754,Z7594,Z2754,Z2754⟩,Z4757⟩,⟨⟨Z920,Z6254,Z920,Z920⟩,⟨Z1933,Z7085,Z1933,Z1933⟩,⟨Z3181,(R Z7774 u101 101),Z3181,Z3181⟩,Z5058⟩⟩,⟨⟨⟨Z261,Z5287,Z261,Z261⟩,⟨(R u96 Z1241 96),(R Z6599 u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2237 u105 105),(R Z7361 u125 125),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3467⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z5706,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R Z1490 u21 21),Z6808,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2429 112),(R Z7493 u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3716⟩,⟨⟨Z656,(R Z6012 u118 118),Z656,Z656⟩,⟨Z1753,Z6968,Z1753,Z1753⟩,⟨(R Z2865 u52 52),(R Z7625 u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4871⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6306 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1978,(R Z7118 u89 89),Z1978,Z1978⟩,⟨(R Z3260 u125 125),(R (R (R Z7814 u101 101) u119 119) u125 125),(R Z3260 u125 125),(R Z3260 u125 125)⟩,Z5091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5105,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u52 52),(R Z6332 u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1993,(R Z7125 u89 89),Z1993,Z1993⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7850 u119 119) u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z272 u2 2),Z5305,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1255,(R (R Z6626 u101 101) u125 125),Z1255,Z1255⟩,⟨(R u48 Z2243 48),(R Z7369 u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3495⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5724,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1523 32),Z6815,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2435 112),(R Z7500 u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3762⟩,⟨⟨Z666,(R Z6028 u125 125),Z666,Z666⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6984 u89 89) u101 101),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2959,(R Z7631 u125 125),Z2959,Z2959⟩,Z4900⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5150,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u117 (R u85 Z1072 85) 117),Z6413,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R u48 Z2045 48),(R (R Z7148 u101 101) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3335⟩,⟨⟨Z296,Z5459,Z296,Z296⟩,⟨(R (R Z1354 u74 74) u89 89),Z6718,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2286 112),(R Z7410 u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3559⟩,⟨⟨(R Z538 u9 9),Z5800,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1575 32),(R Z6851 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2478 112),Z7537,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3854⟩,⟨⟨Z740,(R Z6084 u118 118),Z740,Z740⟩,⟨Z1825,(R (R Z7012 u101 101) u119 119),Z1825,Z1825⟩,⟨(R u51 Z3019 51),(R (R Z7710 u89 89) u101 101),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4981⟩⟩,⟨⟨⟨Z182,Z5203,Z182,Z182⟩,⟨(R u85 Z1129 85),(R (R Z6504 u89 89) u101 101),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R Z7306 u125 125),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,Z3397⟩,⟨⟨Z336,Z5562,Z336,Z336⟩,⟨Z1406,Z6745,Z1406,Z1406⟩,⟨(R (R (R Z2346 u101 101) u105 105) u125 125),Z7444,(R (R (R Z2346 u101 101) u105 105) u125 125),(R (R (R Z2346 u101 101) u105 105) u125 125)⟩,Z3620⟩,⟨⟨Z565,Z5831,Z565,Z565⟩,⟨(R u32 Z1628 32),Z6886,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u116 Z2672 116),(R Z7579 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3879⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6140 u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7069,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3109,(R Z7745 u101 101),Z3109,Z3109⟩,Z5025⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5262,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1212 32),Z6564,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2189,(R Z7331 u125 125),Z2189,Z2189⟩,Z3447⟩,⟨⟨Z378,Z5646,Z378,Z378⟩,⟨(R u96 Z1444 96),(R Z6792 u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2389 112),(R (R Z7479 u118 118) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3672⟩,⟨⟨Z633,(R Z5951 u125 125),Z633,Z633⟩,⟨(R u96 Z1655 96),Z6950,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7601 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4773⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6264 u101 101),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1948,Z7093,Z1948,Z1948⟩,⟨(R (R Z3208 u118 118) u125 125),(R (R Z7790 u118 118) u125 125),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5125,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,(R Z6348 u125 125),Z1018,Z1018⟩,⟨Z2010,(R Z7129 u101 101),Z2010,Z2010⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z282,Z5342,Z282,Z282⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6682 u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2255 48),(R (R Z7388 u118 118) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3505⟩,⟨⟨Z512,Z5733,Z512,Z512⟩,⟨(R u32 Z1534 32),(R (R Z6831 u89 89) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2460 48),(R (R Z7517 u89 89) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3816⟩,⟨⟨Z670,Z6042,Z670,Z670⟩,⟨(R u51 Z1775 51),(R Z6990 u89 89),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2984,(R (R Z7692 u89 89) u118 118),Z2984,Z2984⟩,Z4911⟩⟩,⟨⟨⟨Z141,Z5163,Z141,Z141⟩,⟨(R u117 (R u85 Z1084 85) 117),(R Z6420 u101 101),(R u117 (R u85 Z1084 85) 117),(R u117 (R u85 Z1084 85) 117)⟩,⟨(R u112 Z2058 112),(R Z7165 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3351⟩,⟨⟨Z300,Z5489,Z300,Z300⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6726 u118 118),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2303,(R Z7418 u118 118),Z2303,Z2303⟩,Z3572⟩,⟨⟨Z544,Z5810,Z544,Z544⟩,⟨(R u32 Z1579 32),(R Z6855 u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2482 112),(R Z7544 u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3862⟩,⟨⟨Z748,(R Z6100 u125 125),Z748,Z748⟩,⟨Z1848,(R Z7031 u119 119),Z1848,Z1848⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7725 u89 89) u118 118),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4989⟩⟩,⟨⟨⟨Z186,Z5230,Z186,Z186⟩,⟨Z1148,(R (R Z6520 u89 89) u119 119),Z1148,Z1148⟩,⟨(R u41 (R u10 Z2145 10) 41),Z7311,(R u41 (R u10 Z2145 10) 41),(R u41 (R u10 Z2145 10) 41)⟩,Z3418⟩,⟨⟨(R Z347 u67 67),Z5603,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1410 u89 89),Z6766,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2361 48),Z7451,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3637⟩,⟨⟨Z590,Z5845,Z590,Z590⟩,⟨(R u96 Z1643 96),(R Z6893 u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7585 u89 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3885⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6168 u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,(R Z7077 u118 118),Z1924,Z1924⟩,⟨(R Z3128 u57 57),(R (R Z7762 u118 118) u125 125),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z5037⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5266,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u32 Z1219 32),(R Z6572 u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u41 Z2205 41),(R (R Z7348 u89 89) u118 118),(R u41 Z2205 41),(R u41 Z2205 41)⟩,Z3455⟩,⟨⟨Z392,Z5679,Z392,Z392⟩,⟨(R u96 Z1452 96),Z6797,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2405 48),(R Z7484 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3688⟩,⟨⟨(R Z644 u9 9),Z5966,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1712,(R Z6958 u125 125),Z1712,Z1712⟩,⟨Z2795,(R (R Z7607 u101 101) u118 118),Z2795,Z2795⟩,Z4821⟩,⟨⟨(R u51 Z946 51),Z6282,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R Z1971 u101 101) u118 118),Z7098,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z3226,(R Z7795 u125 125),Z3226,Z3226⟩,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5137,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1025 116),(R Z6370 u101 101),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z2026 u101 101) u119 119),Z7135,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,Z3321⟩,⟨⟨Z287,Z5385,Z287,Z287⟩,⟨(R u10 Z1315 10),(R Z6692 u119 119),(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u112 Z2269 112),(R Z7400 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3527⟩,⟨⟨Z520,Z5746,Z520,Z520⟩,⟨(R u96 Z1549 96),(R (R Z6838 u89 89) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2467 48),(R Z7523 u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3829⟩,⟨⟨Z706,Z6050,Z706,Z706⟩,⟨Z1796,(R Z6997 u119 119),Z1796,Z1796⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7697 u89 89) u101 101),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4926⟩⟩,⟨⟨⟨Z161,Z5183,Z161,Z161⟩,⟨Z1108,Z6440,Z1108,Z1108⟩,⟨(R u112 Z2070 112),(R (R Z7169 u119 119) u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3372⟩,⟨⟨Z309,Z5505,Z309,Z309⟩,⟨Z1375,Z6733,Z1375,Z1375⟩,⟨(R u41 Z2312 41),(R Z7422 u125 125),(R u41 Z2312 41),(R u41 Z2312 41)⟩,Z3579⟩,⟨⟨Z551,Z5814,Z551,Z551⟩,⟨(R u96 Z1600 96),(R (R Z6862 u101 101) u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2487 112),(R Z7559 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3868⟩,⟨⟨Z764,(R Z6126 u89 89),Z764,Z764⟩,⟨(R u116 Z1854 116),Z7055,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3075,(R (R (R Z7729 u89 89) u119 119) u125 125),Z3075,Z3075⟩,Z4998⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5242,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1180,(R (R Z6532 u89 89) u125 125),Z1180,Z1180⟩,⟨Z2176,(R Z7319 u125 125),Z2176,Z2176⟩,Z3427⟩,⟨⟨(R Z352 u67 67),Z5624,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),(R Z6778 u125 125),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2375 112),(R Z7457 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3651⟩,⟨⟨(R Z614 u74 74),Z5862,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1647 96),Z6922,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2748,(R Z7589 u101 101),Z2748,Z2748⟩,Z4746⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6242,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1930,(R Z7081 u125 125),Z1930,Z1930⟩,⟨Z3163,(R (R Z7771 u101 101) u118 118),Z3163,Z3163⟩,Z5053⟩⟩,⟨⟨⟨Z247,Z5281,Z247,Z247⟩,⟨(R u96 Z1235 96),Z6592,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2233,(R Z7354 u101 101),Z2233,Z2233⟩,Z3463⟩,⟨⟨Z404,Z5694,Z404,Z404⟩,⟨Z1473,Z6804,Z1473,Z1473⟩,⟨(R u48 Z2410 48),(R Z7490 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3703⟩,⟨⟨Z650,(R Z5986 u89 89),Z650,Z650⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6963 u101 101),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u51 Z2805 51),(R (R Z7611 u101 101) u125 125),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z4854⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6290 u125 125),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1975 u101 101) u118 118),Z7104,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z3236,(R (R Z7810 u101 101) u118 118),Z3236,Z3236⟩,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5144,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1031 116),(R Z6398 u125 125),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2038 48),(R Z7141 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3327⟩,⟨⟨Z291,Z5436,Z291,Z291⟩,⟨(R u10 Z1327 10),(R Z6710 u125 125),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2279 112),(R Z7406 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3540⟩,⟨⟨Z531,Z5788,Z531,Z531⟩,⟨(R u96 Z1559 96),(R Z6844 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2474 112),(R Z7531 u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3842⟩,⟨⟨Z724,Z6066,Z724,Z724⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7004 u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2999,(R Z7703 u89 89),Z2999,Z2999⟩,Z4942⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5189,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u85 Z1122 85),(R Z6494 u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2076 112),Z7297,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3392⟩,⟨⟨Z320,Z5554,Z320,Z320⟩,⟨Z1395,Z6738,Z1395,Z1395⟩,⟨(R (R (R Z2342 u101 101) u105 105) u125 125),(R (R Z7439 u89 89) u118 118),(R (R (R Z2342 u101 101) u105 105) u125 125),(R (R (R Z2342 u101 101) u105 105) u125 125)⟩,Z3615⟩,⟨⟨(R Z560 u67 67),Z5826,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1604 96),(R Z6878 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7563 u119 119) u125 125),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3874⟩,⟨⟨Z777,Z6134,Z777,Z777⟩,⟨Z1866,(R Z7063 u118 118),Z1866,Z1866⟩,⟨(R u116 Z3086 116),(R Z7736 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z5014⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5258,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,(R Z6552 u118 118),Z1191,Z1191⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z7327 u118 118),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3437⟩,⟨⟨Z359,Z5636,Z359,Z359⟩,⟨(R u32 Z1430 32),Z6783,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2385 112),(R (R Z7463 u101 101) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3665⟩,⟨⟨Z621,Z5870,Z621,Z621⟩,⟨(R u96 Z1651 96),(R Z6945 u125 125),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7595,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z4758⟩,⟨⟨Z923,Z6256,Z923,Z923⟩,⟨Z1934,Z7086,Z1934,Z1934⟩,⟨Z3182,(R (R Z7775 u101 101) u125 125),Z3182,Z3182⟩,Z5060⟩⟩,⟨⟨⟨Z262,Z5293,Z262,Z262⟩,⟨(R u96 Z1242 96),(R Z6600 u125 125),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2238 u105 105),(R Z7362 u101 101),(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3488⟩,⟨⟨(R u10 Z471 10),Z5707,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1500 85),Z6809,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2431 112),(R Z7496 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3756⟩,⟨⟨Z658,(R Z6014 u119 119),Z658,Z658⟩,⟨Z1756,Z6969,Z1756,Z1756⟩,⟨(R Z2866 u52 52),(R (R Z7626 u118 118) u125 125),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4875⟩,⟨⟨Z989,Z6310,Z989,Z989⟩,⟨Z1988,(R Z7119 u89 89),Z1988,Z1988⟩,⟨(R (R Z3261 u119 119) u125 125),(R (R Z7817 u101 101) u125 125),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩,Z5093⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23777 ok23777)
