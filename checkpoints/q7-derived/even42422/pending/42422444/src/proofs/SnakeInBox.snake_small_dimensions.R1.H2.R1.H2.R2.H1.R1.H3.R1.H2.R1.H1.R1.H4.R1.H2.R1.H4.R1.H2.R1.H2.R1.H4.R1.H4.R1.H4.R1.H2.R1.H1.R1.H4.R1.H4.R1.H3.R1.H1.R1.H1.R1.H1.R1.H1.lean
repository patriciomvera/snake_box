import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s44604 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3318163) (lf 5503336490) (lf 1335443)) (node (lf 59926403915789) (lf 954870335466537012) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 7822347328837284118582) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 9224434963340837355532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 97316511015053) (lf 900809545336029200) (lf 1126007667170099268) (lf 97316511015053)) (node (lf 1378133375436881971) (lf 954875284275494988) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439662223) (lf 91262820859937) (lf 122609439662223) (lf 122609439662223)) (node (lf 16644735156) (lf 1044913185855520782) (lf 16644735156) (lf 16644735156))) (node (node (lf 50031738740763) (lf 918823944650850332) (lf 50031738740763) (lf 50031738740763)) (node (lf 67623924883483) (lf 7526983229984559317008) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401673) (lf 7305604282303086018568) (lf 5973401673) (lf 5973401673)) (node (lf 14093889002892771967038) (lf 9224110711864247484442) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 160531650773029) (lf 981877088682983464) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564849) (lf 7600815249972386922526) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 5682263784414951669772) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 7453367401470543560740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 1126008766681628714) (lf 92919001391241)) (node (lf 26941189349415) (lf 927848737836482614) (lf 26941189349415) (lf 26941189349415)) (node (lf 59929625468997) (lf 9372081028500401651824) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 7231862345302922264590) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 1135014318145765392) (lf 1062960569982271562) (lf 1269907)) (node (lf 12685058213) (lf 1080977173353726030) (lf 12685058213) (lf 12685058213)) (node (lf 5436448785) (lf 127550328553505) (lf 5436448785) (lf 5436448785)) (node (lf 2040041) (lf 738671706104954900) (lf 2040041) (lf 2040041))) (node (node (lf 85837127663781805736280084) (lf 756694358199435294) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 6198817661073102192664) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 7453232278088559411208) (lf 16711885001) (lf 16711885001)) (node (lf 2105585) (lf 891797393312727066) (lf 2105585) (lf 2105585))) (node (node (lf 100066833784994) (lf 900827139401121836) (lf 100066833784994) (lf 100066833784994)) (node (lf 178126521466949) (lf 7600869293167915466782) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587355) (lf 9224065668171392303116) (lf 17114587355) (lf 17114587355)) (node (lf 3359035) (lf 1071946878650302500) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112710479126669) (lf 3506553) (lf 1044942872669356082) (lf 112710479126669)) (node (lf 131404458745999) (lf 918841538850160698) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323533) (lf 725164211931660302) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017433774) (lf 78068681359374) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 954862087250813074) (lf 878304192119652376) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499303) (lf 1080981569252753494) (lf 1499303) (lf 1499303)) (node (lf 5839167571) (lf 5682227753418909384712) (lf 5839167571) (lf 5839167571)) (node (lf 8523833435) (lf 1125981278890704916) (lf 8523833435) (lf 8523833435))) (node (node (lf 8117414157133615939724) (lf 927848736225869854) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 9371702677753190219800) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139083) (lf 909801896485994504) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490065) (lf 8707773014585280905242) (lf 3490065) (lf 3490065))) (node (node (lf 92919941079177) (lf 1144021519279570988) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 7822203205952626606120) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 8781397853597086302220) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342661) (lf 891803990382493734) (lf 3342661) (lf 3342661)))) (node (node (node (lf 113810124972175) (lf 3506559) (lf 129749620506674) (lf 113810124972175)) (node (lf 7583703057) (lf 954873083104755784) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556239) (lf 141297579606042) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057660081) (lf 1125977980355887118) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573015638421438472) (lf 1144003925751349272) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12416622745) (lf 1135039060579942512) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573102740) (lf 7305550239107557474312) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 14020102025499227422780) (lf 891794095583313940) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 122608365592719) (lf 810740302842593320) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325175) (lf 9297978754052024352796) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 8781559980984648679432) (lf 8389369947) (lf 8389369947)) (node (lf 3522845) (lf 882795691481841700) (lf 3522845) (lf 3522845))) (node (node (lf 8560081976655523119240) (lf 1080959579020197934) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 7527109346167288709164) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 7305793435686459179020) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457359) (lf 8781541983078813581350) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 319497) (lf 3473761) (lf 137447141163050) (lf 319497)) (node (lf 130304007577765) (lf 1080962877555081268) (lf 130304007577765) (lf 130304007577765)) (node (lf 181425459019851) (lf 9372026953419035902006) (lf 181425459019851) (lf 181425459019851)) (node (lf 1639378441600868396) (lf 6125012664882062114830) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 114910844559503) (lf 927831143100301328) (lf 9224434994127162933316) (lf 114910844559503)) (node (lf 33538661834773) (lf 1080976071694614604) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191291231262545068174) (lf 91264968343585) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16711868599) (lf 8707908115977032499214) (lf 16711868599) (lf 16711868599))) (node (node (lf 120407194837147) (lf 954852741669879836) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001528610971) (lf 8855148803294062952464) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 738665109035188232) (lf 8120901717) (lf 8120901717)) (node (lf 140204578824383) (lf 747682206042079258) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 810742502202319010) (lf 1116985077504344104) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1548449) (lf 9297915704756752678942) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 666609714020384780) (lf 6376087639) (lf 6376087639)) (node (lf 3326251) (lf 9224254832549881741348) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92369178460297) (lf 3408241) (lf 1126010965704917034) (lf 92369178460297)) (node (lf 25841409253391) (lf 981884785264377910) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 725164211529007112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 8560027918612425900046) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801155093) (lf 878287699444989976) (lf 9224434997425697816650) (lf 46732801155093)) (node (lf 1499191) (lf 1144027565989544014) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 137447611514930) (lf 14027448525) (lf 14027448525)) (node (lf 16712016057) (lf 747678905359712276) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914386186389) (lf 783715955963707422) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107741) (lf 6862900447727854010392) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 8781397851398063046664) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 1062934181702942746) (lf 3449251) (lf 3449251))) (node (node (lf 31338833174565) (lf 927848737165393964) (lf 31338833174565) (lf 31338833174565)) (node (lf 116561655931074) (lf 8855274911780210950174) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967038111) (lf 7305649320498383061004) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 9224434976534976888868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112160656195725) (lf 3375485) (lf 909835981346619442) (lf 112160656195725)) (node (lf 1071961176731410574) (lf 981886984287633466) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130306960629901) (lf 1071934785297694734) (lf 130306960629901) (lf 130306960629901)) (node (lf 111225898279995991999184944) (lf 78070828843022) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12282224793) (lf 918841536568459288) (lf 12282224793) (lf 12282224793)) (node (lf 3825655833) (lf 1135024766928781398) (lf 3825655833) (lf 3825655833)) (node (lf 48933972369477) (lf 630578717978099720) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204713140443) (lf 81369363791892) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10551960966121102983182) (lf 981874339568369694) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 4228309039) (lf 7822320290746845429784) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 1071931485487251464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375385) (lf 1062934181703204890) (lf 3375385) (lf 3375385))) (node (node (lf 101716168335497) (lf 900815593925050414) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 7600959370658021179432) (lf 57730333745223) (lf 57730333745223)) (node (lf 1826977) (lf 909804095509184524) (lf 1826977) (lf 1826977)) (node (lf 3162443) (lf 1062940778772709414) (lf 3162443) (lf 3162443)))) (node (node (node (lf 113260302041231) (lf 734172510832263184) (lf 1071986461069115442) (lf 113260302041231)) (node (lf 16174686383) (lf 981894680869027912) (lf 16174686383) (lf 16174686383)) (node (lf 100949364644900102929465358) (lf 1125984577425514522) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107209818288) (lf 8560172033800502018062) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268876937) (lf 878294296783290396) (lf 10268876937) (lf 10268876937)) (node (lf 16711622809) (lf 1144050655733727352) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656897094) (lf 8707502788712033533960) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 16980599005) (lf 8781559987581718446100) (lf 16980599005) (lf 16980599005))) (node (node (lf 270365) (lf 837761900606865448) (lf 270365) (lf 270365)) (node (lf 9371806279240076607646) (lf 8043681221830785957916) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820701) (lf 8707908112678497615880) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 1044925280483098660) (lf 3473695) (lf 3473695))) (node (node (lf 32438747504683) (lf 1135014320159031342) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455598217) (lf 7379508373079091216430) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621357445551554600) (lf 9224254819355742208012) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391829) (lf 9224281855247157641254) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 581671) (lf 3211625) (lf 1044942872669356074) (lf 581671)) (node (lf 130303739076749) (lf 1144013272338382900) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860459299010) (lf 8043735291414593568844) (lf 119860459299010) (lf 119860459299010)) (node (lf 139104396091565) (lf 7453178238191565750286) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114910844559497) (lf 963859940119330832) (lf 9224281872839343685702) (lf 114910844559497)) (node (lf 93089501971846011145191444) (lf 1144026466477916236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8781650092016033906830) (lf 1044926379994693665) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16644751542) (lf 9224443971639603740686) (lf 16644751542) (lf 16644751542))) (node (node (lf 837756402579759250) (lf 981874339434151964) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 137451571470490) (lf 6862963493724590800912) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901657) (lf 738665111182671880) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099197104318) (lf 882790193923702810) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368103) (lf 1144021519011135528) (lf 1368103) (lf 1368103)) (node (lf 9445588753034933305504) (lf 7822194193255813709854) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 8781316788803793485836) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 8781541981979301953572) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155085) (lf 3506545) (lf 137447141425194) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1116992774085738550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082829) (lf 1044909888998539272) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735759) (lf 7231871352502177021966) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 86321931657363) (lf 878294296514854936) (lf 1126029657402867794) (lf 86321931657363)) (node (lf 11437260579666835947558) (lf 1080980469741125716) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14027432137) (lf 1062957271447273505) (lf 14027432137) (lf 14027432137)) (node (lf 16711884985) (lf 8707610881700160389140) (lf 16711884985) (lf 16711884985))) (node (node (lf 121508719730843) (lf 819744752982736926) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091067) (lf 8855148807692109463576) (lf 16980091067) (lf 16980091067)) (node (lf 51133398212635) (lf 891787497708011528) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 882790194863439898) (lf 3178765) (lf 3178765))) (node (node (lf 57727649128485) (lf 963877534184423468) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 9371909846634584522782) (lf 5302198343) (lf 5302198343)) (node (lf 9371950412022486253726) (lf 8707601870102859120652) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3473729) (lf 891803990382428198) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171471) (lf 3473789) (lf 1071965570347876402) (lf 1171471)) (node (lf 3288719401) (lf 1116994973108994106) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132620) (lf 747686059164614682) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107241) (lf 1125977980355821582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429905055) (lf 954870333587488792) (lf 14429905055) (lf 14429905055)) (node (lf 3825541145) (lf 1117012565295038554) (lf 3825541145) (lf 3825541145)) (node (lf 12544200349672429617172) (lf 630578720125583368) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 139654890217690) (lf 1125981278890770452) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 10671579279) (lf 1116982328389730334) (lf 10671579279) (lf 10671579279)) (node (lf 8523341871) (lf 9371702679952213475356) (lf 8523341871) (lf 8523341871)) (node (lf 999920078253801626) (lf 882780299258789896) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522841) (lf 747687700915863588) (lf 3522841) (lf 3522841))) (node (node (lf 128104984289445) (lf 927837191689322542) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 9298086847040151207976) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777873) (lf 1125976880844193804) (lf 1777873) (lf 1777873)) (node (lf 3342667) (lf 7453367402570055188518) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1187857) (lf 878294295977984016) (lf 8707755023276515573828) (lf 1187857)) (node (lf 11879653521) (lf 1117002669690388552) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967751) (lf 90163309215777) (lf 131405666967751) (lf 131405666967751)) (node (lf 1007667) (lf 8560181040999756775438) (lf 1007667) (lf 1007667))) (node (node (lf 14563877001) (lf 878297595318222876) (lf 14563877001) (lf 14563877001)) (node (lf 67624059232307) (lf 6346364587667236257808) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384967) (lf 6051198663690790535176) (lf 14564384967) (lf 14564384967)) (node (lf 16980484285) (lf 8781713109969049321492) (lf 16980484285) (lf 16980484285))) (node (node (lf 1319069) (lf 918826693899681832) (lf 1319069) (lf 1319069)) (node (lf 1056831) (lf 9298086840443081441308) (lf 1056831) (lf 1056831)) (node (lf 14832853205) (lf 6051171644292049518604) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 891802890870865956) (lf 3195173) (lf 3195173))) (node (node (lf 163831125229611) (lf 878304193998700596) (lf 163831125229611) (lf 163831125229611)) (node (lf 128107132035209) (lf 9371873826633658515502) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 909804096046317580) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424599) (lf 1125991174495682598) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 22541666230281) (lf 3244397) (lf 108857154650154) (lf 22541666230281)) (node (lf 1062946280693858444) (lf 900827140072210486) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132458688581) (lf 9372081009808703979598) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573168812) (lf 9224065669270903930894) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 7674638256168252850312) (lf 1080953530431176720) (lf 1126008766681727046) (lf 7674638256168252850312)) (node (lf 101716973625493) (lf 963883580894396494) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965263) (lf 108856349179937) (lf 7583965263) (lf 7583965263)) (node (lf 1693423836756508728) (lf 8707556838504631844884) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 981886983952621714) (lf 1134996726765027356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124077) (lf 9297933711458680799248) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 747672307753074696) (lf 14564384921) (lf 14564384921)) (node (lf 1056881) (lf 1062934181702877210) (lf 1056881) (lf 1056881))) (node (node (lf 3691372583) (lf 819749701120606252) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 6641611579735509680158) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 693631311784656908) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 8781559996377811468324) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 1126030756914511914) (lf 42334217805837)) (node (lf 131403519221903) (lf 1144021519950659638) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793849485) (lf 738667307118895116) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654084813006) (lf 8560036925811680657422) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 117110136316053) (lf 878297595049787416) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515703) (lf 1135023667417153620) (lf 1515703) (lf 1515703)) (node (lf 14027399313) (lf 1071967769371164705) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 909808493555695636) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 121508719730829) (lf 900827138461597726) (lf 121508719730829) (lf 121508719730829)) (node (lf 12684992669) (lf 7527028270378879615000) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 1071931485487185928) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375377) (lf 891797394118197274) (lf 3375377) (lf 3375377))) (node (node (lf 89464347826477860678582308) (lf 1116987276527599660) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 113263121064130) (lf 9372026940224896368670) (lf 113263121064130) (lf 113263121064130)) (node (lf 761889) (lf 7231871351402665394188) (lf 761889) (lf 761889)) (node (lf 3178821) (lf 1062940778772643878) (lf 3178821) (lf 3178821)))) (node (node (node (lf 43433863553039) (lf 3383707) (lf 1062960569982206002) (lf 43433863553039)) (node (lf 3288702993) (lf 918844286085726280) (lf 3288702993) (lf 3288702993)) (node (lf 44535523106831) (lf 891801247240732698) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192074417) (lf 78070828908558) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117659959279768) (lf 1080953530968047640) (lf 117659959279768) (lf 117659959279768)) (node (lf 12416639145) (lf 1144034163059310682) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 6124958618387998687240) (lf 14832804037) (lf 14832804037)) (node (lf 139654822838458) (lf 8560172037099036901396) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 122606218076303) (lf 774711505823563816) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 6862972507520915324956) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331803290) (lf 8560181037701221892104) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3391773) (lf 747687703600218148) (lf 3391773) (lf 3391773))) (node (node (lf 128104984289417) (lf 963865988708352046) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 9371909852132142661672) (lf 128106595147973) (lf 128106595147973)) (node (lf 1597603) (lf 76971317280780) (lf 1597603) (lf 1597603)) (node (lf 3457357) (lf 8781532975879558823974) (lf 3457357) (lf 3457357)))) (node (node (node (lf 82209907429036952849072140) (lf 810737552788455440) (lf 8707773037675025088580) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 1144024269602144328) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 90165456699425) (lf 113813078204559) (lf 113813078204559)) (node (lf 16711852213) (lf 8560199055398266290190) (lf 16711852213) (lf 16711852213))) (node (node (lf 1269787) (lf 837759151358033948) (lf 1269787) (lf 1269787)) (node (lf 67624193450027) (lf 6198817656675055681552) (lf 67624193450027) (lf 67624193450027)) (node (lf 1827031) (lf 7231790284410349322248) (lf 1827031) (lf 1827031)) (node (lf 14093889002893577404510) (lf 7231862351899992031258) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 1368227) (lf 954855490918711336) (lf 1368227) (lf 1368227)) (node (lf 401441) (lf 9372080982320913285148) (lf 401441) (lf 401441)) (node (lf 14832804045) (lf 7305550241306580729868) (lf 14832804045) (lf 14832804045)) (node (lf 3326245) (lf 1062939679261081636) (lf 3326245) (lf 3326245))) (node (node (lf 59926403964965) (lf 918841538447507508) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 9371909855430677545006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957033337000) (lf 1125976880844521484) (lf 131957033337000) (lf 131957033337000)) (node (lf 3359067) (lf 9224443984833743274022) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1597587) (lf 3375457) (lf 127550328553514) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 963869287243235380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 50033081294923) (lf 9298086854736732602422) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 7305577264003856629774) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114908697059469) (lf 900827137522073616) (lf 8707908145663846449220) (lf 114908697059469)) (node (lf 1482805) (lf 963882481382768716) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 91270270042150) (lf 131405532684431) (lf 131405532684431)) (node (lf 16913170612) (lf 1062927584633438222) (lf 16913170612) (lf 16913170612))) (node (node (lf 1270064576834273307) (lf 918841536836894748) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 94905178124558541550665754) (lf 7822131135164449013776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 8559982879317617229832) (lf 8120901719) (lf 8120901719)) (node (lf 17114816751) (lf 747682203894595610) (lf 17114816751) (lf 17114816751))) (node (node (lf 160532187643941) (lf 981891932425502760) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564833) (lf 7822176178857304195102) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 6051198665889813790732) (lf 16980353181) (lf 16980353181)) (node (lf 3195179) (lf 882795692421578788) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 111056177938474) (lf 110511187435657)) (node (lf 26941189349391) (lf 954863187500105782) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551661581) (lf 88521021857818) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574799) (lf 7305649321597894688782) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 1144003925214478352) (lf 1126010965704982602) (lf 1220629)) (node (lf 12685058197) (lf 1117005968225271886) (lf 12685058197) (lf 12685058197)) (node (lf 7583965257) (lf 130849266090017) (lf 7583965257) (lf 7583965257)) (node (lf 2040025) (lf 7231862348601457147924) (lf 2040025) (lf 2040025))) (node (node (lf 85837127663781805736280076) (lf 878294296917508126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 6346391613663047041048) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 747672310437429256) (lf 14564270233) (lf 14564270233)) (node (lf 3187075) (lf 909811792090644506) (lf 3187075) (lf 3187075))) (node (node (lf 100067236438178) (lf 918828892922937388) (lf 100067236438178) (lf 100067236438178)) (node (lf 117111747322053) (lf 7896017198347805163550) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 738667307521572876) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 1125990074984054820) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112711552868493) (lf 3539321) (lf 1062957271447273522) (lf 112711552868493)) (node (lf 855780697969049742) (lf 927843788759089210) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306960629957) (lf 738668412871671822) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 882783596853936142) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519248530) (lf 900809545872900120) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515577) (lf 1080981571400237142) (lf 1515577) (lf 1515577)) (node (lf 6107603027) (lf 6051162634893771505672) (lf 6107603027) (lf 6107603027)) (node (lf 8523833403) (lf 882786895388885012) (lf 8523833403) (lf 8523833403))) (node (node (lf 8117414157133615890572) (lf 954852741804097566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341807) (lf 6862963498122637312024) (lf 4228341807) (lf 4228341807)) (node (lf 121510733373595) (lf 74772294025224) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522833) (lf 8781559990880253329434) (lf 3522833) (lf 3522833))) (node (node (lf 128104447402149) (lf 810743601377476654) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 9297942731852075089960) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 76969169731596) (lf 1827037) (lf 1827037)) (node (lf 3424585) (lf 909818389160411174) (lf 3424585) (lf 3424585)))) (node (node (node (lf 113811198713999) (lf 3539327) (lf 130849266352178) (lf 113811198713999)) (node (lf 11879702701) (lf 954873085252239432) (lf 11879702701) (lf 11879702701)) (node (lf 61028197523471) (lf 1044923634571608090) (lf 61028197523471) (lf 61028197523471)) (node (lf 132506789224625) (lf 7305793436785970806798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028833030774804) (lf 734173611149213724) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16711622837) (lf 1144046257687216240) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 7453124191697502322696) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 8781541973183208931348) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627843104910) (lf 878300894658461736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 9371765730346996776988) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 1044909887320637448) (lf 6241869853) (lf 6241869853)) (node (lf 3359007) (lf 891802890870800420) (lf 3359007) (lf 3359007))) (node (node (lf 8560118005452542083208) (lf 1080971124630487086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 7527172396562072010796) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 7453367388276404027404) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539279) (lf 909818389697478694) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 581641) (lf 3490145) (lf 891820483057057834) (lf 581641)) (node (lf 130304007577741) (lf 1116991674574110772) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416455883) (lf 8043681238323460374586) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639371844329504812) (lf 693632410759413774) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 97316510998665) (lf 927848735286345744) (lf 909835981883523142) (lf 97316510998665)) (node (lf 29140480991253) (lf 1117004868713644108) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781587041621250719886) (lf 91270270304294) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114521783) (lf 8781695092272004923406) (lf 17114521783) (lf 17114521783))) (node (node (lf 120407060603027) (lf 954870333855924252) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222637210) (lf 9297870661063897497616) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385241) (lf 7231862342004387381256) (lf 5973385241) (lf 5973385241)) (node (lf 17114718431) (lf 8781397861293667696666) (lf 17114718431) (lf 17114718431))) (node (node (lf 94569275629730) (lf 1134999476013858856) (lf 94569275629730) (lf 94569275629730)) (node (lf 1515697) (lf 6862963501421172195358) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 7231790286609372577804) (lf 6376087631) (lf 6376087631)) (node (lf 3391789) (lf 891802891676336164) (lf 3391789) (lf 3391789)))) (node (node (node (lf 109961364504713) (lf 3441009) (lf 127550328815658) (lf 109961364504713)) (node (lf 61026049810471) (lf 981891933365026870) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 738665108095639560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740367253582) (lf 8707601871202370748430) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 46732801187861) (lf 734173610880778264) (lf 1071984262045827154) (lf 46732801187861)) (node (lf 31339772796967) (lf 963886879429279828) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448521) (lf 891820483057057825) (lf 14027448521) (lf 14027448521)) (node (lf 16711884985) (lf 7231871355800711905300) (lf 16711884985) (lf 16711884985))) (node (node (lf 121506572230805) (lf 878297595452440606) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107381) (lf 7526983234382605828120) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278219) (lf 9224119709167897591816) (lf 51133398278219) (lf 51133398278219)) (node (lf 3482023) (lf 1071941381091901466) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 954857689941966892) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924366530) (lf 9297996769550045495326) (lf 116561924366530) (lf 116561924366530)) (node (lf 17114587343) (lf 7453223273088327909388) (lf 17114587343) (lf 17114587343)) (node (lf 3375425) (lf 9224443983734231646244) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112161729937549) (lf 3391869) (lf 108857154650162) (lf 112161729937549)) (node (lf 1071961176664227982) (lf 981891933633462330) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132676) (lf 1044916484390002708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225898279995991998988336) (lf 1044913185855193102) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14429708441) (lf 927831143637172248) (lf 14429708441) (lf 14429708441)) (node (lf 3825639465) (lf 1144031964036055126) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 7231754255613330292744) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204713140411) (lf 1044916484390141972) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10551960982613844549658) (lf 981891931754414110) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228309023) (lf 9372062965723380514840) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356763) (lf 1125974681821003784) (lf 138003676356763) (lf 138003676356763)) (node (lf 3408153) (lf 1125984577425915930) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160359) (lf 900827139535339566) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 7822338313941447966760) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 76971317215244) (lf 1810649) (lf 1810649)) (node (lf 3195211) (lf 1071947978161668134) (lf 3195211) (lf 3195211)))) (node (node (node (lf 113261375783055) (lf 734173610343907344) (lf 1126029657402867762) (lf 113261375783055)) (node (lf 11879686313) (lf 981894683016511560) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929432590) (lf 1125988427864424474) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818464106941382832) (lf 8707745986390446866446) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393365) (lf 774708756574732316) (lf 12416393365) (lf 12416393365)) (node (lf 9150418326558640242840) (lf 1144052854756982908) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1540282755513507922) (lf 8781289765007005958152) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 16980598973) (lf 9224281845351552991252) (lf 16980598973) (lf 16980598973))) (node (node (lf 270361) (lf 878304193193394216) (lf 270361) (lf 270361)) (node (lf 516153) (lf 7822338307344378200092) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 8781695088973470040072) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 1071946878649974820) (lf 3490079) (lf 3490079))) (node (node (lf 1342104577880981547) (lf 1144009973803499566) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128107668906181) (lf 7822239238048180518958) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598065704) (lf 891789697536802828) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424597) (lf 1044926379995054118) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1122313) (lf 3228009) (lf 1062957271447273514) (lf 1122313)) (node (lf 130304812884109) (lf 1144021519816441908) (lf 130304812884109) (lf 130304812884109)) (node (lf 119860593516738) (lf 9298113888429124780108) (lf 119860593516738) (lf 119860593516738)) (node (lf 132507057627309) (lf 693632413443768334) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6493974569610265067656) (lf 963877532305375248) (lf 1044943972181098566) (lf 6493974569610265067656)) (node (lf 11363464596172608782372) (lf 1144026468625399884) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1712209) (lf 3355787297) (lf 1712209) (lf 1712209)) (node (lf 17047404726) (lf 693635709831168020) (lf 17047404726) (lf 17047404726))) (node (node (lf 981871590655615122) (lf 981891931620196380) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 137451705688218) (lf 7527046280379342618640) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384981) (lf 8560027915313891016712) (lf 14564384981) (lf 14564384981)) (node (lf 1056895) (lf 891797393312661530) (lf 1056895) (lf 1056895))) (node (node (lf 30239724216359) (lf 783720904101576748) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 7895981169550786134046) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 9224038646573628030988) (lf 8523604055) (lf 8523604055)) (node (lf 3277107) (lf 909817290185850916) (lf 3277107) (lf 3277107)))) (node (node (node (lf 24740957921293) (lf 3539313) (lf 1071984262045827114) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 1135007172595253302) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871749) (lf 666609719321985036) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735727) (lf 7305658328797149446158) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339626131) (lf 774708756306296856) (lf 1126030756914511954) (lf 99516339626131)) (node (lf 1396149973103861798) (lf 1080980471888609364) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 16174948557) (lf 108862456348742) (lf 16174948557) (lf 16174948557)) (node (lf 2056315) (lf 8781397857995132813332) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 837759151492251678) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 9297870665461944008728) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905995) (lf 909801896485928968) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 8707745992987516633114) (lf 3244301) (lf 3244301))) (node (node (lf 57728185999397) (lf 981879287706239020) (lf 57728185999397) (lf 57728185999397)) (node (lf 5839118407) (lf 8855419026968287068190) (lf 5839118407) (lf 5839118407)) (node (lf 778333) (lf 8781388846397831544844) (lf 778333) (lf 778333)) (node (lf 3506497) (lf 909818389160345638) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2080514063) (lf 3506557) (lf 1126008766681628722) (lf 2080514063)) (node (lf 3288719377) (lf 1135009371618508858) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 88521021145114) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107217) (lf 882783596854001678) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100066162573458) (lf 963859940656201752) (lf 100066162573458) (lf 100066162573458)) (node (lf 8120639529) (lf 1117012567442522202) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 8559919828922833928200) (lf 14564368581) (lf 14564368581)) (node (lf 139654890217658) (lf 7305793440084505690132) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 12819095707) (lf 1134996726899245086) (lf 12819095707) (lf 12819095707)) (node (lf 8523341855) (lf 6862963500321660567580) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051418) (lf 8560172030501967134728) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3293467) (lf 747687701452734500) (lf 3293467) (lf 3293467))) (node (node (lf 101716168319113) (lf 927848737299611694) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 9371873823335123632168) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777825) (lf 882782497342373900) (lf 1777825) (lf 1777825)) (node (lf 3375437) (lf 882796791933206566) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9346855575561) (lf 774708755769425936) (lf 8781541999571487998020) (lf 9346855575561)) (node (lf 16174686377) (lf 1135017068199903304) (lf 16174686377) (lf 16174686377)) (node (lf 114912858267791) (lf 90168610930724) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 8707754993589701623822) (lf 679987) (lf 679987))) (node (node (lf 101715094446217) (lf 810737553593761820) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576115755) (lf 6420151563962208682000) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777879) (lf 6124985639985762959368) (lf 1777879) (lf 1777879)) (node (lf 16980353213) (lf 9224434967738883866644) (lf 16980353213) (lf 16980353213))) (node (node (lf 1319065) (lf 918841537642201128) (lf 1319065) (lf 1319065)) (node (lf 499745) (lf 8043735265026314502172) (lf 499745) (lf 499745)) (node (lf 14832853197) (lf 6124958620587021942796) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 909817289648783396) (lf 3227941) (lf 3227941))) (node (node (lf 1417261) (lf 900818892459933748) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 9298113871936450363438) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835670185) (lf 8707773006888699510796) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473751) (lf 8707908129171172032550) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 40133852274697) (lf 3342701) (lf 1044943972181000234) (lf 40133852274697)) (node (lf 1062952877965025420) (lf 918834390481076278) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928551710789) (lf 9372026969911710318676) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957301805228) (lf 6125057700878335901710) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 7674638256168252833928) (lf 1080971122617221136) (lf 8707908146763358076998) (lf 7674638256168252833928)) (node (lf 12416622757) (lf 981897979403911246) (lf 12416622757) (lf 12416622757)) (node (lf 5436465169) (lf 108862456250418) (lf 5436465169) (lf 5436465169)) (node (lf 1693423836756377656) (lf 9224065672569438814228) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 7822320286348798918672) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 747672308289945608) (lf 14564368585) (lf 14564368585)) (node (lf 2105599) (lf 1071941381091835930) (lf 2105599) (lf 2105599))) (node (node (lf 1324087980348211239) (lf 837764099630121004) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 46734412161093) (lf 9297942726354516951070) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 7453178237092054122508) (lf 8523603999) (lf 8523603999)) (node (lf 3359031) (lf 9224281854147646013476) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1207006484530069517) (lf 3424633) (lf 891820483057057842) (lf 1207006484530069517)) (node (lf 105015105872015) (lf 900822190994817082) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 882782497342234636) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654084812974) (lf 8707610878401625505806) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 117110136348821) (lf 810737553325326360) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292327) (lf 1144030864524427348) (lf 12819292327) (lf 12819292327)) (node (lf 16174948497) (lf 137447141425185) (lf 16174948497) (lf 16174948497)) (node (lf 8389615707) (lf 81369363726356) (lf 8389615707) (lf 8389615707))) (node (node (lf 6936696433977169445004) (lf 918823944785068062) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091053) (lf 7600815246673852039192) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 1125974681820938248) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408145) (lf 8560181047596826542106) (lf 3408145) (lf 3408145))) (node (node (lf 89464347826477860678582280) (lf 1135001675037114412) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117661167575234) (lf 9372080983420424912926) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056857) (lf 747674509460684812) (lf 1056857) (lf 1056857)) (node (lf 3195205) (lf 1071947978161602598) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5301854223) (lf 3408255) (lf 1071967769371164722) (lf 5301854223)) (node (lf 7583703085) (lf 918844288233209928) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556295) (lf 891797397272313882) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507191877809) (lf 1044913185855258638) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117659959279762) (lf 1116982327987077144) (lf 117659959279762) (lf 117659959279762)) (node (lf 12416639129) (lf 1144034165206794330) (lf 12416639129) (lf 12416639129)) (node (lf 121510330671253) (lf 639585916695986184) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 8707745989688981749780) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592731) (lf 878296496611885096) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325179) (lf 7822203199355556839452) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 8781541966586139164680) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 8560036937906308562980) (lf 3440925) (lf 3440925))) (node (node (lf 128105521160329) (lf 963877534318641198) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 9372026945722454507560) (lf 110514274869385) (lf 110514274869385)) (node (lf 1589410) (lf 1044912086343630860) (lf 1589410) (lf 1589410)) (node (lf 3490125) (lf 7453376409769309945894) (lf 3490125) (lf 3490125)))) (node (node (node (lf 82209907429036952849072136) (lf 819744752043212816) (lf 9224281871739832057924) (lf 82209907429036952849072136)) (node (lf 3691421747) (lf 927853684363739212) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491851) (lf 1044925280483049505) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980287669) (lf 8707773007988211138574) (lf 16980287669) (lf 16980287669))) (node (node (lf 32437673631771) (lf 878304192388087836) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 6346391609265000529936) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761479) (lf 7305577260705321746440) (lf 1761479) (lf 1761479)) (node (lf 14093889002893577404478) (lf 7453223280784909303834) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 1351717) (lf 954870334661230632) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 6420223629252828135454) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 639588118403596300) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 1071946878650040356) (lf 3211559) (lf 3211559))) (node (node (lf 59926403964941) (lf 927840490224205876) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 9372080992216517935150) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136355079848104) (lf 8707908114877520871436) (lf 136355079848104) (lf 136355079848104)) (node (lf 3391835) (lf 107756703334442) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 13020446866) (lf 3408225) (lf 129749620244522) (lf 13020446866)) (node (lf 90673421238059478307602444) (lf 981883685752750132) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 181424653697099) (lf 9371873831031705026614) (lf 181424653697099) (lf 181424653697099)) (node (lf 68726792233005) (lf 666610815679496206) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015049) (lf 918823943845543952) (lf 8781695121958818873412) (lf 97316511015049)) (node (lf 31339638579237) (lf 981896879892283468) (lf 31339638579237) (lf 31339638579237)) (node (lf 131406606491791) (lf 91268122558502) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114800343) (lf 1071934784022396942) (lf 17114800343) (lf 17114800343))) (node (node (lf 1270064576834289691) (lf 927831143905607708) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 94905178124558541550600218) (lf 7895918111459421437968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401625) (lf 6125057697579801018376) (lf 5973401625) (lf 5973401625)) (node (lf 17114816735) (lf 7231871359099246788634) (lf 17114816735) (lf 17114816735))) (node (node (lf 160532187676709) (lf 1080956280485314600) (lf 160532187676709) (lf 160532187676709)) (node (lf 1548473) (lf 7895963155152276619294) (lf 1548473) (lf 1548473)) (node (lf 9298154428528259072156) (lf 6124985642184786214924) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3244331) (lf 8560172045895129923620) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261177481) (lf 3342703) (lf 1062960569982205994) (lf 110512261177481)) (node (lf 26941189316623) (lf 954870335600754742) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 630578723279699976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 7453223274187839537166) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 1144021517400522768) (lf 8781695125257353756746) (lf 29139004497941)) (node (lf 12148056213) (lf 1135020366734786638) (lf 12148056213) (lf 12148056213)) (node (lf 5436416017) (lf 130850541649970) (lf 5436416017) (lf 5436416017)) (node (lf 2039993) (lf 8560027921910960783380) (lf 2039993) (lf 2039993))) (node (node (lf 85837127663781805736230924) (lf 774708756708950046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 6420178589958019465240) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 8560036922513145774088) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 84667898675226) (lf 3252619) (lf 3252619))) (node (node (lf 1384489) (lf 918841537910636588) (lf 1384489) (lf 1384489)) (node (lf 954875284611965122) (lf 7822239229252087496734) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038159) (lf 738667308058443788) (lf 14967038159) (lf 14967038159)) (node (lf 3506491) (lf 8781695104366632828964) (lf 3506491) (lf 3506491)))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 1071964470836232242) (lf 112711552966797)) (node (lf 1071961176731410598) (lf 954865386523361338) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121509793800333) (lf 78073983287310) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 891790796242894862) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087519273109) (lf 900827138058944536) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825655861) (lf 1117010366271782998) (lf 3825655861) (lf 3825655861)) (node (lf 1522266157846528083) (lf 6124949611188743929864) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827243499579) (lf 891794094777843732) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1302559) (lf 954870333990141982) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 7527046284777389129752) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139035) (lf 1044909887320375304) (lf 138003542139035) (lf 138003542139035)) (node (lf 3277077) (lf 9224281848650087874586) (lf 3277077) (lf 3277077))) (node (node (lf 97318121824393) (lf 819750800632234030) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 7896017203845363302440) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827033) (lf 882782497342308364) (lf 1827033) (lf 1827033)) (node (lf 3457353) (lf 91264968441894) (lf 3457353) (lf 3457353)))) (node (node (node (lf 113811198828687) (lf 734170311808974864) (lf 137447141425202) (lf 113811198828687)) (node (lf 11879702697) (lf 963880282359513160) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465414) (lf 1062938033081122842) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464107210014928) (lf 7453367389375915655182) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10330573028833030774792) (lf 878288799225069596) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 1135043456478969976) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587207) (lf 639585919380340744) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025498287898684) (lf 909808494092828692) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1318945) (lf 819747502097350696) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 9297996768450533867548) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 1062924286098554888) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 909817289648717860) (lf 3408159) (lf 3408159))) (node (node (lf 8560118009301034123400) (lf 1116988376039227438) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 8043699245025388494892) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 882782498282045452) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162451) (lf 8560199068592405823526) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 319503) (lf 3514795) (lf 909834881834975274) (lf 319503)) (node (lf 103915460010125) (lf 1135006073083625524) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982156300482) (lf 8855355999663247949896) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1639378441399271468) (lf 693632411296284686) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114908697043081) (lf 954852740864573456) (lf 8560199086184591867974) (lf 114908697043081)) (node (lf 31339638464533) (lf 1135019267223158860) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297806) (lf 91268122820646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17047683286) (lf 8781713106670514438158) (lf 17047683286) (lf 17047683286))) (node (node (lf 120409073885339) (lf 963859940924637212) (lf 120409073885339) (lf 120409073885339)) (node (lf 137451705696443) (lf 7895963147455695224848) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901705) (lf 7305649318299359805448) (lf 8120901705) (lf 8120901705)) (node (lf 17114718399) (lf 9224119719063502241818) (lf 17114718399) (lf 17114718399))) (node (node (lf 98967322140834) (lf 1135014319756378152) (lf 98967322140834) (lf 98967322140834)) (node (lf 1515681) (lf 7379472335485979164702) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 7453151215494289850380) (lf 8523604059) (lf 8523604059)) (node (lf 3457325) (lf 8560181053094384680996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109962438246537) (lf 3457393) (lf 129749620506666) (lf 109962438246537)) (node (lf 61026049810447) (lf 1080963977066709046) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082885) (lf 747672307484598280) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648379043718479918) (lf 8781388847497343172622) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1243039680132481045) (lf 878288798956634136) (lf 1126027458379579474) (lf 1243039680132481045)) (node (lf 34638307680295) (lf 981901277938794580) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948559) (lf 891820487016497220) (lf 16174948559) (lf 16174948559)) (node (lf 16712016089) (lf 747678907507195924) (lf 16712016089) (lf 16712016089))) (node (node (lf 103914386186381) (lf 810737553727979550) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107373) (lf 7822131139562495524888) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978131) (lf 74770146476040) (lf 67626206978131) (lf 67626206978131)) (node (lf 3514795) (lf 1125984577425653786) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 954870334929666092) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 9371873817837565493278) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 738667310205927436) (lf 14966972575) (lf 14966972575)) (node (lf 3408193) (lf 91262820892710) (lf 3408193) (lf 3408193)))) (node (node (node (lf 918828892453732493) (lf 3416479) (lf 1044943972181000242) (lf 918828892453732493)) (node (lf 1450033) (lf 1080966176089964602) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 738675003700289562) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225898279995991730552880) (lf 1062927584633110542) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429905049) (lf 927848735823216664) (lf 14429905049) (lf 14429905049)) (node (lf 3825639449) (lf 1080983768276009050) (lf 3825639449) (lf 3825639449)) (node (lf 46734814781461) (lf 7305541231908302716936) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067032763) (lf 1062930883168059412) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798350) (lf 1080953531370700830) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 9297870667660967264284) (lf 8523341879) (lf 8523341879)) (node (lf 138003407790235) (lf 7305793433487435923464) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424537) (lf 9224434971037418749978) (lf 3424537) (lf 3424537))) (node (node (lf 128104447402121) (lf 918829992434565166) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 8043699242826365239336) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810641) (lf 1062926485121482764) (lf 1810641) (lf 1810641)) (node (lf 3244363) (lf 1125991174495420454) (lf 3244363) (lf 3244363)))) (node (node (node (lf 927837191354318991) (lf 878288798419763216) (lf 1126030756914511922) (lf 927837191354318991)) (node (lf 11879686289) (lf 1080973872671359048) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967755) (lf 1125984577896005658) (lf 131405666967755) (lf 131405666967755)) (node (lf 9445818463007429755056) (lf 8781532962685419290638) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877013) (lf 878296495806578716) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 1144052856904466556) (lf 1531963) (lf 1531963)) (node (lf 1540282755513507910) (lf 9224011622776840503304) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 139105067180221) (lf 1071938082557280276) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270353) (lf 900812295390167080) (lf 270353) (lf 270353)) (node (lf 516145) (lf 8043699236229295472668) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 9224416946743304585224) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 1125990074983727140) (lf 3522847) (lf 3522847))) (node (node (lf 163830319906859) (lf 819754099167117364) (lf 163830319906859) (lf 163830319906859)) (node (lf 119310502109321) (lf 8043618181331607306286) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 8707754992490189996044) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359063) (lf 1062940778772971558) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1677860873) (lf 3309929) (lf 1071964470836232234) (lf 1677860873)) (node (lf 846773498580074636) (lf 837769597188259894) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 9298122896727891165262) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 8559982882616152113166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674566190327676371080) (lf 981874338628845584) (lf 1062958370959016006) (lf 7674566190327676371080)) (node (lf 11363464596172608782356) (lf 954876381639639118) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5436465229) (lf 5503270945) (lf 5436465229) (lf 5436465229)) (node (lf 2039929) (lf 7231817312605183361044) (lf 2039929) (lf 2039929))) (node (node (lf 981886983952629915) (lf 1080953531236483100) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548349) (lf 7822194185559232315408) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 8707601867903835865096) (lf 14564384969) (lf 14564384969)) (node (lf 1056893) (lf 909811792090578970) (lf 1056893) (lf 1056893))) (node (node (lf 3154452519) (lf 810742501865848876) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 8043555122140730982430) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 6051225687487578062860) (lf 6376054815) (lf 6376054815)) (node (lf 3375413) (lf 8560199067492894195748) (lf 3375413) (lf 3375413)))) (node (node (node (lf 42333143965709) (lf 3252619) (lf 1071986461069115434) (lf 42333143965709)) (node (lf 97318524477583) (lf 1135014320695902262) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 693631310643806220) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191861423) (lf 7453232281387094294542) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 99516339658901) (lf 878296495538143256) (lf 8781713156148537688168) (lf 99516339658901)) (node (lf 12416639143) (lf 1117009266760155220) (lf 12416639143) (lf 12416639143)) (node (lf 14027432081) (lf 141300532396102) (lf 14027432081) (lf 14027432081)) (node (lf 8523849851) (lf 81367216242708) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572181645) (lf 878304192522305566) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 9371657641756916432920) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 74772293959688) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293453) (lf 9224254827052323602458) (lf 3293453) (lf 3293453))) (node (node (lf 57727112224777) (lf 981891932693938220) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393167559) (lf 9298140884738121613342) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 9224110704167666089996) (lf 778321) (lf 778321)) (node (lf 3522881) (lf 91264968376358) (lf 3522881) (lf 3522881)))) (node (node (node (lf 25840603766799) (lf 3539325) (lf 111056177938482) (lf 25840603766799)) (node (lf 7583703087) (lf 1135014320964337722) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 84671052791834) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107185) (lf 891790796242960398) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117658348617874) (lf 981874339165716504) (lf 117658348617874) (lf 117658348617874)) (node (lf 8120639513) (lf 1135026963804553306) (lf 8120639513) (lf 8120639513)) (node (lf 119311307415701) (lf 8707493781512778776584) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144052860663316666) (lf 7453367392674450538516) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14966579355) (lf 1135014319085289502) (lf 14966579355) (lf 14966579355)) (node (lf 12819325111) (lf 7527046286976412385308) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 8781532959386884407304) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326235) (lf 7231871364596804927524) (lf 3326235) (lf 3326235))) (node (node (lf 128105521160357) (lf 954858789453594670) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 8043735271623384268840) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 891789696731332620) (lf 1712289) (lf 1712289)) (node (lf 3391821) (lf 8560172046994641551398) (lf 3391821) (lf 3391821)))) (node (node (node (lf 82208726765350394861289480) (lf 783715955024183312) (lf 9224263857341322543172) (lf 82208726765350394861289480)) (node (lf 16174686353) (lf 1135017070347386952) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967695) (lf 882795691481792545) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980582613) (lf 8781541969884674048014) (lf 16980582613) (lf 16980582613))) (node (node (lf 119307280490633) (lf 878300893853155356) (lf 119307280490633) (lf 119307280490633)) (node (lf 67624193450035) (lf 6862873421732043227152) (lf 67624193450035) (lf 67624193450035)) (node (lf 14967038151) (lf 666607514460258312) (lf 14967038151) (lf 14967038151)) (node (lf 9445872513899808129212) (lf 738675004102967322) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319057) (lf 927833893154439208) (lf 1319057) (lf 1319057)) (node (lf 466977) (lf 9298113862040845713436) (lf 466977) (lf 466977)) (node (lf 16980353243) (lf 639588115719241740) (lf 16980353243) (lf 16980353243)) (node (lf 3260709) (lf 90165456814116) (lf 3260709) (lf 3260709))) (node (node (lf 33538124898341) (lf 900827139937992756) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 9371900848231422787630) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355549880520) (lf 1044912086343893004) (lf 136355549880520) (lf 136355549880520)) (node (lf 3490135) (lf 8781695105466144456742) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 40134926016521) (lf 3162479) (lf 1062958370958917674) (lf 40134926016521)) (node (lf 1062952877763625100) (lf 918841538581725238) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 42336231399437) (lf 9372081013107238862932) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371571884) (lf 738668407033200654) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1220755) (lf 1116982327450206224) (lf 8781695123058330501190) (lf 1220755)) (node (lf 12416622741) (lf 981897981551394894) (lf 12416622741) (lf 12416622741)) (node (lf 5436448841) (lf 108860308766770) (lf 5436448841) (lf 5436448841)) (node (lf 13872528070709319761976) (lf 6125057704176870785044) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 15944730714125) (lf 1144003926019784732) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107771) (lf 5829873772398985314328) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 7231871349203642138632) (lf 16711885013) (lf 16711885013)) (node (lf 2105597) (lf 1125984577425588250) (lf 2105597) (lf 2105597))) (node (node (lf 100617059377319) (lf 878304193461829676) (lf 100617059377319) (lf 100617059377319)) (node (lf 178125984563269) (lf 6862999530218191224862) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070935) (lf 693631313932140556) (lf 14967070935) (lf 14967070935)) (node (lf 3424567) (lf 1044925280483426340) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1207006484530167821) (lf 3449251) (lf 909834881834975282) (lf 1207006484530167821)) (node (lf 131404458746023) (lf 900827140340645946) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 882782501436162060) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436039342) (lf 8781397854696597929998) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 810733705035423890) (lf 819744752580083736) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819292327) (lf 1144030866671910996) (lf 12819292327) (lf 12819292327)) (node (lf 8855378520966094717072) (lf 5239505895649074839560) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389615675) (lf 1062930883167993876) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117288054694580748428) (lf 918841536971112478) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 7822176175558769311768) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961242) (lf 882780298319118344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440913) (lf 9224263834251578359834) (lf 3440913) (lf 3440913))) (node (node (lf 97318121824421) (lf 1135014320024813612) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661570228418) (lf 7895981175048344272936) (lf 117661570228418) (lf 117661570228418)) (node (lf 729121) (lf 8560036924712169029644) (lf 729121) (lf 729121)) (node (lf 3227973) (lf 1125991174495354918) (lf 3227973) (lf 3227973)))) (node (node (node (lf 43433863667727) (lf 3441023) (lf 1126010965704917042) (lf 43433863667727)) (node (lf 3288670225) (lf 927851485340483656) (lf 3288670225) (lf 3288670225)) (node (lf 43435743043599) (lf 909815645750247450) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057856721) (lf 1062927584633176078) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 1117024659922944112) (lf 16711622839) (lf 16711622839)) (node (lf 14832803989) (lf 639585917232857096) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025499227553884) (lf 8781532965983954173972) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12819095695) (lf 783718705078321192) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 8043564128240474112028) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 909801897023062024) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 8781397866791225835556) (lf 3473693) (lf 3473693))) (node (node (lf 6789194545579406164104) (lf 981880387217866798) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 9372080988917983051816) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1062926485121548300) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 891803991187963942) (lf 3359055) (lf 3359055)))) (node (node (node (lf 82209907429036952849055752) (lf 837759150552727568) (lf 1044942872669470788) (lf 82209907429036952849055752)) (node (lf 3959857203) (lf 927853686511222860) (lf 3959857203) (lf 3959857203)) (node (lf 131405532717199) (lf 1062939679260966945) (lf 131405532717199) (lf 131405532717199)) (node (lf 16913465556) (lf 8781559984283183562766) (lf 16913465556) (lf 16913465556))) (node (node (lf 50029859676187) (lf 900809546141335580) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924949035) (lf 6420178585559972954128) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 8559955857719852957704) (lf 1777753) (lf 1777753)) (node (lf 14093889002893577273406) (lf 738675006787321882) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 29140078370853) (lf 963862690173468712) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 6862945487022662680606) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 8707502790911056789516) (lf 14832803997) (lf 14832803997)) (node (lf 3424553) (lf 1125990074983792676) (lf 3424553) (lf 3424553))) (node (node (lf 26941055082509) (lf 927848737702264884) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 7600959377255090946100) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 8781695091172493295628) (lf 1941613) (lf 1941613)) (node (lf 3440987) (lf 108856349179946) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 122889) (lf 3440993) (lf 130849266090026) (lf 122889)) (node (lf 97318390243469) (lf 981891933230809140) (lf 97318390243469) (lf 97318390243469)) (node (lf 181425459003467) (lf 9371900852629469298742) (lf 181425459003467) (lf 181425459003467)) (node (lf 1639378441600868428) (lf 8781316789903305113614) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 114908697059465) (lf 918841536031588368) (lf 9224416979728653418564) (lf 114908697059465)) (node (lf 33538661834789) (lf 981896882039767116) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125297862) (lf 141298384650278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114800311) (lf 1125977980356149262) (lf 17114800311) (lf 17114800311))) (node (node (lf 102815008792731) (lf 927848736091652124) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 8043492064049366286352) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 738665108498317320) (lf 5973385289) (lf 5973385289)) (node (lf 17114816703) (lf 7453232287984164061210) (lf 17114816703) (lf 17114816703))) (node (node (lf 99517413531813) (lf 1080971124227833896) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 8043537107742221467678) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 666609713483513868) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 8707745998485074772004) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 1071967769371164714) (lf 110512261243017)) (node (lf 34637770743847) (lf 963870386754863158) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344237589254090412032012) (lf 666607520298729480) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856700463) (lf 738668409717555214) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46731190542357) (lf 734172511369134104) (lf 8781713139655863271498) (lf 46731190542357)) (node (lf 846777897163456660) (lf 1135020368882270286) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 7583965201) (lf 137447141163041) (lf 7583965201) (lf 7583965201)) (node (lf 16712016089) (lf 8707601874500905631764) (lf 16712016089) (lf 16712016089))) (node (node (lf 86322065875085) (lf 878296495940796446) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107757) (lf 6641539518842936737816) (lf 8389107757) (lf 8389107757)) (node (lf 9150562459341049888920) (lf 8707610875103090622472) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3350935) (lf 1044919782925025306) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 927836092177694764) (lf 26940786663461) (lf 26940786663461)) (node (lf 112163609419970) (lf 8043618172535514284062) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587351) (lf 7231862344203410636812) (lf 17114587351) (lf 17114587351)) (node (lf 3522875) (lf 9224416962136467374116) (lf 3522875) (lf 3522875)))) (node (node (node (lf 94568470151309) (lf 3219847) (lf 1126007667169984562) (lf 94568470151309)) (node (lf 1071953480082833550) (lf 963872585778118714) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130305886822541) (lf 1071934784021995534) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279995991999184976) (lf 909805195020812302) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12282175635) (lf 918823944382414872) (lf 12282175635) (lf 12282175635)) (node (lf 3825655849) (lf 1135024764781297750) (lf 3825655849) (lf 3825655849)) (node (lf 1744981) (lf 630578717441228808) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 909808493555761172) (lf 8255135803) (lf 8255135803))) (node (node (lf 10551816850933027127310) (lf 963859941058854942) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8523341883) (lf 8043555118842196099096) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 1062924286098292744) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293461) (lf 1044919782925287450) (lf 3293461) (lf 3293461))) (node (node (lf 128104984289447) (lf 837765199141748782) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 9297978760649094119464) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 891789696731267084) (lf 1827025) (lf 1827025)) (node (lf 3539273) (lf 1044926379994791974) (lf 3539273) (lf 3539273)))) (node (node (node (lf 95668115996815) (lf 878285499884830736) (lf 1126027458379579442) (lf 95668115996815)) (node (lf 11879702673) (lf 963880284506996808) (lf 11879702673) (lf 11879702673)) (node (lf 100948774286038799349235726) (lf 1071945232335880218) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9445818464107210014896) (lf 882783597793673230) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84628054252200188107194376) (lf 756694358065217564) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 1135043458626453624) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 8559928836122088685576) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980599021) (lf 8707773011286746021908) (lf 16980599021) (lf 16980599021))) (node (node (lf 270367) (lf 878301994170105896) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 7822320292945868685340) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 1125974681821265928) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 90165456748580) (lf 3440927) (lf 3440927))) (node (node (lf 8560118009301034107016) (lf 1135002774548742190) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 8855355984270085161004) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098120) (lf 8707745985290935238668) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3227987) (lf 8781559997477323096102) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 581647) (lf 3539297) (lf 107757643005994) (lf 581647)) (node (lf 130304812884133) (lf 1135014320561684532) (lf 130304812884133) (lf 130304812884133)) (node (lf 113263389532354) (lf 9298077857433082495048) (lf 113263389532354) (lf 113263389532354)) (node (lf 139104396091597) (lf 7305604285601620901902) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114910844559501) (lf 954870333050617872) (lf 8707773038774536716358) (lf 114910844559501)) (node (lf 33538661720085) (lf 1135019269370642508) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 141298384912422) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17047683254) (lf 9224434964440348983310) (lf 17047683254) (lf 17047683254))) (node (node (lf 120409073901723) (lf 963877533110681628) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004373065261210) (lf 6641602564839673528336) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 7453223270889304653832) (lf 5973286937) (lf 5973286937)) (node (lf 17114587327) (lf 84665751126042) (lf 17114587327) (lf 17114587327))) (node (node (lf 98967590576290) (lf 1144006675268616232) (lf 98967590576290) (lf 98967590576290)) (node (lf 1450145) (lf 7527046288075924013086) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 8707529812508821061644) (lf 6376087583) (lf 6376087583)) (node (lf 3359023) (lf 8707755005684329529380) (lf 3359023) (lf 3359023)))) (node (node (node (lf 109962438312073) (lf 3482023) (lf 130849266352170) (lf 109962438312073)) (node (lf 61026049777679) (lf 1080971125167358006) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 1044909887320236040) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648386740299874350) (lf 747675606824828942) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1243039680132513813) (lf 756694357796782104) (lf 1071986461069115474) (lf 1243039680132513813)) (node (lf 11437260579666835947558) (lf 981901280086278228) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14027448465) (lf 107757643005985) (lf 14027448465) (lf 14027448465)) (node (lf 16712016057) (lf 8560036929110215540756) (lf 16712016057) (lf 16712016057))) (node (node (lf 121506572230797) (lf 878300893987373086) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 8043492068447412797464) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278171) (lf 882780298319052808) (lf 51133398278171) (lf 51133398278171)) (node (lf 3547567) (lf 7453367395972985421850) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 963864889196724268) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834058006599) (lf 9298122870339612098590) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 8560027917512914272268) (lf 17114587295) (lf 17114587295)) (node (lf 3440961) (lf 882796790993469478) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112161730035853) (lf 3441021) (lf 1062958370958917682) (lf 112161730035853)) (node (lf 3288719405) (lf 1080971125435793466) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 738678859909857306) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111225898279994892218925104) (lf 1071934784022069262) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12282224787) (lf 954852741401444376) (lf 12282224787) (lf 12282224787)) (node (lf 8120639541) (lf 1080983770423492698) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429731860) (lf 7453115184498247565320) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204578660539) (lf 1071938082557018132) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10551960982613844549646) (lf 1080971123556745246) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228243487) (lf 9371657643955939688476) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967399051466) (lf 7453367386077380771848) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3490073) (lf 9224443978236673507354) (lf 3490073) (lf 3490073))) (node (node (lf 97318121808009) (lf 918841538044854318) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135164195684672269221896) (lf 7822347321140702724136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1810593) (lf 1071933684510441484) (lf 1810593) (lf 1810593)) (node (lf 3293515) (lf 7305793449980110340134) (lf 3293515) (lf 3293515)))) (node (node (node (lf 113261375897743) (lf 756694357259911184) (lf 891820483862380612) (lf 113261375897743)) (node (lf 16174686381) (lf 1080973874818842696) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300559) (lf 747687700647411745) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007699) (lf 891790797048430606) (lf 1007699) (lf 1007699))) (node (node (lf 12416393353) (lf 783715955829489692) (lf 12416393353) (lf 12416393353)) (node (lf 33539064487979) (lf 5829855753602429288464) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384967) (lf 5682263782215928414216) (lf 14564384967) (lf 14564384967)) (node (lf 16980484317) (lf 1125981278891032596) (lf 16980484317) (lf 16980484317))) (node (node (lf 1319071) (lf 900827139132686376) (lf 1319071) (lf 1319071)) (node (lf 516129) (lf 9298077833243826683932) (lf 516129) (lf 516129)) (node (lf 8389369885) (lf 9224443968341068857352) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 882795691481907236) (lf 3178789) (lf 3178789))) (node (node (lf 163831125213227) (lf 837768497676632116) (lf 163831125213227) (lf 163831125213227)) (node (lf 128106595131529) (lf 9298086850338686091310) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 8781541968785162420236) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408215) (lf 1071947978161930278) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 4899151881) (lf 3178861) (lf 1126007667169984554) (lf 4899151881)) (node (lf 1062952877965025444) (lf 900819991971561526) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535388921925) (lf 9371909873022863589454) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554573168844) (lf 8781343811501069385742) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 7674638256168252850316) (lf 981891930814890000) (lf 1071965570347974726) (lf 7674638256168252850316)) (node (lf 11363464596172608667668) (lf 954876383787122766) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5436465225) (lf 137447141097505) (lf 5436465225) (lf 5436465225)) (node (lf 1693423836756508760) (lf 7453178241490100633620) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 981886983818403986) (lf 1116982328255512604) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094124085) (lf 8043555114444149587984) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 8781388844198808289288) (lf 16711885015) (lf 16711885015)) (node (lf 1056889) (lf 84667898609690) (lf 1056889) (lf 1056889))) (node (node (lf 3691323431) (lf 878300894926897196) (lf 3691323431) (lf 3691323431)) (node (lf 1663171) (lf 9297933719155262193694) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 693631311247785996) (lf 8523604047) (lf 8523604047)) (node (lf 3391797) (lf 8707773020082839044132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42334217707533) (lf 3375481) (lf 1126029657402867754) (lf 42334217707533)) (node (lf 131403519221927) (lf 1144014371850010678) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629963) (lf 725164211797442572) (lf 130306960629963) (lf 130306960629963)) (node (lf 140203773255855) (lf 747675608972312590) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108525703317) (lf 783715955561054232) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639143) (lf 1135023665269669972) (lf 12416639143) (lf 12416639143)) (node (lf 16174948553) (lf 1062960569982205985) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 882786895388819476) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121508719730837) (lf 900809546275553310) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091061) (lf 6346436649659320827928) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 1044909887320309768) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 7453376403172240179226) (lf 3326221) (lf 3326221))) (node (node (lf 89462576903014139050622984) (lf 1080958479508570156) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 963883583378350274) (lf 9298239963929923944478) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778273) (lf 747674507313201164) (lf 778273) (lf 778273)) (node (lf 3547567) (lf 1044926379994726438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43432789811215) (lf 3359103) (lf 1044946171204288562) (lf 43432789811215)) (node (lf 3288703017) (lf 1144016570873266234) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 882794047985975322) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 909805195020877838) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117659959230610) (lf 981891931351760920) (lf 117659959230610) (lf 117659959230610)) (node (lf 12416639157) (lf 1135026965952036954) (lf 12416639157) (lf 12416639157)) (node (lf 14564368533) (lf 6051171642093026263048) (lf 14564368533) (lf 14564368533)) (node (lf 138555311210682) (lf 882786896328556564) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 105014032031887) (lf 1144003926154002462) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325103) (lf 9297933718055750565916) (lf 12819325103) (lf 12819325103)) (node (lf 1126020867820175514) (lf 891787498513547272) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375389) (lf 7453232293481722200100) (lf 3375389) (lf 3375389))) (node (node (lf 128104447385737) (lf 954870335063883822) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 9371900844932887904296) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 909804095509250060) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440973) (lf 8707745999584586399782) (lf 3440973) (lf 3440973)))) (node (node (node (lf 82209907356971112272592904) (lf 878297594512916496) (lf 909834882371895364) (lf 82209907356971112272592904)) (node (lf 8855234388183685070992) (lf 1144024267454660680) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405532717255) (lf 891802890870751265) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582581) (lf 909805195557945358) (lf 16980582581) (lf 16980582581))) (node (node (lf 7969822190145161560200) (lf 819744752848519196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638576050203) (lf 6346382602065745772560) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038151) (lf 666607514997129224) (lf 14967038151) (lf 14967038151)) (node (lf 2089087) (lf 738675004639838234) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 927848736896958504) (lf 1351843) (lf 1351843)) (node (lf 1056825) (lf 9371900838335818137628) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 639588116256112652) (lf 14832853149) (lf 14832853149)) (node (lf 3309861) (lf 1044925280483164196) (lf 3309861) (lf 3309861))) (node (node (lf 24741897609229) (lf 918833290969448500) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 9298122879135705120814) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355549880488) (lf 1062926485121810444) (lf 136355549880488) (lf 136355549880488)) (node (lf 3539287) (lf 8781713119864653971494) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 40134926082057) (lf 3211631) (lf 1071965570347876394) (lf 40134926082057)) (node (lf 1433647) (lf 927841589735833654) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 9372081014206750490710) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399170220) (lf 738668407570071566) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10403094675) (lf 1134996725959720976) (lf 8781713137456840015942) (lf 10403094675)) (node (lf 103915996881045) (lf 1080977171206242382) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965261) (lf 141300532297778) (lf 7583965261) (lf 7583965261)) (node (lf 13872528070709319761976) (lf 738671705568083988) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85835946946058649289785356) (lf 1144021518205829148) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094074925) (lf 7379400274593406222360) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 7305658325498614562824) (lf 14564368537) (lf 14564368537)) (node (lf 2105593) (lf 882790193923768346) (lf 2105593) (lf 2105593))) (node (node (lf 95668787273890) (lf 900814494413422636) (lf 95668787273890) (lf 95668787273890)) (node (lf 178126521434181) (lf 7379508364282998194206) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070927) (lf 8707556834106585333772) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 1062939679261343780) (lf 3522871) (lf 3522871)))) (node (node (node (lf 95118293082253) (lf 3473785) (lf 107757643006002) (lf 95118293082253)) (node (lf 131403384938639) (lf 918836589504331834) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 891789696731193356) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788145326) (lf 9224119712466432475150) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 954848893111279762) (lf 837759151089598488) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1564855) (lf 981902377450422358) (lf 1564855) (lf 1564855)) (node (lf 50033618231379) (lf 5460866824533992112136) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727731871803) (lf 1071938082556952596) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117414157133615939732) (lf 927831144039825438) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 7895963151853741735960) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 891787497708077064) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457297) (lf 909811792627712026) (lf 3457297) (lf 3457297))) (node (node (lf 101716168335525) (lf 1144008874291871788) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9371720700947792756776) (lf 1646665) (lf 1646665)) (node (lf 663585) (lf 8707610877302113878028) (lf 663585) (lf 663585)) (node (lf 3293509) (lf 882796790993535014) (lf 3293509) (lf 3293509)))) (node (node (node (lf 96217938927759) (lf 3473791) (lf 127550328815666) (lf 96217938927759)) (node (lf 7583703081) (lf 927851487487967304) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330891) (lf 88521021472794) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507057856689) (lf 1071934784022134798) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 48929945329673) (lf 1135014318682636312) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622761) (lf 1135039058432458864) (lf 12416622761) (lf 12416622761)) (node (lf 14295802005) (lf 7231763262812585050120) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025499227553852) (lf 9224254823753788719124) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14966579343) (lf 878297596123529256) (lf 14966579343) (lf 14966579343)) (node (lf 12819292319) (lf 9297942725255005323292) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 8560199052099731406856) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 90163309264932) (lf 3490077) (lf 3490077))) (node (node (lf 8560118009301034123428) (lf 981891932828155950) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 7379481350381815316524) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 1125976880844259340) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408207) (lf 8560181054193896308774) (lf 3408207) (lf 3408207)))) (node (node (node (lf 79724190736521) (lf 878304191582781456) (lf 1071964470836346948) (lf 79724190736521)) (node (lf 3959873587) (lf 954875282128011340) (lf 3959873587) (lf 3959873587)) (node (lf 131406606491847) (lf 1125990074983677985) (lf 131406606491847) (lf 131406606491847)) (node (lf 16913465524) (lf 9224281842053018107918) (lf 16913465524) (lf 16913465524))) (node (node (lf 50031738724379) (lf 900827138327379996) (lf 50031738724379) (lf 50031738724379)) (node (lf 67623924949019) (lf 6862900443329807499280) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 8707529810309797806088) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186097745982) (lf 8707601877799440515098) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1315079681447624741) (lf 963877533915988008) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564857) (lf 7379454321087469649950) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 8781289767206029213708) (lf 16980353229) (lf 16980353229)) (node (lf 3522857) (lf 7305793448880598712356) (lf 3522857) (lf 3522857))) (node (node (lf 59926672416805) (lf 954862087988478004) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 7896107282434980642868) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930637) (lf 8781713105571002810380) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539291) (lf 111055640870954) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p44604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199e39086668ccb1c84332471b8e3242ea1d2c39307490eee1ca83ba87730e541dc4413872e104a07bc17301ed067e0bc819e881b0e5c2064411872e10420d0c1790341068e0bc81a2831705dc0c5418982ee06220c7c177031d058e0b781628e231c6c38846f58e3a1bd21fdc17507f545be1c9916ea27f15dc89f511d867244723d7c1bb06f61ebc3bec83d0ef9449636d86d68f6b0dec2e091250f691eae3d5837aa3bb0dec3db87b4996b05440344c9f89060ef2647c07f0095124605091dc891708bc1168fb0849712442e3848a848f091c1c0824a990f131c1cf478f90b21e3a38fcc8f0e3e1c6c34782c1190d323e0088cb50ce6327a3f9c7e1105e1fca643cc870ce6323a8f1c53b081147860fb81eea3bf02840a880daa3bb054408c51db82a201ba40fc847103d476622b8408a3af07cc87e50e7878a0e72607d0e703dd2f8e6078be30c0230323e3c169014e0b44073475181ce0f443e38750a3ab006c12c80332329474e38c825f0bc6193a8e8c26d012d473e316840510471f3c41140f381e603021fdc4bb04ea02621fcc3f90ba20fea8e6c33d0de944be254912ea39712c42b985d68c9b1c6432651c98972025a8e3c2550c95050e0b88142a38b09b410d51c386521b8a8cfc5610e2a163c0b3831d0d7e04041a2919f0dc547062e185c708a146fe28a85a50956175a8dec5ed0bde00b28ddc39b093a10aa8c1c5c12306053a8dcc1010d7e09e479643cf8a0e0e6c1e7518182d20c6c07f81208edb052c29e91810ed946de28280e2a36b05a41928033024946ce38a85670dc946c611390eca2cf459c1cf51af886a01223a1c7430f8f1edc3e3517d814e15a48be51ad90621d064068740a35709842538078a353138433e44278abe109a8d3c56f230e468437251a5872a0f6c1d3469f82d60b5428880e323161a7a8d1c56f06521b9409091a190a61d7e406875ea33f21540a6872f8e5e1db28cec5e105a643ae875864ea3370c040f747598a1205a416a80a701ce1d64090517d82d645f23a6c83d0e99466604f8004a32f1ebc1bd519582d6039c03e91938e9a20f439e479f8e5e1e7a3cdc8590f3546460b480fd0b1e463e8908122a31b0b5434d80e7231721043a7c80d0e9d462612a864ea30f0ca409251858b8201e43958808a3071d8c401473f80fe1222395c72b0e7d460639787fea2ff209c3b1c8590ec545468a887ea87570e4c1d5517d81ce1d64092517b838206328bcc71f0e3613ec346517781d2027406b51758bea077a8a9d153073d06360bb818ca2e702ec33e51718b821a7c8918806a2df0fbc1d3516d874245ae8a98182a2171cbc3a1483b82d2442a394c37b0f5e1ca441d869aa2d30a940c75167a2a606028b2c0bb054d1d663ac884d0e9520b6395882c8f8b20fc41787c48eff1cbc3bf5163814200128b0c0b90cfd457e13084a70c9d457619186e4a2b70ca42b7869f0dca456641c884b909a212a8abc3a122ab1f043bc8184a2a71ddc3dfc8010f7d454641e884ea29f1cbc3a8514d830e077a8a5d0ef107145260a8811296cb1c6c2d585d696af09ac0c381dc96a72d4c18e831916ad2d4e5a9832716c9451e1bd869d22461eba1dec395077944e62589138a28b4484092480b8b82202c26851418b82450437e51438b8243cc8a0d115100544fe19a81710166042c09f513782e215dc89b485790ae2164424513d82e20cbc1aa8390a17b0e2c1bf90bca277098c10d513987460fda89bc59f0bad0f5e1c984ab0b3e44c41eb85d70816146c1d5466d8e4212dc3365135874615e422651338e4219b2898c5710ae60eaa897c40b091144b604f80bc8f5b1eb41bd512b8c8a18b21ebc4ab07ae175a1d4c3930751445e88b837aa25305dc0bc81dc87af0f5c2445127872a00125a5c7130e2e2d2a892c72f101d448e394883aa24317043ac884d1009447e883811e8f1721343c5429186820a4288ec1710b0201140a0480b900a1fa642687e88e5b1cb440585c0a237171424447db901a1f6a88cc37b21e6445e3d5911590b2215a7cdc40b0aa11e5e7d185371f350a4618b82c504f20dec1488797109a1eb2889c2ff1b8544461aa835b0d1d443e17f8ffaa21b09ac19981870429442e09282970eb61e6641e8798a2130ccc1358390a20f1d7c1bd872d0f6544162d18550a2071c2431d510186aa0c2a87fc177053206fc0c650fd880a43340f750fb87260e5c6f150f1865243c2380c7130b261c0287cc7030d2543de38186408f4321643d044278806109a1dbc395076d43d638985970e0143ce3898700a1e31c542b7837b024a1eb4877c84d0eb143b638c864d21d70dec416882f0f611fb642c87eca1d3209c3eec8590fb921163c08817908a205a873d0cd080d1c8e0f687810e46205c3064789845207c2393c7270f11439620487cda19a07c23c2c8350f991c963c281810e4a1dca3bcc7270ef11dbe391876f0309438e0fc90e1830a437e86c8780a1bb08ac0f650db813a0012057c11d015d4366422876ea1af02cc0024731908a1cc23c9c8210f25435603f806aa1a71f3c20450d18836101c867d0c5073943363c387cf90021f3a865c41b080d432620d90c7880e0e84862c7c90f7321143dc50c388360e82860c8350f091dee423877aa17f08ac0f850bd82f2090a85dc4a304be178c32650b9833a077a85bc3b507e9) (q (ReplayFast.packedGroup 6 0xe4638f839086270bf41808e9286230c441be8312a61f03c497c530da5e6048a8b5d16b073d4c2e0e081a0a6130b040d0530789f60ef2982c98b130a18044ac51418b360d4c8a0530386a61bfa980c59b06a61ed297fd1150dfd4bf602b805524694bee368810f0da54be603f802aa5df4bbc09052f7a5de049297ac12322be4bce395875ca5e30ca42b7812325df1d7c42986e0a5db0b5428892eb8d3a4ba632692e7905a20fa972c53b060243923a1c74307a14b8e8918804a5c3049c02752df882a013a96ec127013e030a96dc01b23294b661a986fca31f0ca401a918ea5af05a41928039231d4b560a5872f0b811f363e68404a5a71cac3b452d189f60eea967c1c103154b361ce92cb8f721e0291ad235080945568aa839ca59326144c7862512b94b1e4f5862313c14b1639281eea5871f3c20352c19096200a8bcd135235a457a869d0d30f0d1c7e8bc871ea57f102c2a752bd905a217a95dc2ed0da94ae60e0819ea56f0b040d1442b8faa10aa95ac2ed0da54ace21d840ea563214c37252af827a050419a80c0a55b15f41978140a557019495252a98672086a953c2690cd14a961b18162a547009c17280f6a54301bc034929f84ce026a94ec0091aad4a6e22d8404a53316ac243529782ae08ec03747378e6e1f4294ac51901ed4a4e42587aca52314a408d8116a51f0d64185528d8c8212b4899528b86161b62944c32b0615318619982630721317e6308c5f072143a623590e90c99440e11e9102a50f14a420352858cf61b5a941c0091a7d4a062599132a4ff107c20d8dd2a4fb107c20d8db8a4f709bc3345279878e340a93bc4ad077149d60e1819ea4e7445c37f5201879a4802938c785080d49be31e827500d549b60ea926b85360632934c11b0079499e25a91c8a4cb07ec01d5235a46a1f42412c7271049498e1f783a8a497002c9255261843e07c292fc04b24b34964024525d8ee6496e86081eea4b30ce410b476d8b1e1db28fec3bf23f9495e25b851b07e949560d68cd2a4a702040235251853a1a028f2c09f024e468c08980bf01860c1c184816f23c9493e0e582b5034149360968110a497001c7115249896619a2923c4ad0cd14916135804a8bd319142f441c7838e067a921c33d0dad49060898171025e175a91fc39d007648f639b87c0a4770ef41dd8457077e48e68678404a46f099c12252358e4e07b21eac3d5077148ce11681eca4631dac1bd522fa2462172916c7e1100d48ae4258828a45303a40175227a18a1012912d0c103d9488e0fc8184a44308a40f6521f879a340290ec1c10311486e9089216a2f745ec0e082a1033e06841ae8390a43305440335211860e484290bc6d90dae1c243758390a42b0a6c0df818ca42712d404c521186120e42907c5250181483614f818ea417160c19e8142a41320e442586e0a40f08dc902c1bd033d480e22283aaa403106c1ce51ff80e600ea8fbc1f923ed47ee25691faa3fb46dc1dc51fb84e644ca8fcc41b099a0e828fbc1b5030147d612a9196a3e71cd43c351f1847e067a8f7c1a30342087c0d291eaa3db115c1dc51eb8e4a07b28f4c6e90dad479e3bb878723a947961708390a3b31ef4407860ca3ab06040f681a5043e067a8e9c3930bb5471e1ca91a6a38708cc3c887b0a37705dc8b151b788ae10128d3c1770bb5468e04f8127022d46761ca9162a323107c202518d8a5247628c4c64b230f20b4403517d89be0eaa3a8c50f0ea11db60b3876ca2bb097c8ce514582d2451288fc169223d456e25291d4a21305a48d3483b864220ea878c71522b5216638b918c909b158c8c848478a1645f23acc5690eb120f60b491a2906b05a487847c78a161f1a417c719238d1a7e38b869e879f12741e7482182d646da40cc5652375204638a91c2901b1c5c8ae48018e3246223fac169230d1ede16f91088d3b1c5c34e46998e2e1a6234bc7170d2d048e0b48122824305a4090411f82d2047a092c16902491bf638986fc8dff1c4c37f46f98e261be237dc7130df501d60b6807480ef05b403b469b8e2e1a6a36fc7150dbd01f60b6807c80f305b403c46498e321922323c7190c8d193e38c864e81cf05ac07340e182d60382071c16b01c503960b580e48dc31c5437046e58e2a1b9236ec7150db91b8e38a86e28c971c6432547a78f6e1e9a3b0c7b70ec11ea640687f48ed720343b547558f521d5239bc7a90e6d1d4e40087528e8f20043a3473590021cd23f0c82f0fc11f6641787d88f2320bc3c8478d905e1e323f8c83d0fe11fae41e87ea8f8720f43e1479d907a1e723fdc84d0ff51f5642687d48f4721343d147f990b21fe23a2c8210e89203e41a88188e6720d43994809908e20422e0c80f0b81201e40485c0900b201c2e04803900a17023d9c8030b810dee3d9837a8f631ec41bd51d1872600120a4c1670291052e0b3814a829b059c0a6414782ce051a03dc16d00f5053e0b3814ea39b128c8e9512f8b3e44ba38ec71d239947260ba91d0a36705d48e451ab865a44ea8c0c3232365457e0b691aaa273158c8c051358e32457a898c393226142ee28d913896af0b7c5ab4721896244d204dc175013502560ba8094812705d4049409982ea026209fc171027d0e9e1c983a6812f05d404b413d82e204f209dc171027505060b88140881f0e5c207466b8e4219aa334c7210cd1) (ReplayFast.packedGroup 6 0x5c408a8c5300da31941c4838f02e64f7410d8b55168a2f945f085630b1e0d1418d80df0822317206fcc2302ca4bf40a687650ed21d8c877872b02422ecc24d86090f6607b406f878100f6205c130860a9767101491a87c904a6205c3058015094e01ea5cdc2d1279d207635085f48d8f1a842fb462b871e0e0c3378c5e80db50640b78171022a01b41cb838918ca05bc1c785db234e313c10b8c5303f22492036c81d0d8e18ac036816f02e20454a0c8c530e06190c632817502e21754633864518c61a842fa8bb3173607cc0fc81fb189e30dc8d393a300992ece62e8c6502ea05c41c4838f082a503420d804d18ae085c0bb91d29737319c62e85d516122e6c62093d727c20f6494c4ba998824f5c22b942d24692e6e0b783890baa173c1c7845104362e3a584c461045a48d24a7c2d50a22451a40ec6d70c551b1e36c862b82de05c408a941918d620740b78171022a506463585cf07121bd45da86c71755182610f817502de115ca15406da83205bc0b8811502ea0e242ea85cf071e01b437a8c6b0c1219a44a78bb517562c2c3628bbb283618c4315942b1735253e0b7806d283205c408a8c6b103b509c0b786bf283918265d48bb30d7e2eda036c6d900da05bc304894f0c5705bc3188941127e176a304c6d900da508ca0c816f02e204548928c6518ce05bc0ba85d5071e19a458486f702e218ac40e88170c0e182420a803503e6013461b542f80925032036d41902de05c408a86d908ae05d40b7942f283601b4620817502de50c402c886b10da176aa18c92b1252176aa15c06d285550be0b7894f929e25342ed542d843e019aa15c059188150a608080ff284705bca145419a84605bca0c810101fe50a60b888e511c6176aa11c16f2846509e49989350bb5509616a85110d39508ea0c80fd284305c447d88f90bb54c0e2cd9302a413482434e5419a832507e5248a4b0bb55066a0c80fb02de50764a4894b0bb5506e2ea838f0c6619a29e7c01904ba4f3c073541982e2505e48989110bb5505628893a0a8272014a08c7f109d545c638b82d50a2245c2a07c72b0f61503662e8c37083e3192a05c57323d14cb62bb932ca71307dc0c04c91a7f64e2205cc2e1017230be28f80f6985b324461781ad185932460d581b519215026116862ca80f15ec19e80b7028550162bb81408b8314042c885c0a80700bc04c540184da026a269c4d309b2175a9ffc43308214ff61609364a7f70eec25583bca1c343840f753f986660a9a9fbd1c9095e12ec31f53f58676098c10a53f3882212a420953f18dce1b5a9f7c57308a14fb64048770a7d712b433553e987b60eea9f3c4c701854f9610c89a28e8b19f41718682815f07dc05781850e8a1dd29f1c59f08214f862ea85cf08964f729efc20103014f760ba817100914f6e0b7817309f603529ecc7030c714f5e0ba816f00d14f560ba816f08f201a29e9cc59078e30a29e8c6a10cfd4f3e3a69196a79b166c1a9814ca7970ca437053c98d4217ea9e3c2db03414e062579380a78b0b7c16b81a0a78708440c753c18ae216742a853bf82a212440508111277b15dc0a1421d87ca0ee210cc219070e087291fc41d247d4eee16b818ca77300bc01485150972175a9dbc27104ca01aa9dac261094e19329d9c395072e18c42568486a76319f4340833705be0e428c9c2d50a2203948c9807aa75f0e4c1ca85cb0b9a0fd29d6c055069e053a9d5c395072e12ac24453a98942159440253a787260e542e385c507e94e9620b841910094e8e1c983970afe1b9c22553a185aa1a6a9cfc00d000e347a9cec51b0a260eea9cdc20f04120e429ccc207041a0e429cbc479081d4e569b3866b097600b29c9c6e70da54e4623e840ea71f0aec0d1538d897202629c5c1a106ba0b5c38f538987fe0eea9c1d38320b7416c23084632091416e82d845d20a14e1e1b385af02c54e162ba86f4a707397c72a845b1cad4e061338063012d4dfe31c864126fb09a4899537b87720ef49a5c59d26954de604e931ca6ef19143055375883a0e729b9c5a925494dc620e9227a44e0e829b7c58102854db60c782df03154dae0e9818aa6d3074c0c647558eaa1f429b3c4b70cd54d9611f81a2a6c741341e39040a6c315e42eb535f89f6035a9aec1c30341114e254848c889f114c2e6844ea6b749fc6eb5359866a013a9abc335031d4d5601080f6a6a716ac3885351878e0e729a7c2e501a54d360e6819ea69714548df5349889a186a9a3c5ad0b5e19029a2c26b065a0e421dac3b509114d0e0ba8173038200a29a0d16909c14cfe99e84ad0cd6121c12582750b5a019a99ec4ad0c6a09a4335533b8c3a186499cc4b30cd54cde25b8664a66b16942eb53338e061a328fdc63b0c8247ec0cf533188361012997c07f191e0124996c339027d4cae31c80630c754ca6300931e83731dfc8ee82ad03714c9e1a082c50f594c962b780390c0a4c8e09191a10dc54c86167869aa63f096c325531d82ee001298dc433081d4c6619d86150de94c5e29282e901ed4c5613a809aa627145429180d6a62304cc05e5241888e0e9a630c04f009209b404c471f8e3e31828f2c71f23c945ee38f917aa4371c7c90d52178e3e485a908c71f2481472e38f9210a37f1c7c8e5513d8e3e46fa1ebc71f07ad44de38f91368f6f1c7c3db4e938e3e44f22ebc71f0bad))) (q (ReplayFast.packedGroup 6 0xbec0f7541f8582507aa33c2b7034551960058d4aa8c719cc6a25461878a344aa2fc00b1aa151763388d6ca8b71a8c29354599eee06bc7a94d1180163442a2bc00b1a795156339800b1a11514e364868ca8a319cc72a544f89e64ccaa26ce59289719c474354498cde19cc73054478ce6387aa22c4cd051645b2a21c6731ee149c69389200a883085ca1a543f8b861734243543d84ce0e42a1dc6a50d1d50e629b91f924e3106c93887bca86f144c2705435808e012ca19c581027d50c622485d6a85f049c05f542d883633a2a15c4a9089550a62e6857918c1509e13782750095508e209840f0b3a15cc2a95213808e484c02754218666085a97ec3c525f9507e0fc91eea7af0cd419993d7070e0cd41998099008d50762cf8552a283059c8a0541b830a18344078772a27f44fc0275419888202340255417857a503611e81a2a7cb04349dd53e186ca1a3a9eec44b009d4f5e02784b5008d4f4e1aa8390a2bb10c48ae53cf839a06829e5c3df00554eee197813ea66b104c9f99334a69f0ad49a781a0a7670d5c0d153a9856e4d429cfc7030da14d460e481a09c1f384470b845b1c1d4d06024833900954c9e22d8e7aa64b099c04c404d865a013298cc7c107414c5617d81f0a61b0d9438853018426082c1c852fd878e339a979c519005d4b5e381868ea5470734017447788ee104c9bd840ea44308ac724521787c213c41dd51af8ae215e4208518987ca0eea8c3ce57083639728b8c1ad078a45aa8b4c4150741457621c85d6a2b714641db514784d2090a0dcc2c703714506389930095ef142c57b47618e321d823d3c16d0f4d07ae0b681ea929f05ac4a74b9b82da2e6a892c1672281442e2b692d68ea305ac3a851098e2e45725aac34116a943ae0b591708b83125c2e04e7982da4ea2635c317264d319e0bb934098cb005490b4c638a1e456a62fc329221121660b58858975312a45d4455984c215625a3c255168d317616c93ba98b305dc9f24c57864e4c9241ec7151079109e24a8426871f129c1c74c538ade4f2a0f1c4df075107860f1838b03c13146007939e989f07ec0f648118ade20423fac56f0fe931062d593b2986f12ec98a4c298afe4c62611c52325451c762c1871c981705dc8b44bed867615ec37a4be5872a18aa5dac6510bed2ea625583a68ab3129c03c91ad071d155e2ac85c30aad2da628685df0d392d76131824296b308440c54b55862e0b143d84b478c4e19325a1ce711d16116c73c4b1984ca0d740ce8242962f0e2c1c382a6962b0394159879b0e912c4e21683a70956103a588c2d50d392c3e425878895ef029c391c0e709a21fa43a540158e4600520b8c84b0dbd00560b88015282d1ffe0ce8244802b05bc00a941f01f650723d3c261094e43aa3c4c5610db91d86253918722691c8e0b780150e461d8407e94268ec35084391d429002918ae0bc85da822b1e9c42a4015802a4fc408a45d58ca218ea2e9c47d08250e3e130864a871b468409141eb84c2129c8c441758876104208ac38902de05c408a8c6b071a18aa00ac1710ba605d400a81f3008d00562e993dd07120e3c00a8217234e17542e783970726112a036c397234d00562e98031002a50640b78171022a314c0368175009a2c4458b8af7082a0d142c781eb0ac60c6c09186b30eae1d8c3fc814d0a7e2c2463386098e061b622e9c015283205bc0b8811518a631940ba83890baa173c1c78c37043607ec2e98451281a2c4a2e9c16f02e20454a0c8015071e0e2410d8c6518a630dc0fd817516222c5c0f586b315ee0c6c2b1806d0b1e05cc57884010a7e1ffc3b08121014a029c5879285162907ae0ba83890b9e1bd463586bf16310056a0c816f02e2045400a81eb18ba105420841eb882a05d40b88401285d00560b78171022a50646328c5302ea00540f981fb008e30da00ad41902de05c408a8c5300da05d400a8c5d25fa2ea200ac16f02e20454a0c8c6518a601b40ba8389071e005410d8031235e315c3048c290ba6163c5aa840100a22ed49ea8c5926a21ef4860880f03d618343058bb322be442c3ff45d3a83205bc0b881150c1230a46328175071e0e2400a821b235e315c018806d0ba617540298c4127aa31649e983f726a22da43de880f0c1a182c2b792f50636302a304c16f02e20454a0c8c65071e0e2400a821b0062085c629806d0706004c9a18c510f123104121805524421e0440b860d0c160984253807d0c122d745f6831d0ade4c32304c16f02e20454a0c8c6518a60e3c1c480150436085c9a18c510f1231049108781102e1834009803100da1824391478982e205d48d785d30baa05cc9ea92f90052075c1fa472398a2314c0b8838f0706310412180550f122d643c08563102e1834305832904c2129c09180dfa5e601f200ac0df02de05c408a941918ca314c03685d50b9e2f9422a8b470e462d540f78781102e05cc00a8b42968f314c5aa8bb503da1e0440b8173168e005661180151851308e0ba817327ae00ac23e860b07de319c3228c6297cb05d40b8804696ab014c620472380da163c1a2840102de05c408a941918ca314c5aa8c41029a1d943fd8bb30e462ed60ba816f28592ece2b086bf0a7d2d56a0c816f02e20454629806d18ca01540f68781102e1834304c6bf0c112d160eb818a8c1305bc0b88115224a31aa06fd41902de) (q (ReplayFast.packedGroup 6 0x203640691590d39580625a80410b021142affc5a10a9d57f616b9368abf70e6c77d55f98e221a32ae6c4bb2b9932be1cd84bf195d57de47295e8abeb1a04af9c3370cf957c62c18682abdf073c0c555ed866a0a9aaf5c86d000957a60638004abc7033c00252a986720e4413595e2992b09ac9544c9399263252af3c1072bcb0cbc88055e384da00a2649c673192520be19a81428f1b096c3c6882d040608ac41755e1869e05329e9c2d727a5481611a9204abbf1b9c9f886d30b4215c42a854dba9b607b2aeec0bd018215f40a050778ae216842eb4e879c2639dc29d8e869df73bec7fccff90a6e14e483d4ff9a10214ec83b4efb9e6a3cc429a8f2e8f2f1e5c7808efd0a6a3bea3cbc7970a7614e47c94fe99ff23c2c29d8fe69e0f3c1c7f88f090a763f8a783cfe90a7214d47834fe99fd23c32ae4d1af2b91576e2cf8452abb30b8406955d1862e5742aebc4bb0cd557562c181408f3f1e7c43155d38afa04faae8c2cb0f55573e05a813eab9b09d404b55cb86ba09a41c855c98a264cd296fd2df218d571e2b885130b3a175aae2c4af0771570e33e8337054d57065468c590c022a22adfd20f0d0156f620e8406ab7712dc30b55b982f256aead58facab6f04d42c255b58bf617d41399128ab674fcc5b28412a2cb19fc33e8691066a0b5c8b255b185ae0b7433f55af862256b61868359022556ae3398fb4ab530004ad3c127022556962d386d89f7b0bfc7de55a385be0b8c2fd55a193e627ec1d78a02a6c30ea41d3851326c1567e08885a3022d56763398faca02b40541178faeab3708a41168feeab3327844c9860113cd565e0bc8004ab2b19bc6d05593845208bc8035591854a063257bc56915ed1d860b6876083d71c640f547a78e321e9a892c7132249563e1cb85da98bf1c5462f4b4789322d1aac6c07f0059456e291915aab17049c08855898a92104a10dc26b0676086aac3c32d0615561637386d0ab070e5c3155517882e545aac0c1792aff0e5c00255158dee5452a92c6510be935060058d408e4b07e4a9281ad0e4955f61f9930eaaf70b7c340557980223d4aabbc1c116b155d63738618aae7076c17555718e0e1b4aab7c6e70c3955b63d08304aad7028479055698a261a42ab3c18d031e06fc9cc5565857a08ec0d15563903a17ec259955eaac320742fd955f84e619a2aaec66f0ce64022aadc6a10cf955662e6866aaaaf14dc81450918a724242aaac6e70c2d44fe29b8408887705d421d8211227e4f0aaa9c2710131554637395318d0619fc8d79530aa9f00bc015954d84e2077aaa5c6e70d054ad637b92b4aa9310746df40158aa20052aa3c1c30315551633890a2aa87138434155418ce2359aa9fc51110b154f617f9036aa7710740fb8c0eaa7314d417e90e4aa6f1fb427655358afa1382a99c19903e15476152951ca9bb027405094dc9fd314dc7f455318a3a1382a97c66f200154b61369420aa5740043379008aa5307e40cac181032a07b2912c22b2449549e263916caa4b08aca6c55238b4e1c42a90c6a12a1a19fc2bd84e0aa3f1ea4276551d89ba5432a8dc6ad0be952c6a58868ca8f30a0ca3c55198d4220742fd8273248d545e26584c90f695456350868ea68719bc82e517ba68645eaa89c6731f855446879950f829e1cbe3978862aa1b1a84340550b825e3182a84c4dd0d05541e3398f72aa0b1a840c795038d022fb65f6867eaa0340c43389000a9ff1a0433f86e909c153f63388e90a9f71a8434654f989060872a7bc2fd1e194e2e93a81c3031a4e2c0c554f5a78a1c7aa72c2a1031d5376a6e92b729ca4c1c2d692a4a5730bec17f8f6ca2f7485496792b904c645eaa79c0010006176a91dc4fb247553c63398ec4a9df027477054ed8ce63c82a75c0071a7d53a6339908aa9cf14dc86454e5a60e537403292b6a9c713ec64f51eb845647aaa70c3650c6e4d4aa6fc457260d537616084fb25a2068461180d8990f0efc64347c58d3a0f463e283d0a9b721143055431888250c2a6cc1f903d9431699890c521854fb69f685e8a9af4f141534481890211cc2eb54d589ea534e24083bca9a3118484b54cf883648e28fec27f21c11d563df87cf23fa0e72082c4070eaa0412a66c381042d532e27a94c988fe0ef2a63c54d082153163399048a98707e48ea54c19cea191473854bf8cde414aa5ec64508c2473aa5dc07f009142fe17d90bea97313bc1f183baa7ab0d74121537ba72e11e49ea937aa96f0bfc81054b5839200baa59c1f928d152c6348836126a54dee9bd8412a95f172c2e8844b265d432e29b90caa95b154436c54ab84ea09cc01647378e6e101aa54c5d127b9529e20a8c8e87a70f4c3e187d6a94b190c9ec54a3a84a52868c580e4a93f1fac267549d8fa21012a4dc7350eed52663df90e6a92f07ec01e427d84fa07baa4ac2510f5d524e0d69388a9231454017548f858247baa42d4850dc5523601491b3005d522e1379132a29f453c42a54898e36521e0dd877f1065521642487f90a7d05fe86c817ea907146c28f92f88bcf20242f354818a9a104a0c1c28b030551fe008947d8016348aa3dc6a30d1951e636d941aa8ef0a2c75e547585f651ce0fc90e0a8e300447ac546f9eea19c47d150ada0be19c485651e783f2479a80bd0171e6a0bec82352238516488aa36c07f005151ae03f8046a8d3) (ReplayFast.packedGroup 6 0xdf415348ad86be035a454c5970e260984311911890af0c9418d8be08f230b1413c82948eff164c35c86fd10ae1b823a1c50d003a17943a1807a8b7f16fc79b9091211516fe2df90990a763ce22dfc5370a6a3cf2235c4030abe200c067c7fb0a7d02c606780c9016108ce119879110be43ca1bcc3af08d502c605880cf02d2059c47195f682cb16fc1bc836f0b6e188c32692bd0dfd033e0b4816b0162229c0b388a9163902ce373867e816302c406780b106be02cc19a816505ae0e44456818904da324caf3877f02d622e2456c77f01620cd40b5816d1926579c1af816505ae0e4449592a9116902ce160877f016602c446088c911821dfc0b5816d065e22b44338865000922b6456877f0162324c0b5805f11712306456877f192605ac4608387065e4f5445c48c18162249c456877f01660d7c649816b02ca23041c883a50d76099c495c2650051249e3bf80b301620e2c1c282d9291a23260a895dd027523060838ca091730e9435dc6bb1172001245acaf315e207a457a48ad8efe02cc058835f02ca0ce4954838b2bfa08523bfc0c9016106ee0dd877f108510361cb83930c3218742c084b3089902ce05880c9016205ac0b680b300fe219c43295e2816702c41af8c9302d60594059803f01160104af388c1072204b419e8163019e168c2d683a5081a22d4af1959711664f5445648b582d6232446b88b511be233430e8605080632da460c0b10166579c01f808b192605ac06782b527aa0e9435d95e3117322cc456c1e9116d1aee45a81e911710e9645f88c1000902ce058835f192605ac0b2816d18f600a45788b1915e607a4af38af48163059c0b580b3115a22ac8b180b086eb0ce410a40b381d202ca1b9c26b042906261ae943c821712d422640b386ea482c059802106ea06241d28373031a042a1b9c1670afa0dcc0a1410b874a0624059802306ea02c41d480cd02ce24ac0a18339065e24944938b93172e2e445c5810b172a1aec25f86bf096a113422a9551197524ae06685810aee04c435d892384da085235dc16717262e345c78b95195e2e421d2c0b300420dd416d80b1066a20bc2e682a702ca062c8e2915927360d549df41898166008416d81f303120cd40c582a6831307cc059802300420dd406680b11926059c0c483a5065e1aec5cf8ba3173a07a45cc938117420edc49543a581660dd4649814326de15f406383a48d7707cc0c48afd02ce0cbc35d895312aa2e245d5810b02fa31f463882fd27e231fa35dc32f03e6062457e8167124624cc49a8b7d021605f45d38c7d27e21aec63f4923865e07cc0c481e912462bbc0be8c7f0cfe1a1c3694aef82ce2dfc5bd8b8527020edc5c0892b875e30fc0fb8c76924707cc0c4816705fa1afc638817d1242248c0858b86816702c40b3816d0165042e08580048b7312fc29e4375816205b40b380b301620b6c1ba85b9025a324c0b2816701163a4c1c8835d15de24d40f4892a95df059c64980c722c62c2c0f489288b73059c492892722c50dd6058816d02ce00fc059c86b10da458a058c16d02ce0dd42dc80b3016201fc0338afb043e098c19c8b02816316e405980b102ce04ec1b9c339160902c60b380b1016a2cc4580833904da00fc010818d042902ce2dc8375192605ac0b68167115a2bbc591803f010a0ce488e813b280a050410a8b2b01462cbc2be858318ba4c745968b331d2602cc5948373164d16e61ba816b02da059c0f985b9066a2c1c45588ad15de01fc86b813a960f0cd405a95cf0276160464745b986ea05ac0b681670b7201fc57780c7160116e65838b210b712c060b6816716012c862c0857d160e324c0b68167018e0e94580c86b2bd50e960f981670042008c0c483a516022c8459a839b127624f40024b35928a250c0024b21926e24e40024b0782ce05ac45688ab29e60012580cc3b03ee31d257ec1f903f630e22dcc0e902790a5e4278799052d0dd659080e916420dd42dc8c9315fa022c5838b00966324944938004961724cc49a8004960f0b6c7498167160e07a449989352bd12c1e0b38b0496030dd457e808b16422c0c19a8b00960b249449395e896030dd457e8b2101162c04581c2db02ca059c1c8835d16052c06590837515fa0104011833d02722c02581c92b125257a2580c6830a3e2bfe1d384e095fb04ec09e83870b9a025a1bac5b916420b6c649816d02ce2bec1ba8b31019a04ec09e8b0506fa0e1c197833d0afa15dc57f8b0b16062c1c0f484bf0d7e2bf465d8c6504910dd60b6816710da21ac590837502da059c59a8b010b0216e457d886d1642324ca1a93bb06fa0e1c57f81e915fa090c0639596966b16e420a804a966303a459045b9964205b40b38b2510d621b4af44375816200121b9c5bd0b720dd41b985b702da1afc3708849109e1fe43cc87eb052a134417d839b186a48fc5d94b2182d605b40b38aef16422c9619c803f22b217340a04b2182da059c0b58aef192616fc1bc837506de16dc0b280131646579459481e9164a2c641ae82670492090c590862103224b3c1c8833d066a2ccc593817d036e1df490e8c4d10ba20ac18086ff26522cd43198b30a59f059c0b58b2319260b5c9678b2702fa313417d8c70ac070cbc1855159807e4722650c13b255a030263dc02905b24aa23e2c3af0f89312e63d8c4b05163282454c8a92bc5)))) (q (q (ReplayFast.packedGroup 6 0x185c13782149bd337a42b8857d0af615e48d781771f0e187430b84dd0cf24fe4199826f06fe0b0c16f82e105ae0854024933512222464453891720f248fc3c453358b9a170c2ad800102d24d2c9c08a8d15aa2b9438b851127160c2c18680f902261acc99a86d0a71728cc4c58ad502d2156c000817902ee47a408b8a5326c21e5c783831b0682048c0d39106a703156c19486e5109e214c891875f024603e418591e926c25054568536181f205e407f8f07142a065c4b4534b8002235446e83290dca214c3af812301f203fc18583a49bd315f42bc81770bfa37a49a2c74704314cd68f1931d15494ca6359817902ee1afc3cb8f07035625a298ec0610c6212328f1c58b092a11aa83cc6b30d7e0c3447c4fd782f218d41224f878afa15e4907874782ee0124a96804e815f17342e184d2815b02bc2be88eb0af2268c01a88731bd215c44d9857b0c3a013c0008179015a10742018fd72026269c9c08993045239ac0308925022603f479940ad82ee46bc2bd85790c3a37a405789a31f0e131c1419079030a1ddc3a387bf073e15ec2bc861d235e37a42be80af11d626ec19484c70506156c26e86790dca3b9c4dc884f015a143489193a09bd315f405788eb0af626ec2bc89a30c3a013c2b891af0506173400081770bfe26dc26e921d0cf2478c3348de90846107c76a8f81201a0474a398f2f05da045a6f4d301137617fc4db89b30836100c6f289a70a6a18c43688de8a60337c43398dd6a59f07ec10092bd9ece4aa63398f5ea54719cc6e152a182ee3e1c0fb914ba04a10748094f879f0e10747cb4d9b8d660c32057c57b0af218742be804f0ae246bc2638283000213746cd914b065647a408b80af25422a3456a8a53007203fc6cf52a182ee483c01c8a85147e4a563cb86bf24bb07dc81b40af8002045c0bb8911123223e43cb86bf1de640dc70080af1e99452e6cd867909ba15ec2be855b02ee0a9c170914b1232245c45383270dca48fe42791232829452e0bb84dd054e0b7c6cd921d0cf215ec2bc861d0afa013c2b885cd0ab60c948a5920f00722a14545923f12e217742f091331511452e5468039241d366e26e921d0cf2478c2bd85790c3a15f402785cd0ab605dc90d832524ba2a3457280390c062b7c89985dd1b360cac153837f05860b8418588dd01f21444091914b0d39366e2b8857b15aa15e4546857d235e00048f4811714a63bec07f841b1b3549762bc857b0afa486c19284dd243a19e430e804f0ae246bc2e6855b000205dc3028601150a2a2c54491330bba48fc19591e9022e28fc3cb86bf01fe08046d0523f82ee0a9c1bf82c305c2231c28892090d661afc1868a3ea43b05dc58b521b92321814480520f9bee47fe3398ddca3c717342e184d3075615fc33e51cba27204844cd80f9237f0d649444c6f89de4e740bc8177077614841f181e112b21a0434883bb0a4622cc29089b905aa0f8c1de939d09fa17142e8800105ae03541af8c6f10e600648bbc0e50e9e2104a0a4c6f800205dc0308163013202541c3942f054d30ae2ee817902ee02c46168c6f035e30aa8aec2d30bc21a7289ec4ef091d4466130807aa1af0ef49fd859f0bad434e0a880d4a16f044c197830ca1230e54acb5077813a03a406a4f37838a07241c84cbb8b060cf409f4cb789520f9c1d34cb38b4a0e9c2548c74995f1bbc3414ca1870a0b7caee4c7f8b5a0184257816307020d7c04c8c7f22ed326e7a582fd1e4931fe2578099012e31fc2578097013a02640748489190630e405f84f3226d1aee35d83a50d3e294235dcc8b0d7607a434f89b898ff03a404e8c7f026a137405f4c8b916e1a7c4f24c8398ba104402080be98ff03a427885d718fb0f7cae293ca98f712ac25b93d898ef296452d85da802b0054a7a4189802a062263ac01526c1135600a84d4918300544604c65802a572a62ec0152b91313600a95b2987f005499a4c3b802a41da61cc0152b8d30d600a93d2960300545804be1802a4aa25e1c0152acd2ece00a9430975700549c54481802a12025d3c01522b911de00a84769747005498044d3802a134a5d0c01527312e7e00a93b0973b00549cd4b99802a4ee25cbc01526952e5600a93448e3f005438f4b93802a486a5c8c01523952e3e00a91be971b005489e43d7802a0f5a5b2c01516c91ede00a87b68baf00542eb4391802a0e425c5c26f26cd031e9e780c725452e1e0219400970b05649504b8181aa0b6c07b4b7fa93647fa5bec3930c552dee22e84049693116c8f14b358a224652599c1f724ba4e223b7c76f0f912cc61148992965f07dc0f645cf814a2d222e4c3950bb50e260fb90fc82e72f0c5e8805d171100560b98389193600540088c8282e753cc9ed416f88660e9a00ac16f02e605e4160801501a50e261c48001002b563c00a43898ce605bc0b980d301aa0b0427d8c8b002232ca1c1c415181d00562e483890b9e0e0c0508014965b434c0f6401586160052595c0bf0506549a594c11306152c9e115845b24692c8e07684db89ae02fa26ac4d509b6175a590c58302852c761738b0784d60792582d29501a52c0e28e920e96032bec0d1836307212bf620e90c695f7068413281a295eb071411a819e95e70eac1fa4af18a2a42da577c271013524d671a8e3d08b638ca493c30111930bf477b48c18a2615ec2eb48b586fe) (q (ReplayFast.packedGroup 6 0x5dc6c98efe9983326c78b494f82ee3d3478081f91e39211e29484130b9a170c388847d0c62025c0b18a4d10fa24cc253803310991d662ba857f082202b40008583066e0ffc14185cd0ab605dc33b86ef0dd21d6415380a3017e211c660894f02260d6408b494f8702013c1d5817902ee0c443cb8f071df636746c9894f11f244c408088fd11c6215c1af83631bd3239c47b819311dd253e19280ff147e294452280390a120e6c4a781249b3b268c47589ab1372266c1cd8d9c9983156c05683ff066e15d42bf85830cee1ba42e686ef0eb205dc15380a3000202fc423804f08220eac0bc8391061a045c3cb8f071df637a48988cc12407268c1cd89aaa26324241cd89009bd302b400085750afe0eac374855b07fe0cdc2c186770b9a1bbc3ac8177054e028c05f884708220c3408b8efb02f23c1c3cb8391009e0a0c6f488eb11f2364c08088e320f3032406586909bd333044d589b9133636762849139129f253c3ad4cc1998203fc6c9cd93040207dc78c4d939b3e07e46cb494f8fd6448c4a7916b1b03130c2674cc1864a28fc5288a4500721424092875b0eba448c4a7896904e209cc132887d149a271c25086030f19253e16981ad0d39211e4d98ad1155a2a1448883250a1200e40b481250eb61d743af91230fd620b4268839b14d2211c38b833f0702215c4c0825705a60dea42bc0272251211e0bc817707221a6c169898104e2009c1398265112a078456689dd0942177430188008eb3013c20883ab00020dfc1c582c305be0b8416b829d061a045c3ac89b311aa2ab45428911014e00e46c68d8f0f13106c6c54759809e05e40bb87971e0e1d64475891711ce229c47b88f90e2e095c0d683410632253a3acc3ab1df6211c04d80130f122bc46608a8b118e215c51f80ff0eb1330601c841d084622cc0538ee695e326ac01c8a7e8f131e245788a4501fe56546ce4af18002029c26683a501fe3672423c1791e0e05dc3cb802915e221cc442888d10ca21bc19280390356211a578c3ab1df605e478381770f2e1f5c3c48af1148a233c4bc80ff00323302578c0a7099a22bc0d58cd08feb29fc05388c68faf00cc01a89a28f1336346c9853b1b010ffe0bb83ff0afe160c377934487ff0ccc05681770cfa0b8c15383ff0a521e24adb8f868f130ccc2e585c302ee1e24a108bb304291e263c481690fae02b40bb83330cfa0b8c153841507fe028c6f481f3050617342e585c30ab60e04126826d04c609ac83c8bb3087244c49018af125a21fd455b8adf266a1c64253848726c24e0431d47f58fea1d743af872b10a6314c35986bf061a25a45268a3b094e007403e5203913e1fd43af885318a61acc35f830d10f92bc60568de902ee0ccc33e82e3054e028c1ff87d70f1209b4131826b20f2170c2e58bb3226210e4126838102d2160420a80010a5207cc57887f50eba1d7c395885318a61acc35f830d149a045c253932900f92bc60569203050617342ad8ab715be1c642539361158e2bc499ac9e715be05dc31e8aa500d60164313941b1c5944c690181690ab6317c55b8adf113e279c38c84a726c22b1c91f91310c7a2a9403580590c4e3a3291fc98b113e2b7c539802d0bf200742f18d68a0f309ac131826d02d2156c0bb82190bfa110c62f8ab715be227c4c58719094e4d845639079226229cc01685f9003a178c66951318b9a2bc63638af0a0f3279c44f8adf0c7a2a9403580590c4e35fa3c4c7d70b020ffc29483330b96170c0bb90790bfa2ecc2218437221a248c10a8381049a098c3c450798b021f5c48a89190e2a02b44848177066619f417182a7000202fc1ff85290146156c10c94212406010c1c0826304d621a483c88ef11ce05b42539361121a44c447e86c711de21a42e6817915e21a24342890500d623dc3688059032638fa898c8e710d224540bc83bf003a178c01685f91a4a03340c988f68faf05dc137861328410ffe89883ff0b0215cc48843ff82ee0ccc056867d05c60a9c0518de90ab600041d58f87026a1d1c02480bf121224042fe861707fe1f5c47e513182ee0ccc056867d05c60a9c0518de90ab6000408d80bf247e2b5455b857322622a347c38747009217f430b83ff14e61f5e283839b103213443f587d687ff17342e580230bda0ffa7c3c1771f0e086291fc11b1bd20ccc2e1800102ee317c3fa85fd0eba1d7c10c94210e56214c3a3838104da098c1378c530ae622544ee8acd0d66457c186805100aa045c0b189489bd30ccc2e1855b02ee00c48868219124608542fe8381049a4874131826f01461bbc30b85810ae6110c21b87891bd22b3456a889513ba0ca441e84a70dca03e4428830b105a502c32586210c4a1c4456c4de9866600c48868177124608642fe821507020934131826f0dde185c2c08573088610dc3c48169015a487400080bf0cfa028c2ad8de9107a262c55b889f13ce2b7c2538719247e28cc0c99335022e0c34368936127031a1456353618b1212fc27f949f10094cd60bc830b28163c1a91fc9e7113e000406680c9158e019c0898953097e01547094de9800203e407f80fd06162c2ca0580c926c11e262e685cb0b86244448c88e710d223bc48a9079094e1e24428872b105a192c8e688010c42189c47e85dd120a0ffc246801300a201ea056c1770af215ec0578de9006202b410c83331f0f) (ReplayFast.packedGroup 6 0x1afc46a8db513011f1e07f82ff060223540538eb485eb000452483a512d24ca43e340e1864e00040bc81771b461d6c3af80e10e9a214c00986e503ba17f417a8585074a25a46dac0a70a160b440714da38002048c09285851b03029c1d240e1864e00043ad875f0e9a214c37285fd05ea16141d280a70a160382423c5c3000204ac0ff85730a82045c0bb8759015a19f417182a706fa058c118832707fe172c2ad80f7019651ac423812305ea1d7c2fe92b0908f05dc3ac80ad0cfa0b8c153837d243a13a411883270e2a000409581ff0ae6150408b85851492291c35b853b0a7213fc52b88471be116163c7911289d308c41938001025607fc2b98541022e1d64056867d05c60ffc2e585c30ab605dc629884910a61fb43af8123024a028c05382a706fa13a452488d501f603dc4a4816328d6150e6cc8dd089d300040bc80ff01fa0e9458580cb148e162425f84ff09d200447f8423183fe15cc095875907fe02b44dd89ab0a8608c22a0c0010a81150e1ff8759137604ac475832903fe15cc4d980ad0cfa0b8c2ad800102ee1acca0586d118a60cac1ad8853054e0c2c3af80a32396044a118c0010462266c2a0c32b2b5d08c64d988eb00020bb407f86bf022e130c7a541ff82561d641ff80ad0b9a0eac2c2804f0c3a36040ff89a3137623ac4cd8231006a21cc2a085430bfe26dc13a907b0cd1150e2a09089083a368c8029037204a0bfc2a18f189b47368c83590590602150c7944da385fa0bec7a68543215115062a085451b46369c8a582fb1e6610747a04da7a086107482c4da38846107c806903d05f63cba118c3ff0eb207fc4dd812b11d60ca46c0899b015a26ac4d1861d009e16141d5867d05c617342e5855b04621acc3698c53109e214c3e1875f0246049407d93a10146029c49285ff243a22cc4db91330cd203dc06585ed0c62004c4d7899f134e0ebc1e742318652156c99a82311b3203e42a181230ebe214c37082fd26b536663c78ddf05f636823c7c30105fa3662118d3451ba107fe6c083ff0eb21874095804f015a16141d581ff12322a34529803904621af42a1854105ea36d418093448d7b05dc35a81f91b8a106c6e446b59b4e106c6d542f582ee364c6ca4231a66a4e842a28d9c83ff36041ff87590c3a04ac027938b147e08c40ff86bd24b907fe1188d81271604ac480855b015a1d641ff804f0c3a1ad419387150cfa17343008a8903fe1f5c4428275259d07fe51f81771b6a4e0451f8db505ea24040b481772b72368c6e181ff05fe048c3af837b0d0e0aac50d42319b024e2c51f812b1202156c056875907fe013c30e85850d6a0c9c33e85cd0d661514629884910a61e3c3af93d30c022a2494a8123024a03ec05187f5127648740649387226619a450d80510bde1884319834112e2273412b81e904614f4e6ce80fb12764e1c9d087d7110a017c4e681e9277340b49d8c67320094e866ee82fb1b994e2e1ff87590c3a04ac02780ad0b0a0eac302938b0a824a84907538b8c0a02b43ac812b07fe013c30e85851b020eac700938b11f200e43388ddca7174cd495085431b3a0bfc18090048d6b1b4c9c586051c021ad448e8a5700724cd2700d25d1c0200e447c538b82ee28fc54886b924ba36d410081fb1ed949760bb933524ba3ea2980cddd243719c47004d8187fe1d6430e812b009e02b42c283ab02f20cac6c08311061a150c087833f06b60d541ab9301271624644848901123a23dc47188ef24361c54193859b02ce093c9508de71bba36fc6f98df70556545a9c5d30106563604186835706b60e043ac80ad02561614188810f01f205dc33e82e3054e028c1ff804f0b9a156c19281210eae1d8c9c5939b15d6254c4f393cd00a2015404b889ea737181441e538b952224ec4e693cd00a2015404b8884a6030cac6c0830d07021d64056812b062203e40bb867d05c60a9c05183ff0c3a17344d189bb11d620f42ff89b7259f1a848994d8186560ffc3ac861d015a04ac2c285cd0d661b3c2a2830b07020d641ab8d81137623ac4df89251326314c4249115260618843128669136d36061958759015a04ac2c2854506160d5c1c0833f22021504359800102ee19f417182a7017e0ffc30e804f075617346c09295254224045468a1b139a05a419288110fae1c541278855110a477404d82c7004225c294ac177259d36061958759015a04ac2c2854506160d641c0833f0d9e1acc0bb867d05c60a9c05183ff0c3a013c2e6855b241e486c19281250eae1d7c88a88531b02314c5464d818c06181456f8aeb12a619a42cd86210dfd04ae3ac80ad0cfa0b8c1ff855b02ee0cd42c08577054e028c0958135016a3604185831106b61b426c0c4110c3a0eac36b8d811492266c51f938b1b3a4a846f9853b1c01360630e83ab1b0226ec9d093009b03187420883ab02ee3604980939b25424a545424d81863a26cc45989ab0d7e142c370884f0fd636029d0c41102ee2a3456a92a104021e5a980c411266a36d49d08a8d15aa3bec20d9300a743181435f8a84a73710440bb82010c0a1e5c54253998b9a03a404d538b94a6181451f538183f20bf46d253459b8a370c20d82ff1b92150c6cb42f585f20bd46e14db582ee36d40fc8dd0a0f7268c01a8423083e21cc04b93910d7a41ea844d08920260bf482153359c02377417e8dcc9b3b))) (q (ReplayFast.packedGroup 6 0x5f41458f031f9219fc26981170226187430b8fbf05da0cb41ac826f03de0c341c887870da21abc3df866b1f8e0e7c31883c5077e0ee47e042af815a156c0008179141a23cc50283290dca214c3af8123006207dc4ca8f87065a1b5c4f781170d7e3c32146c0ad0d0508c60fe80ad01f208c414582fb11e627bc08e8683062205e42bc85710da20d6c185832d009e18746df4231814602b42ad8179190a3f2464086830cfe46bc2bc85711f8a3f0c30e86170a6e09bc4888ad5140a0c8408e828d014a1b946db88d510922154024931705d21e6c03f8ba3067e4774157825114524f544ee41ff83fe137475441ff82f213740ff41fd82f207f475481ff8ce63ab20fec0ad000204ae26e80c281c30cb47c340ad8b96170c0bc8177015a0ffc3ac867d05c604ac0ff857304620384a0586d106560d6c153830b0722028c07c81fd0872325c0fc8da30c322ecc32f82731b6a37146dd86731b6d37160d68df50ce6376a6d1c4390462325c0fc81fd025607fc2b980e128160cac3ac86d106b602b433e82e307220ffc6d191ff07fe04ac0ff80e128160cac3ac80ad0cfa0b8c2b986d106b60e440fe8439192e08c40fc8da3061603e40bb82a7014605e4023808104e2022c6da8dc50ce63f226e2c1ab001a33a26dac98b107a239a6d1c1791fda37dc023808104ce09c40458e831aca08a40d5895c992f10e40fe81ff01c2502c1958759015a19f417185730da20d6c1c8823102560ffc2e585c32b72368c6e58bb3008e40b413a82710116325c0d58d349b471d641ff8da31b6a18649d84db583fa07fc070940b06561d64056867d05c615cc368835b072204ac1ff8275008e4a8a6d1c1fd254656e421c80ad02561d6433e82e303fe0384a05832b0ae61b441ad839104620ffc023827504e2022c64b81ab1b0319cc6964c97931618044c2443982ee4af40fe81ff01c2502c1958759015a19f417185730da20d6c1c8812b07fe172c2e18177087236046d68bb3008e02047cf827504ce325c7134d818ce610e40fe81ff01c2502c1958759015a19f417185730da20d6c1c8812b07fe172c2e181771b4a2ecc02380811ef209d41338e1f192f08a4acc443982f205dc42341fd815a04ac0bb87590cfa0b8c0ff80e128160cac15385730da20d6c1c8830b04620ffc0bc843903f607dc0fe88479eb21d2e3398f5283fb03e4051817703fa3de42a1c6731f3d10e6051867d02ee10e495e44e98ce63d9a21cd5b901f208049dc81fd8da2186413a826904e61a1c6f48033107a227a070c23103fe15cc09580ad0b8600040bb8541022e0384018843903fa211c27485430d7e244401988950e960bfc180811d01f63d7c75a8949040202fc9c3836700c2017c80287112732195431e474b83fe15cc056843909d2150c35f8aad0256244407080010a82045c118817719821d2c2fe8443107a133478881f71df11d2e0188177192d150e274812b03fe15cc118854101c210e40fe88470062000408b8759015a19f42e18177149223e4019887d0a861d2c21b8c979b3a364c0fd8ef48e9705dc3cb81f705e9150e5248031000214ec29c811d01fa2c2c9c3836700be018434286870e22104c31e80d71dca03a461b44e9825607fc2b982310a82038421c81fd108e000408b817709d2150c52488f90066047407e887d16164e1c3a5806103ee104c3cb45438462000409581ff0ae6150408b80e109d2150c804894f8ce640c2423c001022e247456c8a5701fe1afc27441fd887204ac0ff85730a8207f435c86b7149107f61188439064e1c540708001025607fc2b98541022e1d64056867d05c60ffc2ad81770dc2212442a911509d207f452488f90066047407e887d16161d2c0fd81f70f2e10dc7d4474ba0623b0429b8c7f082640a20fec0310cfa05e40bb83470a8656e464b8f6d03fa08043a591dd24ba24440d486190066260444a85ef2a991d2e1a3858d0df9150e0bb81f705f63df2274c17709d110e60708001025607fc2b98541022e08c43ac81771232294c56a80ff08722bac36284e99e3a07dc78044398eb202b455b81ff0ae62b54000812b0a82045c529891901fe330425f8ac70d0a19f2070c001025607fc2b98541022e1d64056867d01c2246455b8a5315aa03fc66084e9097e1b14563868515d5038609581ff0ae61504056843901c2291455680ff0d7e13a221cc001025607fc2b98541022e08c42e585c302ee23e448886bf09d2150c5d984390f2e1d2c3e3d55720611d2e17d81f920d513a6000812b03fe15cc2a081170462172c2e1894f17663682070c231064e07fc2b98759015a19f42ad84e901c21d2c35f86b912922b641a280fb02461a143ab8abf0ec616540a5474b8eb202b433e84e901c208c4193812b03fe15cc2a0855b149224cc35b858f01fa295c09187570d0a1fb452384bf09fe13aa17acf150a6a3c5a070c4e9000204ac0ff85730a82045c1188759015a19f417185cd0b86038405182a318be17f4300874b0d7e1ae456682f515b11d2e000812b03fe15cc2a081170eb202b433e82e30b9a170c5248a4d0d6e295c17ad38706ce556c1c8871126fa09d4318806a81c313a41188327000204ac0ff85730a82045c3ac80ad0cfa0b8c1ff85c30ab605e40bb921d054e0df40b1884701c210e4a3581dd05ea1d2c8778123024a1f1c6c042f585ea) (q (ReplayFast.packedGroup 6 0x185c6368c979db63b9c6c781f7083a3162636c2e5009e01241358021225131a607082e50eae172c051828b01ee008409581a7015a17342e1868309a646bc2bc8617009220366ee81f71b4e3162400c61304311f8e2ad80a50156233c2bc85710c3a4d2c0188f868eaf0384139812b034e02b40bc81770fc6038409581a7015a17bc33f412b81c202b42ad88f302561d5c48c88010bba17bc2f8891711fa14343ac480181c204ac3ab80ad04e605e40bb87e383be0b9c33f478d8152039a3acc2cf101904ae05687570256191e30b84398af21a0a095c0ad11e61d5c48c8323122a03842ad817902ee1a0c2bc89010256127c1be8387070a077c2ee875902f2191c4008621048a23ba095c0ad000204ac48a8901093e02b4479875712320c8c070855b02f21a0c33f86e50ae20b9c42884390dae1b441ad8b950722013c475826503ee23bc3c68dbe887315c48d7800118aa045c21c81fc8eaf02b447980010aea15ec2bf84111222030c48483ab0dd21bbc3798c55022e3bec0fe828b099a4182070c0ad000205e40bb80e10aea15fc20881a711e6239c48886e902fa0b2c475833b18aa045c47c8f07062e06b411883ff122a1e9c434826d0dde085a1ffc33b02ee184417bc26f042d08c617982f6834f069c2ba86e904620cc462a4231815a00042bd80c30dd215d408b857b0afe15d420886ef04610c4e1898a490a7614e4772423183fa0a2c055906b1e520c0452241fd9d323b9c779853b062629220d3c57b0afe0eac0568001018615d420889ff140a069c08b89ef01fe1ba477d8c9b099a1bbc74c41a78aea0cc43748c5481c302b42ad800103fa0a348d785790ae20ffc0708a0d11e625844fb8a05065205a40d381a9035606b411887570622315407c8113065a1874027899503ee37cc09184030eba00344fd872b00ea35f403088788eaf02b450687150ab605e435986d10dc60d6c4288855105a477411389c3048a18843198649141108c605688f307020e1c62a81ff861603e411840e187fe0a342b88579235e07f42ad80e1034e06a40d6817d03fe18744dd88eb134626cc38a832302d21f8c1ad8757070e315418586b301f21b8c42988550ebe47740918227006a264c13388728fc726cc4dd89bf0da21adc188906b01f20a2c41e475786461c542e6855b06b61d5c3108c69136e18cc3188993134e08a4113858b092a100c8ee87e308d131a631083230c921d663ac88288eaf05e43348245136e264c24f822b236107fe2e6855b02ee0cb47c38c550062012435986d104da0d6c10b83910616185c07c81ff05160a1c636812318be1d5c3ad8a8d15aa1f748918c690cd61aa434c8ae498d31884319863113ce31a45524c6d8c2e17342ad8919120224443718849109e1f748918c6d0cd61884319863111de2414634c22918d131b63548699122d07fe30b85cd0ab605e40ff89191202244438a83230dc6212c6368651048a23bc115822719461eb2636c66b20ae18c4201890483ff185c0b4832102461d7c877885310222a3456a81ff0ca218c482b8403154907fe0bc824513ce08ac1138ca50f5903864c588e7064607fc0708835065a315435986d10dc60d6c429830b0ebe03e40914c55800256ba41ac61d009e3772070c03103ee03844ac43ff851a15c40fe80ad00021b5c08b83ff12c2262c4738969130203fc35f8f2d03ff0a2c0ff43ff800215c408b86d70af202b40d381a907fe1874027883502fa26ec475899b1366315407f86bf05163cb241ac9ef132a07dc99a43ff8352069c2b880ad0ab60ffc64b8a0d11e627bc1948c6d05e620d264bc3ff0af215c40d381a918aa294c47c8a49147e0c8c0b487150b9a156c00086e518be20f442a8031006a03f48ee887d1616089c8e4805f138d31560008571022e1b5c2ad8317106a0bec17e84dd1d3520d600081170dae0bdc62a871518da20d44884c6d8e2a05a43d6884b21de2044180812098ab246456a816901fe44e462a910687ff15e42b881a703520ffc00081170dae46bc0568c6d141a24645298ad5051603fc7918f2d0a6a3c92636c1a9034e00042b881170af202b42ad8715087205a41948c6d13de281407f86bf10223cb442a82f323b931b638a81ad0352069c0bc828b0dca212442888550fba20b48ee822705ee292451f89c7055e2d74131862100a219245268fd7148631a62c582f9892a100c23442f785ee0be47964439800215c408b91af015a23cc47c891105161afc82e8f2d0a6e41921ffc6d7015a156c19f837d1f0e00c41ff84390e2a31a447988f912220c8c14588358d7e329c41a4c698e2a156c0b48329106b1eb43acc84b0dc910e60008117015a156c506891914a62b54190828b02d203fc62a910702450ffe00081170dae02b41ff8a0d1232294c56a832101fe447c63682fd18a90ffe0008117015a156c38a883511e623e448883230d7e1b8c42a91dd194e0bec63442af82f2098c12241ff82ee262c4738db518be03e417d803103ee25a44ac832d06160e0410a41fd815a1a0c05681fd12c2262c19188e70b9a170c2ad8179235e15e42b8897113021b94429875f03fe0a2c7e184d31f7e3f1420e8537024507fe0bc81fe846302b44fb8a0d0652156c359830718ae20444ca88531f0e1d7c018812283fb07f405685cd0b8600040bc8231051a131c2bc8571055e) (ReplayFast.packedGroup 6 0x15e4056855b0642048c3ae875f0fb2214c4088a8d154a100c24a8428851b04dc2be857b0ae202b42ad8ad512220c8c99140e1826e46bc2be857b0ae202bc0008177022e1b5c0708a4902561f8c7af82ff1de907fe000817718d904de000828d0aea15fc20883ab0b0602bc0bb86e90ea61bcc09b8c550432045c3cb8911150a26cc52480390d7a36742c28e00826b05dc17b412b82ee249a056c0af015a05dc6c18789026a04ac2c085770afa27dc1d584111ec2106c7b2412b9b0602b43418d830f1202b42b881ff0255360e05780ad000205dc2bf85750b06104450286e90de631b63cb8c55022d1e2605687890d0530de75381fb1b05249e49387e382ee3df495c8f008f1302bc056800102ee15c42be81ff13de375c08b86d705f60bf478041ff815a15f447985790ae228343c485fd03fe18723c4c0ad0afa23cc2bc89f7015e05dc1898995009e181401c8db0862705dc10c832d0fc503860008177022e1b5c3cb40af815a1734000817902ee03842fe80af062630dc506878903f2265410c8c6d0ae215e42be91af140a27dc02485ff04da282410b9133065a27bc08b86d705f60bf47a28f0d08363cd41d383d9195f00442df4c6d815a1a0c61bc31301c217f405681770afe15d42bd813713ee10441d58219132a080435e4789862602b43c4843913ed1e260568313141a03842fe81770bfe1814504899504de085c19c832d1bb604aa189c0ad18da1a0c26e8c6d0f1230dc18980af05160a1c07080ad0ab61a0c26c84c70afa3adc75d841b0cde539c54692ef1201325e8d0812098db30dc18980af051603842fe80ad000215fc2bd8583026e030c6e28d86986f0c4c057828b015a000461b857f0aea15ec2c1841101863ae261bc313015e0a2c0568c37235e1a0a61bc0ad2a123ae23c4c0ad08710c4e0568c9701c217f40568789026e1a0c61b80e10bfa1e2409b8031015e0a2c143855b02ee131c2b8857d009e01241368217065a1b5c189841b18da2a3497b8900862700042be8571022e1004057828b09b2137476f83131d2930de07085fd0f1204dc057828b02ee30dc2b8857d009e01241368217065a1b5c000857d0ae2045c8d784dd1d2e0c4c7754c3781c217f43c4813705191e2607081f9015e0a2c2fe80ad02ee086462c8789137617fc4db8de90d0617f462c91af186e0e646574c3782ee17f410c857d11d646bc62c85cd1b1a1f5c4398275186e44cc8b78caf89ba32ba6c6cde309be36326f4c17701c217f410c81f918b202bc1458789137617fc4db8287015a156c6e286830ae215f44d988eb080604944d3875f10a6314c35982fd0d6e266c4df835b1b4718c49a9478981c202b400085750af6160c20883ab018632bc6e28788995f36342118ed4815f03842fe80ad000205dc6d18caf015e15fc2ba857b0b0604dc20880c304323ffc76381f918d132be6578da301c217f405681771bd215d409b841104323ffc0fc89949bd302b44fb80e10bfa05dc50685ff0c0a28244ca826f042e0ce41968dd71bb715c43414dd793de23cc5068001140a045c36b80ff0d7e3cb26d1c0e10bfa32bc6d18dc51b8607e462c927f09b20eaa6e2c5fd0402107c62c4da3995e03842fe800102ee04dc14684c70ae215f4027804904da085c19681170dae1364a9586d71b463c7c6368f2c9b47326c82394e720c9326e29d8c9a826f05dc2c1804f00920cec09b4caf815a325e2bf843898d326ac05588ea815f02b421c80af014603842fe80ad0b9a170c000817718d2325c024804f04da085c196868309a654c42b890551ffe1b5c08b905d1e4614e464dc3011491325e056857d0d0531a605780a301c217f405685cd0b861a0c26995311ffe40f46eb81f908463162057c0ad0d06038426391af0af215c463484dd1d6a3b1c63680af1d8531b60fc841b21862a3454287bd0d7e496a634d1af18d213747634c69815e15c426380e109ba3ad47688ec303f21b5c17681ef2596430a3f1c049026f09b410b40e1826e137407081350fc60a2c3398eba8fc704dc2bd857901c204d40fe861d0ae23ad4800866f20121b5c19681370ae215ec0708135200202b433790090dae1b441ad867f0af2187430b826f0afa56e41c882e705d21abc3f19003035a239a09bc0e1026a04dc0fe8753815a32ba0fed477200904de05680012be2030a09ac0ad000207f43a980c3026a04dc2c085770b063e1c4fb83ab082218748a58dcc8ea702b40fe89ff0d061bbc2bf8ebd075640b4266901283fb02b42bc857b0afa15c44fb88f3025607fc4ca861d009e069e01c8dcc825728144798a0d000227bc36b811701fe1afc78e40e1815a03842be95f082071e1c3a9810281c302b4070812b034e1a0a070c0e10256069c05681fd0af215c463481ff132a013c0fb920e98d32814506800113de1b5c08b80ff0d7e3d32070c12b034e0384056817902ee31a42bc861704e619fc17385ef03bd07fe1968c550da20d6c0ff4c698256069c146480d8a160b54878464782ee09ac323475782ee191e196821483fb04ac0d380ad0eae191c00080ad18d202f409581a701c217342e1817902ee1a0c8d785790ae219fc26982e7101a013c024826b042e44a4196807f23d2045c0fe828b1f92003472e480d901a0a2c64b4c698eae04ac0d380e1015a17342e18c690d06137426991af0af2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c404955cb8e064f649bf865b250157263f8885ca71f1a9415c8690a4f3107491c521f874e0ea425484d485774e3c15d836301a53cee79d83c524f13cee90f8f3aab8f03a4adb55c587e200aaadbc02f005212e41fa55b388460804a0d55af8a52431aacac3c5079a355aab3d2af017d555e28c80beaaa3021c034554d877a4fec5b2538d84ce4e32a98c1e91ed11b5665d813f0aee1b52a96c27305b20e4206fd1b50066037aa95d1a70429549e381863aaa2f052c3b295099096314a159c2c703260aca1bcc49706f106ee2f081bb22b9521e8e6801d0bc6521aa7ac59b00ba18a4a8854d385ca07728bfcb4700ba0d3c8bf50e9893243a2917c58d069a1bf4917869c85631bf43cf82b0824715bc1948122a93f0d2c2cc814e9b43006c164850f01c9365e1be838704911e3e6cb878f1b41526e30b93f50c353c061aa8b949deb19bc3398f2c9193000c08883970f2e292c4a5891301f63c044648ef4a91b0e5caff54858e321c545705477894a143c00d82cd014a4652a39c035014a32faa30d3b5235a3e3aa2cc0030b5a169406a43778e7a1cac3a6880706ee0392a1ec2e7072150c63898625093e450a960c1690ade4b04408541384e617c49b3480b8a0e0e6c40543d18bbe0f445b45405859e1a72a00c593228541d681d907505fa402a9ffc38706fa1c443768668a7db534c1fb4eff868a05326cac60f0cd1364e1d784ec9823364c6ca8ef503f63bfa5b9c05504a601ea5b6cc1116e62dac2ae8b6c96e7157c2b28b72982315a42b6856318214f6e25f858928254f4e2cc9182a79b03ec2ca910a9cf339e43e183ce9cc7380c73184cd1cdd4ee62bc91f58962175a5c3c4b5170d4466647833900910136197804c86f316441bc501d8e3247d27c7c4a7223136a66d493b9203a08046e34da99f1e36a40fd8f62a77307e40fb8dec8f1b0b343c653b181524e6625282cd25b51eb605b80f6840b05f43d6878b04094e2e2549136a70307840f2826b18154d8e71b959b1f694c6e117822b1ca1204e1958357072117a632285e90c16203c409401586ba00521ebd31b27fe0f5c0b751f7836a4fb48fb535b8a4212ac2eb534b8326270a752cf651d4a21929a2c70b0c714ca612f8257136d4c8e4e88a9f0c4a2aa298ed38304f20a3297bc413153640dc9c148b9800222e2977c00101a616a406b52cf943e064c4e852b99d8622f2958c4f507794a8e430876b27994a563198244a2ff45fc0a7525d90f227ec0bc89c300d6064c02c8cd8a4b700a425c802ea41f007c7b289c90976189c53651ff9196007c52e51e9916e006443a51cb9fea06d47ae51b180b224d2772c8bd1dca006425c887aa35f3b0c0c9801f0032272425c8874a343195c31e515382a2034a8a5c6570c7144e600080d2a2270c2c18686cf01f21acc8f18980a20f12bc255886f21e3006c4b650a992e22614437804b12b2186c01b860319a942261458d12a0f7297425c8888a0af51640d581b51f8d3a9600e88c29d3b3a740d78ea4a07b10540bb81f302fa00dc302804b0c3a36c281bca29140a09e45244d0f835a343a7cfc1771f3d409600d886ea02734f41e28d3ea01b06b468e83c51a3d3f5e0d68cf29f533434a308d0a9f3f3bac6844f81852209e47754d3b85fe0bec69d4f6d92ea25b41d7897c9ecb006400f88809e83169c3684ef39de63be47754f358a16143c5304f3382f256e417e8d2a9dd705e47754f2f9df234f469f83c51a893be69b183cb079a40ea779c1771a123dc41e58f769dd7346c0d68d449dcf25740be89929dcb259400f8a169db7269c1d789ae9da323f448683af12093b1e05480a512113b0e4578193116d3b064c9803f11dd3ae647588f311ce24440be81fe85e70bcc2cd8eb89d7709cc056817902ee146417285d70cae077a75cc2fb05fa1cbe0a5872f0df93a9e38c825f0f553a8e2ca859b15953a6e0bb80b5054d3a66000831106ae42da74bd1470c7122d690e817902ee22d41224e9584ca090a082c53705f60412700c5f303c11b8e250856b00f21b8c425873a9beb08a411585589be3454c0c24de9815a012409385509bc705dc0bc81e1015a008417280f103be175c1358ddb8952012a6ebc1e112c13676a7490489b1b02ac05488a69b0710c42078c6d895e0122634cc69132931560bb82e12b85249e0008a4901fa2c2a456c4b1096617d23f1c17902ee3a747518cf11d4a0f340d7896c8f1305dc1fc87530fc6342c68683c50f111f8e0bc81770ea606bc7aa83cd0f1329c42f08a6c8ea726144c485df12d91bce015817711b6230c45785e51a260074432458584d644a22a1c1790a862d5c33f45438bf605dc44f8ae514e6262c00e85e51a2513a60bb9421042e136619d867e85ef2a8c1d78a70826f22b40b140e180020564089806f0222152c1ab80af86620c32056c2f7026e15ec2bc80e1015a1874057817709b213a47af85851ef113a60bb80af09d204dc0bb82f709b215ec2bc80e1015a187405785430b0b03840568137235e15e4057817703f6268c211841f1f010bde09b857901c202b42be804f015e05dc6d286731b590a3652b8629138d02b609b91af0afa15ec2bc8571015a17342e1855b00020c4c1968c550bfa185c7c386b30da200c4024835b061603e4089828d263a0bdc48289191202100c2c5832329090bde14681370af6) (q (ReplayFast.packedGroup 6 0x2a0c53288910d6b05f401b86b510311db64c7897912fa2f2c4c0892112ba0d4425f876c9d731a9432a8d9b857e2ffa685c58702ee05e40db83ff00022f14320860f0dce1954632840f17fe1a4c1ab859d0232342c6cd8ad9150a2ab44a48a690e26059c4054d9b82ee3bec3cb817d2406267a685c98f12f225b44ba8bcb130224844b889690a0e12543629124840b02b42eb800101862cfc19e858702ee05e40db83ff0cd619941c0824d04d209d42fe860f0dce0eaca13830d2baa046489b859d077a2bcc6668205131e25d4490963f12b9333650889fb125a58fc4e14205805a0ef40bc81770596332c58f899f14ee29844408c7713921c4c1a8820499973b9c0be8925137e58fc4d34b3f867a02b400087050e1616842d7870f0e3a0c34335860f0232509c0a040758bb605dc0bc86a5036e0ffc03a8b3f1996145c28e85250a4222ec45988af07760ea4461802f166d332e05680010bae1a1434385af01b52cfe05680dd0d46175c34392ee966f05f458f40758bb601d43518b3f02d603740bb81790d4a06dc1ff80ad000219d42eb8ccb049a0e1c1348275005203549a385ad02aa168c33283bd1976104cac285fd0c1e0ff475c8f350f522f7c4b0897910de25f44b88b3712d9332e00080ad0bae1a4c0b580dd02ee05e40db83ff226619ac5ff85fd0c1e1b9c37894cb06ba0d541af83ab15e61904adb8f350b3e121423d8119280632ec75c87a917be25644b0897910de25f44b8896d04b22cf25efc17902ee3d945df4b3f815a145c34485d70b5207fa3d4c0a5014e27fa0ffc0dd227101d62ed80ad03fe14942eb84f900e907fe2ed81ff0efb02b4977837b8d46175a0ffc68900e906de13981de80eb1a4c35280ad0d4619d42eb8587057e2ffc13a826900ea21e450189ff142222ec4e184ff01920d4449693ad29ea1d9c4fd87f10b3e13ac25f8a0480eb2ffc134827304ea093405685d70b0e0ffc0bb8075137e263c4f588a311c20c7c0be82cb02da03240338957069e4eb402a876318861eaa03ac71317fe09cc13a824d015a175c2c383ff00ea3b9c4c989d912ba275443a88b7063e13fc165816d019203dc494801306a60dec8cb87a90efa13b400881b680eb1c4c5ff8275070e093405685d70b0e0ffc0bb835103fe032407b80130162019c03a82cb17be332c18f817d167e47743be8863036e43cc115822f1c39332e49293ad10e52f7e16587130ec61dacae8886125a61bf46cd899a80eb09cc13a8387049a25645ef886f12421da402a872b00f601d42508031006625c49b788e697ff44cc378839097bf09d4139886f275a24820ffc001015a175c0bc80d5268e16b40aa85a30cd619941de88cb1976104cac288d5070e09cc30783ab2b6e18a40ff8fe92c7222ba5e2d37f0cc92d9e24b87130b2e590a58fc5cf1f520f341e38f8c8f1b095c1288bde8a17142c3c645cf9a163e140d78f54815305f467885cf16ce02a458f45cf8156173a5dfccfd1fae33c25dec39b0aca1c8a5a0ccc319a6332c0d683c5198a2f94666480b893a15944054b3f8e260d448cb4b37966e2cf601b8b3c966f159424e8bbf166e1c4c2c980a910152cf62b2849d276220645a087d50e26164c4014b0d977a2cfc5e2964116192cee3899272967305ac59d8b3d16722cfc1cd83af19552ff6283850f16792fa6173818f03bd1ed638983510b261ed23ecc02d01ed0a3e24e85070aca202c14787b4840b05b42b284a1006e590c3ec84ff17fe0c7c10247d9806e12840b688070e5a1cac3ec92d300f210a45f4805100b210041258bfcac87159428388070fb22062b20c037276158fe1a894f4ac7b06ac0d68d36ac7758e48e58d28ac7306ac0d68d6a97934e0c77c9057179157267b786731f051c061a68700a5ff57242754dab9b922f566f981f91b552f36389834725fe57425e5cbcb0abe15945ea4bcb979a15745e5540182fa0a429c2c713280147f6366938484f709ec8fe5637881e151c9ad56358a2a145ca9256338f7a1e1494d56318966175a698cd310732341cadc81791a6e07841fc81ad2c5f0f144b6562d8b3e168c0374b1d854a302cac88b1d0d012bee57d81a3278a204ab15c1270179037e12c80dea65b0124996804aac530844220956eac4f2eccab74b17962e30d2b12c4152add1c8e2858722ac4712ac25c8068ac431a8434884f32c3f13e42eb55e788de103a65bc3bb077232dcaf3561d81d2034a9f4c32f0285487e9f4921f0771586e2bc85d6ac3316042eb5617815a0eec9fd93130bad070e0e19590a64b12bc9925615a7b2190413493d4ac27559457d8390ac2316742aa560f86aa0d7c088560d90260d8c088560b847a47ec1b081a2ac133394b03c67319b9581625a861aabff14e429d9022a237174488d55fd8b4657f42a9855700ca15cc20755fd8b464a92afbc39117224932635c31704f231ac3d18302a5a7095c18f837a9dff01e49698efeabe31b848a884ceabd709642b780dea71b008c9c64c35865630d28c7c715092a463aaf4c59f0952175a14bd18101560a5aaf3c5a518e9565e350950d0af619faab4c355031e063416c8b94a3db1474ab440c787260fbc0639596a2df111c8b747e78fce1e148f68408a4a30df41c382428d631ac426b9250a43f169490f55e58232044c197936ea64b018c99255e384ca07741bf8242abbb) (ReplayFast.packedGroup 6 0xaca0b81e482c312140b0824100dd0b761c98395072e09cc89982e70152063c30e81e70d0615e428e925709c20b7422680b7008200aa16ec00307260e5c2bc851d09c2113405e8021008d0a4e47f8c5f14e902ae1aa93b281531a8c03ac293066201d41cb83930eda19dc9d8818f00060e541fa8d0b0cea02ac16e8583005a012c37787b50182482c44780a910da0684433896310e2259c45888e9058a006c57b486d8156170c149833105ba1a9403a8677072619d42c1839507ea000c9d886f51a1600b43da80c1072e1db4025920b111e02a428386ef0bfa063c343868918ca0d540cf8bff049a195499f886712c625cc4ad8b3910e22cf4586486787260e5458f8867201a354a433c01d003e219a3dac2e90f691bbe01683310cea000c35286ef0f6b03dc27c80c30622041c37cc0db057e0c32377c04b005a063c0018393072a0304905888f0152465c939839b1f52007444340a980060304016818f13ea26844b7888301520064462458384ea575c05582930d4a1c2c5ff835506ae1a4c2d2864085bb02ac2c38075072619d4685839507ea0a4c1cb876d0cee4ec40c786b30e0a1b34373937d226619949bf819f268e093413a86210b4a00b416e85831502298a2c1c02d033e1be42c189a118ee25bc4e5888314f2299c18f82cb02da128427f87b48b07141c3778583093a129444346f98aca157454346ef87260e544c88b371381160e38986f9224a2184436853382da1cb216ec9f5140227e4509892f0a0e12742b291248157175c374807527620e5c1c9876d0bae160c0278675000619dc06185751a160e541fa853305ba25bc4bd897312b6465c47480ab0072362a299c04f07260e5c4fa8a0113f2265c47a8a070a0e12741cd80391ff230f487d8de50a66442a16ec075072619d400186770bae160c0618575072a0fd41cb876d27620b744d689a1240626d447680ab1daa3b5c29a8ede85bb0a4c2eb85830aea01d400186772762063c1cb817d07261db41ca83f50cea0b74377879702260d6405746ef9f2a29aa16ec3931f0619bc7c4429380ea0e5c1c9876d0cee4ec40c78003072a1a8c1fa8d0b0cea0b7414985d70aea160c37786e9022e4df48998efb033e09d45038983136a00b40be85ce852701d41cb83930eda1a8c33a82dd1a164ec41ca83f50cee063c468802d04ea44cc373829320823e14808908705fa26744f8817d12d50a4e3518d0b00ea0e541c983f511a200b413a91330dce1a94aeb870b17fe19d414983970eda4ec433b80031ede0d741af86410b3e046479a89df140e260c54389b5155e252c56d8251063e0b2c24e85650a0e4502468c075072e0e4c3b6867505ba342c9d882930cee063c1ca8a1911a232ac7bf8fa89957161c1c98cab195b19cc6a84cab87260e540da83cb12f6258c4b98cab195a0a2c40548d18ce641f23b6c57f0ed90b763518d0b052601d41ca839307ea19dc9d8818f232e49cc16e8d9b04d209d40cf802d163d0b7617482dd11a1366e35191330dde175c37386f10cd601d433b82931a164ec4939818f00060e5c5ff870b1b3631941af86410b3e04643cb8f95950e0e6c5574d9b9a1601d433b93b1031e0e5c6cd8f6f0d263e547ce8fa70b3a14d475c4d0ba76219dc173827317d22ffc335823d1a16068a9d8c26f0c2244ca939d197240605f4500839b13f1480e4d6839b1349465e4bd839b12e53dfe1c9839507960f347bf48d1834206341c983952b6e2c7c46889629edf1a8c6cd8f6f0bae0a4c33b80750006480c9399197023216bc2d48692a32f01d43518d9b1ede175c901948d232d4e96001959ea4e70e5c79a85571d71480e38286d9232f16743494f6f852619dc03a80030aea160c75c81170dd23cd61c98395072e3bec1e285be9d73281c52582791455366e03a8293072a0e4c35183f5143256dc01682e904ea575c5ff91330e1a1bbcb0f869298e7414c638c66f209528661c983951e5d0a4e03a839507261a8c1fa867713ea28f46cd8a1904f20c5c33a8a6305260b9c1398bff226619ac308940d17d10a4e1ca839307ea27d450c82c5072e06344b781a120ae3ae4899860f0c221bbc63b89a10bae05f42c38f6f18e20a4c7ba8f7318e613243cc93a49d7325bc1348275139600b40c98d1a9b3701d41ca83930d460fd433b89f5147a342c0c6896f1b3609bc13482751342067c4e5802d02fa07a4a988f51035e341a6cdc2dd1b35342e16e867704e644cc5ff8611057a2fa2468c1a107260e5458f8fa911a222c2540c393072a26b459b897a91a30e4c1ca8ef9003e25ac13c8966911f00bc4858a6311a22a04500897b111e007ca394b3f87260e54581d63b163d0816389914280eb19dc2ed80ad000201d458186750bae03040618b3f040a16a435ac0c90d2508163528001160602b42eb867501862cfc2c380c101460814a658d0b07ea1ad44ff8a1113e624b43898167101627dc307844b08f64dfa685c0ad0bae532c1d480e907f91ad605685d70d4a532c59f833d0cea161c1fa8d0b267a16942cf847b0d6a1db6307844a8d6b1a4c310833d02ee05e435281b707fe02b475c91330dea1b641c08275284e1acc185802d01f21db47aa87d51fae3cd44d98a85112a1ad45344fd782f205dc5308b3713553d5642d87650df2255c4f593ad11453cd62ae81770faa1fec29e84bf135e))) (q (ReplayFast.packedGroup 6 0x32487c455b872a0e4c50988291746248c0169485072e4a6445083950726284c2fe86b3170e1d842ad8a9712ee2a842b391cd24561b72445c0032b222e745ac936f06b60d9c088455b892e067c1c983970bfa1acc4148ba30ab611344ed85810a02164496088f09053000c1c0835b06ce085402281108ab7125c1c983970bfa1acc5d18391089a09342ad85450dba20a44248687145e261c3cd8349056521de1c983970dce1b4cac283090ae62e8c22645c18dce19f4aa582e301be0ccc449861701f20e5c2fe84a9096a110425885c10da6561451a8639061204348868b9d0e3e4fe42fc802d0146228441e891f11ca23c4b1f89068b83185c25884b50952124ca42833305c617f43428707173a1edc38f83910bf200b431e824d0d0e22843b093f90146170451089d312ee222c5508871858e064ca4345c1833e1acc2e086cf113620a44ed89d713be21c443b489b9566226c5618acf10e3159c0b693609053189c3258b3f10522c3c4c1476194ce298c52f89cb110629bc2c884ff0ec117060cf85c112fe261c4bd895f10e214042c887618ace07ae31381ea8b830e4c1ca8b1f167e30b42e089db13ae21dc4f185010b22159c2f187608b83189c5278a2f15662b0c18e8343058e159c8ee85c09143067c53a8ae1154e27a44c68627167d224e373826f172255c41c840df8dce19f4ab78619096627041cb8963146a16bc06f940b06f5037e4b1956f13820e5c51a83670b5e1b9c30c8c410cfa12cc1ca8a1900060e4caa582e30bfa1acc19586cf0722197c139826904ea284c035802d0d461a1c0b185d701ae03e4083855b262e028c44980df1226242c476891b11fe12fc28383272be1037e41e8a75154e26f44c688a10936007406f489393622b24449899d121d28d637386d32b0a15cc2d1810f0aa1258e373867d2ade186425989c11432000caa584b30dce036c06a85250d0e1b4cac2832b186a15cc32f865512c6175a50cc517143228762b9859d0bad28663429584942714841fa4a0f911e0a9a4fcc6e72ab52706373955b125d26863398e2e933b00cc62f44d18ace13448a886dc93232dc45bc8b4d16be2d841a694f4925f55bc4ce95850ae6552c37386d306561864259867d05c653cc4ad8991125d2676373867d2ade1b9c30c84b30e0a25063518940932f1c141bd49918a9604342eb8525017d24be259830b12d624bc4b9c3570c8125ae2b9859f1f351c0697f870092cf164424b87152581258e2a5892e92b7469c15349418bae02b42ed492f8cd60e0418548fb8e0a561247ac01f11d3173c6a981ad1a392346a12851101c7462c07143ed87da0ea428f802a856f0af415b8390919335c40fd8e2a82df10cc0b7851b075523169ad83ba8207466c1808102887705dc21d80049163589486348a58bc652223ffc26506ba1ffa447c127008d221e3398e4888a31b9c374845087b30f6465b486d8dce0e9cab78b8b0c2d219e3378dd8904b08b4919882522551cc639887b9007a0e8408d93e6909b06ac0da8eae86df21743f884ec81b3036406b80a102c50b762b2836e852b0a5416e483b8b8a172c95f47b5894a200a232c3af092e119216ec27305ce0b723ccc1a303bd142e285914f23011dfe22e95388ddf12949c2436f893a0dba372c6e50dde159c2b48b6e8ddf1b945b5856f18251b962b2856b0ada2dd22c1c49d09422c6a1b7c39b08490b768d385db02f2077a14ac0a9052a1a0a158c3070da50a56139913305ba0b9c14a82bf05820dba14ac273226619ac16e82e70a3a1b9414a84dd0b86000c158935501a60f04320836300be2e8c8e443c1872a0e5c030848886d3017c9b942b1852a0e54173851d04e644cc33582dd0dca1a4c00180a90ae24e7c2e186130726495c2c183970782505c0f2802b0196044c1888369267a0ac46578f068783184c00184c703e60e4c1ca839704e606945ce8391172a077c18a811703464d940b1933d1192219c1588efb0b7e459c1e183c107622a9c445890712821c5401a884c85632b5c525891315b62a744a582b10d72165c07d95168dcb0b9c34386330e1a068c1b7cb9d036d0a5617382730cd60b7489986130a3a0e541c992570b06000c05485d715fe028c05e829500422bbc9e181e6852b1c2c2c38613072e18842fe827305ce1bbc3da8315041e0cb40ef81e70da64e942ab8295151e240c5438a4101fe20f214ac3970aae064424e82950d120674058877f06e20ac42af883b0e5a214c37289e906a22bb2158ca4b068e2b6a14ac49d072e155c15887150ad621b4372836f06d6213c429872d0f3220ec5038eb9052920ee1c98395072e3bec1e185be85632bb451a8a0f14aa2b5c1a682c504f21b1415847b58e16161c31085fd04e60e4419f87b518ca08f41b183570d2606dc36993a50b3a05ec433886d146a2284507891b058a00d42b6883a90db15ac436887f11f600d462f486d863a1b94424884f222a1e648798a130f2228e2433c9f9151e24f45438a41237228723dac33f0e16161c31085fd268e19042d2859f0d260d5415e81e501621dfc5478887139e24f45438a4100aa467a3bfc7b511ea244c48d890f123e23ec191855f0efd1ed624e856d0f6a00d462f8ac915da140410247b5914221fc44988a506521dfa377cc7711fe0a4c01a88828b070ce42be83910bae2bfc05b816122b2) (q (ReplayFast.packedGroup 6 0x250c53f8583157614042ca92d90842449442f8665095a10643f0846515291bbe1cd8507099624ec54188851522059c3774987a1560f1484b4421893a0e6c555888d12862ac455d850102da165496c938510be1084416838e894341fc3399044840b29645308881126e299453b856502da12842ca84ff0409258e00080da92832a344d195eb120124f644c85df11390b8e38c871715b905ce0bb8179163e05cc0da81ab1fa905ce0bc8177128a354a09dc48f27c6092a06fc6e72a9619f417180df066604ec0b9826f0722258c1ad9585127a167c256894092ff02b41bd493d82e6552c06f826f0dce19f417183330722258c61a8359127a0d6c4ad86412ab6575a4bbc5db2a5625c44ba897912da263c0188b6692c71b9cab8495b86ca0d5c369493d8dce19f4aa582e301be0ccc0b98613127a3e1c0248e9b227125168068fa8927b04ec2ed41738dce556c0b948fb8b3245fa477c5a306b2043c0b148e58c4e016445094611c7a0a940d58e2c9143189c02c8e0690e31b5c2d086d28f3f059c0b68af88f3b007c2f18761a8c6358a396c36700dd156e669811d1a05116666c8ce7035a335a221c84b0b8107ae086911c82e71b9c30b954b01be0ccc33e82e30d46110c0f583910e0e1b4cac283090ae61544aa586e70cfa0b8c06f813b0c56185c351844303d6453419983910e0e1b4c184911d2b0a15ccaf48359102630d419f85fd0d66161c2ce81730f3a21c42ad84ff132205a42b4876108b22eec5fd8c2100ba1c6424c93d288b31c4c37e885d10c21fc43b5872d09da116424c814f176d1d866018c1917de1bf43cf82b28ab713fc3b08849222a1d8c3cd87ed0dfa23944508167029e156c27682b308b22fc2450c715169e2ee44508bac91cb1c546028b6311423022438c33305c60e4419f88710ec2212488a87630dfa305c5d88bf900ba053a438cbf7175e307cb1f8c14909b0984438479d86660b8c1c8833f109a0b1c47286fd16ee2fd460e8c1b06520acc3ce81692039239642d885d10961e741598b5b10222fca426cc07174a2facb1f8c0082e7213447286fd10b62184425876b0ec22f1c5c48173293e2f42472cbd917ba2f4c5ed8b5109fe1c54450c499258121365eb8b83178258fc5e74443885e10dc2eb854711f507ae06f83810dce19f4351861703d6110c21e85d70e0a1b4cac2854b2b0d134666c8d2908c6347a1dbcbbf109a3a720f5c0df04c6549c136826b07021b9c33e86a30c2e04ecaa5833305c617f426886d70da6502c2d095e90d0a1a1c2a88b8f0bb6256c1db80f9014601ac0f58ac113b2299454c889112fa189c2f180591d1507ae03582e301b23a6c6da8567107a2adc55289e7113e2b7c27f85690b2207aa2b3c9151da223f447789050c4e178c84e44d181be098ca93826d04d6082c1c086e70cfa185c09d954b06660b8c2fe84d10ace0514a7985db12b602b4051830b089a03e425484b111ca1a2434280d31d362282472c14500ce2b044ec8a65153222444be86270bc61fae02a8e8a8acf1344373861701be0e0409d954b06661b9c33e82e30bfa176c4ad80a3061603e42b3883d0fd61a144a3810712191fae07c86e70bfa561451a810d1051159e3738ac712a61a1451a44d181be09b4135826304121b9c33e86a30c2e04ecaa5833305c617f435984e309a20a9c051809f11ca1b3c38286870bb602b4aa685d7046612a449e8567156e2a944f3889f15aa2b7c27f85910aba07aa2b3c0f9107a251427f85670ec2213c42887eb105a133c25f8acd14d247344c049459286041c484493d89c6051406d491f9452288c481c55d26c12396aa580df06661b9c33e82e304120a9c05180f904c61a8c09d86170bfa561451a8545021a57a42ed88291143226c41e8aa515d658fc4f3489b923a23bcb1f89049053254c41e88e28ec3159c36e455b8e2a159c3b044d181be0e04ac3413b81be1b9c33e8397072a0e4c2ad89f9046604ec26848038b96174422644d18dae1b4c2d085510b9a15cc30b8703052709bc3354233942612c4add413b81be156c09d83592b0d04ee4fc86e72a9619f417180df0ab60ccc2fe86b3052620a4886889b0276185c372826f072230d4409833f06b602ac4509317272a00b431095cd00a208cc472880311da2bb453c84d1152523b62cd950f0df508ce55e8a25128a275c4bd859b0326094411948e591da239447f891f1206141c24e912491db0e4c1ca88ed127a04744b184cd002237aa4b1c3931bca19cc6e9493d927a3cc44aac6731e3d24f6266890b80223ce2476c39311da047478484cd1e0923b61c98db9099a36ea450c00301a5226e1718829221a000c1c983970666222cac2835b173a2c5c491802d262e034a445c5730aa2171c22648298666084415342938dce552c33e80df0ab60ccc2fe86b3054a0c2c880838106b6085401882930882286434942938146000c401816701a602d4149882915722bb4547871310ef166c405482998be242c2688902900725144aa893d12721346283839b09a11ed638a849d0ad61d86401884b0db917060b685010f69156eaa580df06661b9c33e82e31126185c2e088770ec220a4aad855a90530ccc3db818710511d861b2871e8ab71b9c33e954b05c6037c19988930c2e170443b888b07262864001839710522e8c22685450b02044c9fc80bf0ab6) (ReplayFast.packedGroup 6 0x1a34349872f16160c6c1a386fd10b6217c877872b12a6028c83b81210ada15a449d90bb1285254e49f8179262e308c0098023124221ac034849b04ba5854123807b00b224a21b7c2050d1a2b2c4ab836f0f4713fc2d9c67515750dbe3668a5701f60d14359831b159616540a587650f460c0c3b387f10ce613aa14bc2971596255c52b8aa914ee16541a280fb075e14040a584ed0fe21d9a14bc5b310ae0a5c51d836f126d215e4a38a4706df03ec39742978002140414b8b0b127e0d1c1d7836f0df90a5e280872f25b203ec42e8a430fe2364a102c68d0d2602b400086b30da61b441aa80d50a4a0814af483bd052e16d442b85b3130e258c5398ac712a62a9428083af06de4b624c3c8e3121a16cc76888fd25b214041b745b5821a580a2d9c5b30b69258e14b80ad0da21a3400086930da60d5406a8525040a57a41de86b3023615bc42b89630b6b16d42c98597130e29924b1c68d0da61b443498355000203542928205015a57a41de811b10ae15bc0b482970e261acc4b192d92a12216a4b1c947127e1ecc49b4857815a57a42588b8f0a96151c1859587070e0cac42b8a1307461a0a42bc4b1015a05e42f693d90c3209149f7844b00de0e8c9319212852f02b4368868d00021a4c35286d306aa035429282052bd20ef4565895715d62aa42ca81670e2a258c1859587070e0c54195832f137e284448e856f0f6629dc2588857131e0b2c0be898d052e2aec1d194fb142526362fe860115c617b494047b38a020ebc24b87b292c71c5405695e91552152c0868b8f0bae247453b84930ade14041d787b3aa6e1eca102c6930d1a1a9436983550da21acc2218205070e0c2c07c810d0f6a263439789bf123a315c57547b592762a44397cea306a61cba102c2050c421a3435286d30da21a4c1aa84430c3a000406a8525015a05e461a824512c626442cf85d726b64fec25786a10f6920a6301860515bd1ed61d3817902ee077c016899d0f6a1894548882914211ed63da89cc933b05e40bb898514da26dc59b8a0893234c8c96386290c4e2b8a4c3ca99127e2aa428091249053263c4df8aeb207a228a3dac95d1386264c43a903d13cd1b767468d7f084639b2250c86b114658fc83d43c980e212bc25c907b126e29dcb1f89c8840b1acc34686d30d260d5435286d10886081436e861d000203542928179079253ec3da84a106160e1c4149133095a12ec0349614894302b407c854b021a175c63d93fb074e128457f47b580020d5406a817707561a0c1958b171d360c2c83b80f9192212821e4c3c907560e9c359868d0da61a4c1aa86a50da2110c36e861d0002035429280ad02f253ec26f9337262e4f941f4802308ca175c2c3859f0a9601a41858247062a3d5442586e1123226ec56f889f154a279c01c860300b215621e4c6b30d1a1b4c34983550d4a1b4422182050dba000406a8525015a05dca7d83c9061603e42a5810d0bae4fec2508b172a851286051907707f2267c539939b11f90f2630e80ad06560cbc341804f09c241dc64883f9133e29cc47e80390c0a37fa102c68d00021a4c35286d306aa035429286d10d660814a7d83c909421b7649d8ea30f691286221861d130e0c2c07c810d009e119425086dd131b24944a98c5711c5261e1df83bb074e1874056817902ee0e1c195832f03be1a0c027846515fe128436e9077160624824b1c0ad172219a492385c71283103c2a842058d1a0f243508204924f141c2808aaa905302b40bc952727b2090c2cf86ef88ea175a1e4c68d0d4a1b4c368869306aa110c00080d529f60f22221d587065a04347c38ba306250f261df83bb074e1b4436986b32ade110c75187b50dde140456389af0c0a41c41e490828f6b2a4454683532606216c430884b0ed6314c0a5890101f2580a377c0ad0dba15942b58465156e02dc9f24443877e0e9c4928953128e255c49d86050a02164c65887b4840b1a3434986a50da60d541df83bb02f205dc35982050722077c7498c35062a0cb4ab7804f0886119425086dd124a238c4a98da9007218141e28dfa8dbb12740b38ea3224a26fc57586050f6912861df83bb02ee0f0c2808da9135d11962b5856d1231110e49d8a9112e227dc4d181671d460d4c16582571675081634680010d261b4c1aa80d50a4a0efc1d386d1015a1acc1c3830b01f2531c2a5810d0bae124c32d86172a4e0c4c1338265009600b498b80a3040a22144b8801d128108161df802d040a108491f8829107a3a8c434890d0ad61c5422186dc884305dc21186bd168200744394205931625643028db480eb1194381820526661a8c352896307760eac06f86b30dd619dc49380752a4e099401684a10d9a1bbc0b9842114fe24ec4428a91150a141c252855d22491bbe4b889790f3e2f2c4be898f093a261a250d33300ea549c132824d0e060eac35986ef094205cc24e89790f3e25f44c78565130f141c9c249278e060e441ae928d2a4d1bbe38193330d66093403a95270842099425040758cb601d2250c93b15062a4451f897113ee059c2ca8bcc88cb258c1dd83ab000202b40bb80df0d66128423287050d0e1a0433e82d728a61bac36582a701aa41dc05180ed1d36175c5b684930dde29844408a6514e229a40b6871726c11bbe00081191e7644c42c1c92701fe03ec4a44465877608144c386ef1556)))) (q (q (ReplayFast.packedGroup 6 0x456adc834f02ee051c50182a7066a0c5419b890d060a2b1c08a8c52828f0d3c38b8167059e0c5c18287a50f421dac3d58225028d0bbe0bb86cb162e19fa111c94700ea000406d836101aa0b6c381898713b20d3c83b8687158a05dc35982ef148e1b2c3678b17158e2afc50185610646163c42b82cf04450bbe0098493158a1c5c4a3816702ee0d1417781e9135e4fe450182cf09b20e4412680910f6222443958b72930f05e44c38244937b021c03349b1ab2639024c6c22b1cbd261e0488179048e0994b11802c92af05dc19a9173054d254e0bc825104be276494a8ac090ab1b2433f47b580020cac74d8b2884471c540b381790dc2212442a876323ba0534126805104461ed2493c0b70d05215e07c80fd06160cbc48647fd986a19fa3dac39124a227623d1d56d0f551cbe52881e913c905961dd852102c91b3600080d50b6703b429ec51f0a4a14ce62a8680868f12ec31c4287816e044a142c285050e2cea102c35724a20c2a0b2c0ad21ad046e1ff863a80eb000435986930d1a081408d8075128e255c2c9871302ca250c27f853d0d9a2c2c1a386fd10c21a8c2cf80ad2bd2175c49d8493095e1594299886a8a7b13fc4ab85930d661b644a4833106aa0c2c2ae84bf01f214f4a0887fc82cb081433a868c80eb046c102868d0d4a1a4c05680010d6601d406a85250f4605942d9859f0bae04ec33a8abb0aa203e439745b38d261a343528205023601d4000835d01aa14943d181650d661b64198830b01f21cbc2d947a386ba02b435984930bae167c36c83310616062463280f90e5e2b8c25388a282cb1a4c34686a500ea0d740b382050d66059436c83310616319407c872f15962b6457183c989fe157438c93da82cb0004346807501aa149475181670236081405686b30d9a167caf485d7095a04ec2a880f90e5e1ed45658a5715c6159427f83450e324b5209dc17908da11bc1234075840a1bac751811b040a1a34352869300021acc0b2807507921b341aa830b072203e408980d5049a04ec3978ad913d6263c1a7952d04e2052c571806711461d943b4824b00aa129c3fd872b080201e429f80310aba501c55d43c980ea1a34102811b02ca02b436c859f26b60eec35185d72bd212b425780670496153433a83c90d42046c36c859f015a175c25684932bd21a349ad82050d4a1a4c00086b301aa0afc1c8826b1bc657543d18acb14ae2b8c4df8a911576247427f871927991e8e39787a3148a03ec48447a38f4644943f8c4ff124e29923d1c5690aca24021e4cea302ce25a44c7897d12ba25b44bc898512e20d142808565286101d634682050236059433b86a50d2602b4359813b00ea014403384af29f61a8c05485d70792167c36c43c99d46059c1aa830b072203e4136872f029228444f58ae3137e1dac165834f0e324b4a0b2c3c92a4d04ee751811b040a1a3434980ad0d660eb41dd935b0b3e1b641aa830b01f21cbc56589eb069e052c3b387f10f4613b203ac68d040a046c1e481a51d46059c33b80ad0d66092c42b841102761b34b1b84af0bf200b433a89530e260d4c96c807510c244543b58165275a189444c4953874e2a4453b8abb11c70e6c0b948579d46059c08d81770d1a081433b869300021acc20586d906aa0c2c07c81130e5e28444f58ae305960d3c38c814b0ed64b4c4df85b18c2a011410c43c9895a0c6e35080a8823705dc34682050cee1a9434980ad00021acc1de811b0db216c4209833106aa0c2c07c80d50a4a175c471864100de0f2466681671d461cbc55489eb27060d3c02e814b0ec61dac18d898f0596215c1ff89bf1996310c969485785962aa44f5805d069e19040bb899110ae0a1c716431b8c820d541c8824d02ee3c04a9689bf13220c7c624831b1c590f26037864106aa0e4420983bd02ee25244a38957127e24b42c4892907924e0c1a8862912423c04a968271124a2534435831f02da016445482851c59238e0bc818918ca01a444dd3d9048d0f2649f8957092609340bc81770c8201bc49483510c521bf442f872b105a0f24435805900f638b442dc1ab1c790f2613a83c90e36253208dc693057e046a18dc2850f5505964e1895d11c6097c12b89e107fe264a08dc2050d9a1a3433b86a50d2605e4359811b02ca059c751831b10b61c4c1a992d910c244543b5814f00a25854123889b199a0cf41c8824d11c658fc52195d112e9238e4e395d112b9216e0bb8a571552284448e898f068a0c5c19e82cb10ae0ffc63289bf13d601bc665805d03d2387242bcaa902ce05e49ec8ae31d4e1d8c0a7805100ba091c4f5431b82ca081434686a50d261acc42b8a571552247419e83912a5a09ac13293d9132226fc4f5806f00ba0c6a42bcea30d2605e40bb872f06a64b6407c88610ed6053c0288b19113632ec83b836f8d4207820b2c68d040a19dc352869300021acc585894712ae238c49f892d068e164c19e86fd072244540b289212a5a09ac132827127b224940378991125221ac02c831b83d2393a0b2c24d0e260d1cae8816d18560594435827512990a5e0bc81771c01046e00086930d1a035410286cd0cee1acc08d829706de215c2c9831b10b62c2c1a386fd10be1cac4a989638cea030a42dc1790d660d4c96c80fb10c2290c3b5963f029e271c0289615048d0c6e35988570b260a5c00080d5077a) (q (ReplayFast.packedGroup 6 0x1e461b387030d0e032457c45bda71e01ac9fd85d10b8e036407b80a30b7a2a4c5938a3b0f2227ca593c25d02da05e40bb801d02e62c7c8068b411862357c69b925d1f0254ea58dc4b32ade0694381807506ce2bdc33086670d422432560c99f18ee23f462b8a728cc312ec256806b096612dc1d3840f27f6509c137866104e6198c55e834516062c4c4cf8c7714ba2b044e44b1382f205dc00e8173163e40345a08d312c7635646b48d251abe08042118b26961f05e40bb85e5163e2c366b481f91a6d2c0e0bb897d12b225d455c896c95f312ec25b802b09660e44894890d0cce1bb430e83330cfd2bde0bc826904892bb601b86030ab12b6e0bc817715b52b8608386d695b70b9456bc02b03c12b0e4db85ff13751e5625d8794958300dc02c86bd1af92af60bb889110e622244408ab9875e36a2559ca3f096228ea550c5030bc21a7497393b495331864448887b1132227c444887d110221cc43c83af0c0209e48274a9590d24bc444f4a9390f621e443e8303862e0c0a53fca1b151228fc53f89f6951f26dc4d989a313561c642af93608f43195c2fb85f504ca12ac8d04795895e229402f863c8f230c0c2dec8f713b628ca181c3410f2209e43ca87a1060516ee2dd85bd14cd2a0650f8a9f148627ec53fc71914cf0d046354a638b22463a234c26103260b1c23448a582f212bc4e0863c88d30074452438f8e561f84416807908d2107c1c74a55855a503a520c2f90abe48b251cc01328c128d623a806b097618f2512c4750472022403549e98cae05e40bb85f70bea0fc40ee49db98a615bc64b498782f205dc13281dd2aa2090a488c265048921ae488892900b221aa488c05d00ae21d20ffc1ff115d14ce352817902ee14ca3dac4bb0d4a05e40bb8345237a06da299c5ef036d14c631383788a5f06b4716436b82f224c4494819306d612e425584b110d624fc20791b086d72534adc8179126e17e42f188571c710d1625d84b70059045603384af00dd01d629993fb022a01d400080db01aa0d8416d87030d0e276c3da93f306c2124c000817902ee1acc36581190a6214bc25684ab095e092c17183a70bea286402880670ffe0abc122898700960e1caea89110b120dac1a2893b126e21ac492892113c700dc402c01d16810dae2b1855f12010d160b388052306448c1b583450d362942488c94914922a144d993cd122114be298800102324fcc249899700de27a425d84b707fe012c2978949153629a444a8a8513660ebc02b80371af114be03789e30a5e254449d8937127e21ac38b855f02da1eca297ca190a5e1c5c52882f70202316a4f4c9e3000204649f9849313d212e4512850315a2254452889e515462a2c56e81010806189c7a14a2585c601bc0008119144a252454d8acd112a27749c1862700ae28be3398e84944b01bc297893b127e253443589290806288631380591cf927a6171806f13c6000408c8a19144227a4297893b126e24fc4a689290abe100c3138cb90f6514be0b3852f148629ec08083450abe4b52297c1670a5e271c4e6810108d528860378ad112a227942978aa28a634fcc24984a9096212cc25a88ad132e14c450cc5030a0229c2298c2e300de278c000811914322b444a885311545286603789e3000204644f48a19126e24fc4a6886b1252177c1d780591ce128662988a431112274454f8a5d020201542ef8e148a6314bc4e388750202015c707452f82ce0d3c02e91831c1e14c42978e7693d3252454d8a69159a27a44ee49f98ace239a3dac6d70f6a19fa4edc0750002036c06a86870a661b2436789db0cf927a62ef917e93c716542c8893e93b7171c056800102ee276c2a891650221276e8b089d78ba202b458984e0939712a425686169383099c12149bd878e25b24d8c68101ea31524cbc179048a091c13380688a6701d405689970a651c160bc81772a9d14ce299869087c702b41f1954c8d9b08acb1e45618a361a02299c075015a000406a87050d0e0c8e2eb82ef81da147c299411580ea02b438281150d9a175a08ac0750002036c1b080d505b61a1c5628703022a0bbc1918953121a15848944953ab7205e40bb81e112fa1366b1e8d07035e3da2191c94706c205e43438ac505de27641a784930e2e059c0bb84d90722077418a897d05a6254c3d891dd0e56210c48689b115820c8c5b4898d2c4629924d8d5d726ce2244532801d16e524362fd84b70bed13664ec84d90ac225f4486898d0cc617da4c6c17902ee1d0c114822d23951d0e0bc81770e8606bc0da8e1a921b02240334857845208b47fa474382f205dc71481ab1c7115861c389d9128e05e40bb952d04e209ac0f08ac11122019c4d788ad00aa2a0c30d804b0c0600dc6be44d993b24fec4a3817909b209c4448806700aa33640088ce089b327649fd894702f205dc4be83230cc6198499b84ad0966299454c806f074e251402e8ce6864725f45628179158217dc2f08d6b04563492177c49302f2091c3ff824504ce09a4028962312fa09344488ac114ca0b4c3a1850d003a00440dd4225844a05e4177411580ea05e400080db06c21c0c4c389d9022a26f4111822505df2634717422582f208a41168fca844726c4adc411580ea000406d836101aa0b6c381898713b241dc3438ac5128e05dc359822305de291c08a80f901f624340a3ccbb22c9) (ReplayFast.packedGroup 6 0x1c0c03a8367064e0f3c9c384690ace580c36b45678b8e02b42b384b5095e25022b3c5c7015a05e42b3804b02820e1c122855108de01aa2b3c5c7015a05e4254806b048a0e1c0a084310aa111a603a83cf270e1c0c1b385c7015a0abc19c839104da561c09f806b08de1b5c88e8de91f0d0f3e0848ae086df426c1e38d68864f1a4435285bd0e0601d41b393fb000205dc359836f034a21342348327055e08640188049097212bc2fc856702d21d7c5638adf151a2a94539871908ca2d82193c6b300ea1c0c2de869106de11a442681a5009e0c9c25584af0bf20f3c40287d710531f0c4424805834a00b42fc83a702ee17fc3028be3100a2212302c829158517fe0bc81771b7e36c40d58cd4879f069401683a7009e05dc43488eb1202278c47e43278d6601d438185bd0d220dbc234804f109a4fec0bb840f079e12e45a685ff10d223ac48289191b5200dc1938dab08ba2d3a2ffc40f169a013c0bb87c316a2103c5a687c3009e05e40bb85ff1b5218140088dbe8bff103c5a6804f0d6621cc4db89a7167e17fc3678df30fbb100c4d947c38fae00e443943cf8d6601d438185bd0d220dbc234804f109a069435293fb0ba202b400084bd14c62c6c194856f0dc2213c42887c3105a1d7c3ee8013010e4e1c07c922915822bfc57883cf1512214c4d143cf98ae3b6c1e747dd8d66000403a86910d4a1c0c2de836f08d212f49fd884d009e298c58d85d10ebe14c407b80d68a6315bc19486e110a220b442487dd034a17e41d384bd06ce4fec05189db01f24e1c028808900be0e44151899d10a626bc4d3899f0a62264a429c0390c02473452c475f8ade0ca437088530ebe1744978812501f2028c9c380d7010e03da234c84d034a1a949fd85d1092612a425884b5005a11a49948047157a2c6c53187150ade314c428885310961cac3af85c1006646d403e80a301ee3a922e0c9af0b82269a234c1a50bf20d9c0bb82af043201ac2b38031270e03e49788a9515be2a945398a3313ce189c234484d834a1a941b393fb0ba2171c2fe89cb0c2e186425884b5055e17e4016806b0ace4e1c06c80f901ee028c41e8adf113e29cc519884d13cd0dbe34886a50b7a1c0c03a83670ba2171c359836f16a6272c30b8619096212d41579587172a01ac07c802d0f222d8c06c4b5386de1b3c9f986910d4a16f4381807506ce4fec2e885c70d662d4c25484b1096a2be4035938701b203e45c8824d0246011c135802d0f222d8e05180f682474fec249817704322c6c55e816914c61c542b78123135e269c4cf8b618b221eca091c1771b5200cc0918daa94c705dc10c8a631549048e01981230eba1d7c395885300f2204422e8601153d2d4e35293fb092605dc189804f16b62d4c4428a8915062a344808a8518b21c6430087d70b1236a46fb84e525812d4e352804f16b64fcc9fd8b5316c2092c028806516c623ac48c8259105200dc19386e296c71f5c5b189b7137609842ff83290dc52d8e0bc825910520c946ff8dcd1b7e1b8c11589e696c31a940278b5b27e605dc25e8b5f12ea239c4ac898108061f5c6d54b5f80020a5c01380d696b70d9c9fd85c7097212bc54c8b0301b20084aee4b5382ee226444f8869112a21cc2ff80391b56315c29b8df686df1a442de870300ea0d9c9fd80ad02f21acc36b836f097212ac25896370c2e01245a68b3f10de24440d34b3f8c2e05dc10c8b3f11d624146d48829006e2cea59fc61702ee08643eb8b3f16a326ec5528da910522cea59fc61702ee08640bc8b3f00a2091c9c380f918ae269c02c8992969b185c0bb8049043222145448a7b151a240462c86010fae36a459dcdab08b637fa1b7c6d70b7a1c0c9fd807502ee1acc1b784a9095e272c0248219167601440328b4d16a222145448a8d147e24044e68c590c021f5c0f48dcc96a305dc0248219034e2d444758b53123200dc5a74b5182ee08643eb8b3f1376294c41493a118212cfe0bb82190fae11941948b4f136e266c59f85ff27412d3e12c88290dc5069e0bb8219113221d444f887d10d221cc0f485ff034d2d3603a836f27f61c0c36b815116752cfe4db88eb0fae4bd259ec873003622ca59dd3870a9a092a1b7c6910d4a16f403a83670b8e0dbc25a86171532036459c898512fa25c44ba896d11ce1c642c8846502d21eca59cc17902ee09c401081dc95334fec0bb8089010e020c894821916050dbe9fd807506ce1c0c2de8af900d64e1c07c807527f60d9c38185bd15f201ac2e380d90d221a940bc81770d660dbc01680e915322cde35081de964f01f4130825313c12a6601693fb049a09ac90e8619008e2a640b68a8114c61c5458d92f10ade314c019884b135e17064cf85910b812c6e0bb88eb1da236a257cc179048a091c157826524a61864581436f8d221a9403a83670ba2171c0bc81770d6601ac06c80f701460dbc3c84a6382ee2b1c4dd8ab914e51e46473898b0652276a2dec70300ea0d9c2e885c7000212b425984bb096e2bdc035938701f219849c7839117221e4434880d90f6a14cc07b8129022e1b242de897d10de25c44ba896d11ce262c280816d08ca298a2dec075097612b41b3870315ee01ac9c38661271e2e4400083910f221a443da85d10b8e036407b8129022e1b2429484b300920c5407c84b7074e103c0bb86b316360ccc10c865d0b79))) (q (ReplayFast.packedGroup 6 0x69e0068dbe824700044294105864e0a3c2de870300ea0d9c00081770a6204141578219087a185c1d386c90d9612ac08b806b270d04162988327051e03642de807527f605e40bb81a7082a12a4258842d087a0ea458d80c90056078458193291d4a048c4718f9f00ea05140bc817709be0edc08e8cc719a2041466748e382ee3044680889f9db6267a091c28f064e16f400086b301f2048c429c6c90d96045a0d3c6870e060d9c249800102f21acc1d3861b09560fa415c8853048a01ac9c38b91022e1b240d34853819205e40bb81e107561acc126838704ee091c0288151220220a4364867b09be213c545888512e2231c00c9192909f05e40bb81e10c361f0c424884d076e213c428c8eb132a0294459484f881e05dc60887d71b56180c2018a9e909b261430189589093367c2ff93a112d120a6207861b169a18143e18b3f0bfe21ba298c327051e036434385bd0e0601d49fd85d102f205dc29884ab09620fe415c80c924b61ffc0ef806b04d64e1c3ec912d29fd1f6630d840f000205e40bb8283243a02fc263867b169a18143e18dfb1b7e36c46f391711bd91f0e3f887c311d5150e73d8e6b083a35f20d3c40f169a2cfc0d3453181b21a1c03a85d1000214c4a7f80c9017914c6193828f0b7a036434382e30e0601d41b393fb0ba2124c000817902ee1acc16b80c900560784298854307220a9c13b80a3017e091c032867b0c322be455e8b1b14c63a94af5856f18a6212c2e04543815a1bac15191a88a6305e40bb828f01b201d41b382d7019200ac0f083270d0e16f438193fb055e08649fc85fd0dce028c4e5806b13f24e1c07c8db5107a3a942a18aa513ce1344366963a864f0a3c06c86870b7a1c0c03a836727f61744000817902ee1acc018804700920abc25484b1115a10fc03582b9270e032407c802b03c227e4978832727f2028c05f867b152a2b7c5728aa513ce262c2f088e4864f0004b1594fe851f036434385bd00ea1acc14786c90cfe12d4257840f0c2e4fec25c85f50b8e02b40bc817705ae1d1c531821901922c6c38281e11606154425784b5097203e40a88093243a14c4978428f8b7a036434384b9096a12bc03a836727f605dc359828f0c2e1b5c189804f1636298c194867f162e0cac051830b01f2276a147c00100ea0d9c3658117270e4e3c04486eb0721036603a85d100021a4435283270d921b2c33b80d9022e4e1c06b828f010e258c07b428f80ea0d9c00083270d921b2c06c811701ae4e1c34886770d4a16f438185d10d660a3c41482af067601ac1c88675095609ac06187d890534fcc403879b095224144448a9f1486287c54d89fb02d2096438c80ff14cd201e4db899911d6266c439899513661c64130834102d203fc635479b8c36011c000811702ee30443f8879b17aa1f5c29b8df703f236b23ebca8514922b3430193a08f3737246e18dcb0a6e40da147c07506ce000419386c90d96036408b80d7270e4fcc0bb86910cee1a942de870327f6174424985d902f2115c0358245055e09949298675018603dc01683f109620fa4497828f1b521e6c3eb87f18fe200cc41447f190d200dc48047d79b92116c6e7479b82ee30440bc85b10f362f5422d80111b811e6e0fd811d254224022d8cc3703ee07e46c7428f935e23ac6348169151d036619386c927e61a4433b86cb0d4a16f4381807506ce4fec0bc86b3067a0e44126828f048e4e1c12580f925ee11a438c80d904da19d42dc9383052216c42db816d14fe478c2018a2113b213fc4ea45b790f609e443e45b1940621e44fb89ff09fe0ace0b691e2852305dc2d840d9a7f61c0c2de83270d961a4433b86c927e60a3c234824b25ee01d49c380f906ce171c06c8179048e1a9419e8391049a1acc148827116be19d425e83a90b720acc2fe844f0d42223c2db88792b42270c02c94c085671acc2de83270d9605dc34886770d4a01d41b3833d0722093436493f327f61c0c147824b270e03e40bc82470b8e036497b829104e216e433a8b5f08d2124c2ec82b30bba24bc0f080e90b6e280cad089ff097e42522dcc88902da2a022dbc3a902f2091c9c185b904f2289c43d8a17138a16dc51145b9875221f452389c7147629142dbc059075e398a234c24b153e28b45268a0904f24e0a159c7190c9e209c41687f908d20acc4ff44698aba1fc4234816d0b6e16e444844699502162c40342b3911a2914511816d16a90a463528367067a0e4433b93fb092602b413b84b9096a023c04885f90c360e9c5ad8143280e26743eb80a30e320a447eb89fe852305e40bb8903097e30b463c428f80ea0c9c36486cb0b7a1c0c0a886910d4a0d9c19e839101120144126867727f6124c00095d501ae32ec01880a3016e03a423482af223a09ac03584ab0d420a3c3eb884902da01e439c872b0f360a4438c837113c20acc51648498756221444088e311191f5e1d58a8314ca238c55542918756247c1488903150a238c5344291948a2d544ff428f92ba21bc4c2897d12ca25a44b6896112e225e44c0834902da1c642c48291058a0a3a234c089049a1a4433b93fb0926012c25484b1087e01ac13286a1133a1c64234886f12fa25e44c0816d120511a638c817902ee11a40b98b1f1de6178c2b3875f878e06ac7ef45678ce6358a234c881142e267c51d89f302da5002193c6910d4a) (q (ReplayFast.packedGroup 6 0x16d422184ab00921f0c382880503c2247c4574ae1914201d406c8a190d4a227c2ee8a270d260d7c0648a2127f605e433b86750dd60e4457c8151298e091c1258ae095f303642e38075015a058c94786d92bce1542578ca3319752b8600080c10756171c25e899100d60fe40b1925b146609ac02387c313f336443f88c68914301d406c8a190d4a227c2ee8a270d260d7c0648a2127f600040bc8177095212c438281e115ae19dc33a86eb075203041c88ae104c60a4403589f911421ea44618865115e00744a24ae1800203041d481790bba05dc0f0899d04ee091c0a8943519762c0c58d83b70bc61ea44614ad782f21b4c368810f11de4a3c0358ac3870e0912513cac32aa9227e03a80d9144e227c561d575152b185436986d106b2043cac3489f944e12c4254841500ea036450c8a210d4a4fec44f8431152a011c0f98aa115720abc2fc899100d62aaa55ccb9504d61b4c19d8390955705e474590a52066427422e885724692a860bb837d29992a5625480d90b8e01d40568a33152a01ac0b1835929592a5603a80d9146628842e380ad02f20d8c1228387151f4a3ca56489f944e12c4254807501b228849fd817704322af444f8a8f037617e40168b030d262a0c58d80c900663a944df89b7134e188c6b54a8f80ea4fec06c8a21144e12a4258889f02ee086455e85c7015a01ac5478033163628cc0a0837d02c52a3e4c889bf135e26dc4d3899f1326164c1308edb00b243a244fc17704322a3c0dd89911bde1fc444f4a8f82ee08640bc85f9005a2c0c6d78cd3035636f23f8c1770fe1289e06c8a270d251fc66d98dcf03f237fa3e1c7f10f86268a546c1770b62361a541c0ad14660504375832f0da5289e06c85c700ea02b40bb835f144e2a0caaa821900920ce4519910102c61b642378550950701d406c8a2106be289c15785c702ee01ac0b18a3300922a06aaa82189467042408386d8944f01d41af80d91442171c0568179144e103c519806b02a209141c39101295928ce513840f097a186c025807501b228840bc8177048e264451983f1214a42d47d28dc51bf928ce03a835f0b8e058c06c81791432288412386a5052e09dc1c88b910dd61b4a513c07506be036451093fb0b8e289c12594c702c5289e03a80c901b211bca7d8a23895600ac30d804b02f205dc0f0892f1d4a288c49e49e382f2278a510d3fb02f205dc310863b0c7211d42368363095212ac257824316ba012c30d82650bf200b434980c9125e3a9449e8a211447344c6698dc51ad12886752861b074e05e40bb8a21128a29b2497c4ab095e00b449788ae9443012c0bb85e3110231dc4cf8da9001e2bb250cc0d90d19278e0328246922329dc53686f38c4a27222dec28b2b4111ae0bc8363246d097e0bc81772c7605dc3c48fa4837705e41b18910820b041456e85e314e104162f085e514d903669fd8075015a05e41b387030b7a0364343810508d64e1c064938f04be17dc92d81bb08ae1bcc0358245055e0e1c0a0813f0096028c258843112c6276e4c488af0ea61a7a4b1c17902ee3a9439e893d08b6347c6ac81ad1a1924f60bc81771abe343c690473d82f205dc68b96391a511bce05680830d9b050419a833d0cfd097e0bc81770ffe097c25c827122e9097e0bc817700d612ac2fa8ad6837706ec02893fb092617dc92d873d0d9a01ac12f898910de2614883826123251b360568179048a01941c38891014604fa12fc05127f6124c0bc817700d612a425583a71eca1bcc44e8899110224f412f8b1f0d9a4bb239ec177010602241ba89188d9b0144249817900d612ac7b286f3110221d449e86cd1a491bce168825d00f6464c39e8ac50e9a286407241bb82f205dc46988db11b2232c28184ab095e01942fa802b10ca22dc0f08261115e1bcc75282d32c761b340dd446b80ea0544235492f8952247e88390a8923317dc03884b9096a12bc83d83a70c362a8c4ba89a711cb007c58748d18bc24bb2268c17711a6230c55c88b288d7041403a83cf067a04249f9810701f216f406c86870e060d9c9fd849302f2091c064824b271e0e44268826d05222f8413584bd0bee11ac1fc48919546232c54f897505a61784468446b875617dc0bb86b310da137c9428219006211ac465888911ca25d2235c5f705c605dc1598919113a22144488899112a21e443285110b221784625846a9233239446988db11b222dc1698627154123961688019164e1cf4891874d282a03942828ac48567262443788af12e2260428882b2914305e41238177076e21bc4c2895d114225d2268c10500ea0f3c19e8367271e0e4406c86870ba205dc268808f0096049c21f82a729fd13460828075079e0cf41b3938f072203640648107021203e434385bd0e0602b4359814327e2028c9f993fb049605e412382e311c61aec42985dd24b609dc25c83a70ea61e2461581ad036a14c426888ca91c712c40f1844e90a705e40bb86bb0bba078400980b10a62234c46d88cb11aa214c4634531aa7e2b14551853115151aee1478c930d762a2c34f88c68d771aec46988db11962354429c50323c51aee34f8ac5154614c6568850523c50c9e528869f117d0a3e00086ba820b036434385bd0e064fec03a8179051e0c9c08288ad121a17d41f882d90ffe12ac1f38585081e01ac30d938702462d3430287c30a86) (ReplayFast.packedGroup 6 0x26244be86df003621bc0308975075e164427687ed106e4c8236fc2cd22ed05c603a8b03271e286406c80ad0bae00042468691019213f40bc81770f461e9428d8171141622ec4f982d50d2e03943a788410d3a17742f287051bad1a5e009801f0036258443c8271225105c606c80ad1432175c28d807503d21acc9c78001091a1a44064938709fa05dc9fc82a7162e487445a8315066a0cdc0b8802f0bf61aec17186970dbe29c44c4879d15b91b7e0b5941505aa20e4420884310961d3c07286df260a566400f878d14760d0c8ee46df8dbe29cc56f879d13151a5e46d88b71186229c45788d9117e2a640b484a3068644220b8c17902ee077c89485dd0bea004c015866900c217f44b386970ff620e40b888dc92cf2b145518a71122e259c57247fb8d2e0b54a5047a58a7a27fa3d1cb03271e286406c80ad0bae000424684c70e511236292868701ad0c161e5896c85230ffcaaa4203943e27143148a3683d301d40a88075060a0f3c0f48291298e28cc10180d914321c0c246430583d203640568a190bae4e3c0008177060a1e8c290851b017e4fe434047a381b202b450c85d707761e8c28e82031432036403a81512666123a3d1c30501b202b450c945b0bad0c160f480d9015a28642eb938f02ee0c1407693f8860b03640568a190bae147c00080c3060907a650c807502a2036410181e9091e02b42eb86a3266507a60f480d9015a28642eb938f00020eec9ce85230a4202fc394c6810a7b05dc15386eb0cf9136e45388b3006621921f1c00109b50c1606c80ad143214f42eb41e981b202b450c85d7271e01d442981e90a4a147c74d868083d301d45198367271e214c1c8824d020e042410180f901b202b450c85d709fa05e40bb86b3169e148428d8b5113760eb490b83e318de078438189e3091a10043d18b530ff60c640f483430e520c144a98ad10f4a1624a8f47fb948e29143fd8a488e530c641a1872896a727644ee89d50ff716242ae84ed0a7e1fec3f7472985aa1c5c0b5824d09fa1ca23d1c8db116e22fc45788b90e2e0d0c18c82d319261e8a5a8c15100e9276e0b689da969f01d4083810904060eec0a889ba93b705ac43249bb94320364304848e90a70cf41e7478b84da098c03546618dd60ac2101c07502a2080a298c6ed0da50bde11c926e840703640568a190bae01d410180c90b65080e581948101f203640568a190bae13f49c7800102f205dc35980d70e061a1c12386610a621aec2ee82f7014648741538b1727f219a418a93ff066a17f406f956f09a6200c01888290d2e20e4425878b0dbe26ec4f38a53049e07a4101482995ca4bc448b46bb81b202b450c85d70cd6199490e83eb89ae037a17bc0d914322c0c0bc800101ae1c0c3438247077a02b42eb8c8b10522b141f5852705ee135c771848b1c050fae0008b0301ae05e434386b301b22864a4087030a6220a45518ac5048e322c07c80ad0bae146c06f867d156a4cdc334927b28a61b2c1f5827515a21db444e84bf0d760164622482981b202b450c85d709fa1a5c34f883711a6232c3f6859109d613b41d788c30a3619f44679453097e23523c4c22f045a56e2298c00100ea2c0c06b8179271e1a1c17186610e06091ca4083bd01f203640568a190bae05dc35987890a4e037c33e812328a61b2c19e82a70146468c22882190756214c35d85f707f2004c058853111b622bc2f088d88f1305e434380ad0bae05dc28d867b09a6135c2fa8957243a2c5c9fc870503be0264909844d105119860bc8b03271e01d41b3800101ae1c0c123868729020ef406c80ad1432175c0bb86810166134c26b867f0dd6146c225812324160e44a1385f50e0a07844ed8789169e0a2c3304b4f82f205dc0f0938317923bac4ba478982f205dc0f087892496344a4edc1790bea05dc0f083b713b52cfe2ae93da961f09d4aeb4b0381b202b450c947b0bad1ea650487a9117516ce00085b301ad286603a85a30b5e28643688359066205541854af99d4a21bc87888ae941b05e40bb8ef920ae25b2406ca0b117628344ff880d11e52b862ae84a726c12b5e47392f113152ade35282c3115e25d44ac8989130a1d4c24c825b0a224bac1c5837f02f21884313824512b92a6646c88b30c022372513c84d12e128662d185af0db1242635282c312122adc55a856f241128266c68ec7119d2286091867e8cc305e40bb89fb1386258450486272c75134616c86908437331492a8cc281b3134410d865b096612b420780d90b8e02b433086d30da2227e5c885508cc3134410d865b01b201d4375889e8cb7196c1348660913f0e441af869289a30364352868c88871b4c1ac8ad6843703649fd85c700ea1764000817902ee28643528a21088612e425a84af08d6264444f8677114217e459c827103ba021c0468137146644b433a821b0c361bb4a95421b881e086c58d891f09a21ea47788ee91b8a3642268c4d11195247e0bc81771eba00447c848a1913e036403a8a191442110c23584af132212e435293fb02f205dc3498a270dd60d7c06483910e0a09b40478271100a2c0a44fc0d900ea2864510844308d612bc4c884b509721a940bc81770da61b4430b88ef1532021c0d285f9100b58ec39e8f5d035e3e92221c07501b2286451086a502f205dc44f85dd0d260d7c0648a2711422b8436986d115ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc51f42b38852109c2158075019602b43ec82b302824ab492142b380ea032c2158427085216a405685150bae12dc2218b8d0962051c35980f902a60544429810705664f6417189db081e05e412384fb0f8a4bdc234853f14fe16e48f18511117a22ec2dd88be85670b8c4ed840f0bb205dc359861b293654ac31e824d071609ac3e98be1121a0acc49e8ee523d246bc4c695b88fb302b400092af0182214c0a14429888610ac42a8443028e1a3a213c42b00ea032c0568b8d0b5214542eb84b1081e12dc000804900960ce42138617085228cc578928f01824f0436c442980ea16a405685150bae12c40258427041612dc30b85fd00920ce4018844305c610ac06589db09262e340a386b306ce1b2c364839105d610a40b1805100d606ec31087d9106e156456e88d9153e1fe4544483793b622744328889110a1fe6288858b14811f6644a855915991f4e53f85b9080628a45028a67149110a61b380cb13b6103c0bc80f902a22d7431e84fb25ee11a429f8a7f0b72100c214453f84aa098443a442994fe16e42af858b0a7e10a2213c0750b5202b428a85d70962012c02483390062110c21580cb13b612dc5c6814702ee1acc5508217049a1e2c13181630c7a03e40938109020e29fc2dc84fb29fe4bdc1cc858b0806157c213853f8a7e1fe43e94443815a01d45c685a90a2a175c25884b702ee110c024804b0672555455082170f16058c3428a32888701d405685a90a2a175c25884b72aaa10ac03a80cb015a2e342d485150bae12c420784b7000205e40bb82190fb20e1c3f7863908862a0c33a87c3017a20dc4c8824702a22a3a41cc9a7136e188c4df483782ee08644fc47ef8d0a01d23ecc0750d0a05dc10c80750b5202b428a85d7096212dc5c6863903d2110c03589910d761f0c519833d02811aee0bb821902f235fc6e787f116623702215c07502ee10ac35286770d760a9c19587a98d0a1b4a3d2c5150bae2e641f881de8d7701d42d480ad0a2a175c2588b8d08561a9425b86770c2e1e9402580cb081e1aec3d487d90e1218e23d2c17715420864a1093f90f161e940b1442b80ea16a405685150bae12c425b9555085601d42d480ad0a2a175c2588b8d02ee1fbc0258aa128421e2c0b147ef80ea16a405685150bae10ac5c684b727b21ea23ecc075015a00043ec47a980ea032c0568b8d0b5214542eb84b1081e00043d4806b02ba22d43ecd5670f3a4f0494247a980ea032c0568b8d0b5200040bb8163270e0df41bf844302820a9c232c67b017d10ae03a80cb015a2e342d485150bae12c425b817902ee054c0a8842b01461ea40098b9907d20fc49e582df0f6e077c30d804b04ca18f43ec810708ca1f14a9f88b3118e00dc43247c58c7a1f144f24465834e1fbc45c84652a7e1fc44dc47ef9b8e003c6ba446591720a3ca9f864515b9069e0bc81a71af910ae0a8815301f201d406580ad171a16a428a85d70962103c25b8493028e05e40bb86b3243a555412194210c7a012c41787c30fde19f441482cf05aa144427d869b286e2d3441c83990c0a119421547ef82461a3a3d4c0a302a601d405685a90a2a175c25884b7053a0a8caaa83910f4a1ea23f4c177043222cc45788c707c221923d4c1770432054403a80cb015a2e342d485150bae12c420784b7028e05e463d868f048e09dc0f085dd19161ea408487c50d3e232c45988d5118e219401b84031b551f160bb8219154626e456e8a8b113a00dc31387f08f5303e435987c3024620a434f82ce8f4b049c3a3472993b6012c20782b30f4a1ca41f0889d10ca2254444851123c51ca64dc88b30e5221ca3d2ca8b118e2214394c0192a7d1aee00086790cee0f3c05f458994121ea4479447382f205dc1db8a8d12b10f8601b86bd0bfd0ace1598974859f237497888a683d305e40b8c3630489051e068807481b311cc1dc4075815a036450c85d70d464ccc03a8a1901b202b42eb81e9000205c41dd83bd273a0f842918521026e1a349bd80610aa2276c0a38717059e028c06085890d76234c467886511aa2b8446c42cfa71e286406c80ad0bae05c41dd8521273a1ca20a3d38f1432036405685d702e20eec290868d0a464e7446d85890a7a051c50541719432036405685d7160605c416784d70b111e76000830b065e0cac05e478d814602b419e80bb07220504505824d010200c49cc889c8b13028c50c80d9015a175c000848d09fa19f436480e3099f2b4455a855d158a162425f84ce81c70b540719414859f028c03a8a1901b202b42eb8001091a1a4406484fd11a60b3c28d88cf0cfa1b2446a8589097e1574267c4eb099e1fa43f742cf819202b42eb84d70a4d05c603a8b0303d24e3c50c80d9015a175c000848d0d2203249c384fd02f205dc0b8814711a6236c167878d0a4e230c3ce86df0bf622bc1db85e50f46415c14584d3163d1e8e0bb90891f3d1e76461801300561c1403085dd1196125c3e2478d850615820a3c28300ea07a4359938f1432036405685d70002123434082cd06ce02b42eb8001091a1a44064938709fa146c0a386df002600ac987870503b20394030813d0bba17d41c8874f0cd24ffc42085fd0d3a259a36fc17902ee44a40f082730be9051e0bc8177005e17ec36f896d076e02940a388fc8dbf0a0c0bc81770f1a007c1db86df014a19fc65d89168f1b) (q (ReplayFast.packedGroup 6 0x407281a90cee19ec13d85fb075202fc90e928122661f0c2568a8d1092103c35e87f5120106a603a85a9006607cc0728035014a46fc15981470da61b5c0d486850cfa30e49e0831f895a12cc20741a98d0a09ea052c033000205dc05e80a50b12037c54685b11d7a080474f40a580ea16a405685130bae029400080bd006607cc01a82b3028e039413d86750d0a1b444eb93c0814b000405e82b300ea16a405680a50a26175c2598afe814b000405e803303e601d42d480ad0b12037c3408a8d0a2e58c43e14033806a01d42d4817700660864052838104de058c3c581a9058b144c06f41a9815a175c2549554806700cc01a82b30056051c03a85a9015a00044cc899f10e623ac59e82c90a1e129407281a9032e256412e82c50146559c8ca85130f86175c259867904f50b164ac8283133e0b1405389ab0cf217ec4dc85e50ab50b160bb8cef19ee33c467a947519fd06a6475800102f205dc05e8851132a33cc67b8cf119ea309c19082ad04f22e6c96240e580ea02b437380df2ade18642899630814b00d42ec817704320294a9587570dda1b4c03a8685016500ce01a82b30056276c0a380750b5217640bc81770d6622f44618865114e00cc45982190bfa029445d82c506420394a958757070a1bb445f81dd11ba0d0445787151022097494940e5849a09ac131826f115e4ae4a4388d8814b05dc10c80750b5202b4199928f042a0e04131921d04de058c06f93f12aaa01ac26b95e88067230c43284a5114e00ac4ed8033014a065c4578ea5058e03920cbc0ad000205e40bb82df0dbe077490e86792acd029643288a7006609640f988c3094a00ac4ed8001017a22ec0d48ea5115e0294894837f070a1a940b1928f11b6014445f871700f21cac5aa40a5870e099494788b9117e09e46e14035856600ac0a3800102f205dc07c80350d4a043c05e80a5117a219445388bb058a0c840cb81f304b200cc0d48ea5115e14cc0ee81e104ca23642ee88b70e320d2488f87a70b1219d454c4197814a00d40bb88b30fde086437392fa814b00041598035021e02f403a802b028e02943f792fb0cea16240bc81770dce1a8410c81e117be2562087c0750cee1a1497d40a58b5202b428b85d709261a9401589db014a27cc4f688f310f21a5c164803301cb30941c640a58d4a03e401580e5014a23f40198880814b16a405685170bae07cc3e184a909660c7c1668001017a124c4ed84730a1e029400d8033085210ac4828915055a1a14454891c814b0c7c07c88691132222405287190ad616dc08788950ac6162c890812081cb0c7c1668001017a00ac0bc8177032e11cc0d4801f003621bc43481dd014a093407241a982ee10a4661828b197d065e18f82cd02f2285c47e8881014a0964072cc330ad63614156911e806b03e4159802b028e05e40bb86b301ca065c01a86df03c20b7c2ee81a914e2230c47e85bb13e506a60a382b30d6603e40728197006a00ac36f82df02f205dc0f085dd0bb209cc1c2952b084e110c46d889d122e06a4505825928ed110e0a382b300561acc07c80e5032e00d436f82c305be05e40bb81e10bba176413983852a56109c23989db0e2e1434221879b10ca136c45d825914ce22fc08788d5245e238409182ce8f37006c43488790b77029434f456b82ee362475081f71d6911ce45e887b11ee27b40528c628887143438b89db2946219445384a5071910ae0bc81772b7234140fb8cc4885305dc6848d2d03ee3322213c9b910a21a7c45940358056276c0bb898912ca25b4457886f11ce1c5c16a801b094a0e344ac803504310e360bc832504b200cc03e8cc514aa332201ac5fd07fe184c4c589710ad60ca440880350719065e07282b3005605dc0d28ea50bf6086c0cb81a90bca23f44408035006631dc400899e835305dc44e8917006a00cc54588011371065e159802b034a17ec752821b01ca051c0bb8d371a2607dc0cb887b11ee266401a88011435065e159802b034a17ec7528179032e3492072c2b30056051c0bc81770bea109c13d85fd08523a94082821b1a4a34dc68981a903ee110c21591cd01ca20ac46d912316d110ae0bc8d25028e285c4cf8193152a1c0c21589c8888705e46928147145a26dc0c98a950e062784215c367055d039628791cd10621d3c072442982f200ac0bb85f503c225944b688af10de1d4c4c2913510621d3c6d0427b82f200ac0bb85f503c2086413d896d115e2564437875311ce006c0198cd284f705dc10c85f500563a947cf821b020a34dc6b481fb1332344c0fd827a843705e40bb821a884f05e401581770bea0784a6383a72aaa08643f487c3084e3a942ff8b411986331c0fc899e884f25b481290a88567051c03a85a9015a000428a85d7096e12c42218429056611cc08b84270c2e1b2c347442788e6054421580750566109c22180ad171a16a428a85d7096212dc0bb82190f8616ec31e86bb114226422ddc0750b5202b428a85d708e6054425b8b8d02f2226a239c2b30852109c03a85a9015a14542eb84b7088610ac0658b8d0962103c0a381770d6611cc94786d70db24e1c03593f50f36201a239c001017a16a405685150bae12c425b8b8d02f205dc1be8387070a058c3d2806b2252526c48682190f8611cc42885bb0f8b0cc433f45bb82ee304410c87c3000202f442787d71202) (ReplayFast.packedGroup 6 0x145c28c81a9017e041c04c828fa43a1a020d4c0ad00ea16a4019808900ee12bc04885d700821044085c4f12235041e05680750b5200cc0448077095e024404585d70a322e6428b85130852000408b957b1721029605285d68123175c28c847280ef10a407c8089006601d42d480ad0d6601dc1e792fb0dae0d9c06584430122175c25c84b509761e541dc86170d0a0c4c2fa804f158200e601c8b990e0a0b7c33f409180ee029403a4077882610a401980750b5202b426d812300ee12d402085d71182042c28a83a880ef022426d803306ce01d406584290b5202b404884bb07f609d42eb88c1173201dc28b957a812310a426d812310a602240198367088601d406586cb0826051c2d480ad0c7a1a1427984fb0bae12e41d385f5020e043c0a180a30352024413882cf1122065c082825f241e0a3c69b41a98146022403a80cb085203e401981470d6601dc049829d002611a4274953f0352177c46144e9946229441818a0a820f01d42d484db06ce00cc04484430c7a1a1405684f30bae12e42fa84fb0852048c06586cb028e05e40bb808f011a00fc03b81e1059e246455b8107241e097a26dc413085200cc0a380750b5202b436c84410bae136c04784e889b700cc0448359088612ec4c884b50c8201d40658a33028e043c30d86bb09b613a6a1d8b9089b712ec25a810f0c36264425c83a70c82000404882710d1e17e433b86750182162477887e31b8a3ba2239c097012a09c45cc444382f22702220c4f300e910a604480750b52058c9c383590db1022603a84f301110dbe1c68680864f0a741c842cfa5720b3a052c5130149043e0bb833b124502260198061028e01d42d480ad0bae12d4044840f021e1a3c352832702ba0e42193c0ad0dd619842a886d0821f00cc03080750b5202b42eb84b5081e12e41d3805f146a03640438083011212ec0a3817902ee0d9c34285f503c2032c0a88551021e086c8df86d7066e0e444918ab7020e097c8ff8ee5241e3b0c167c8b92b71086e1d38001017a53fa087c0ad0d9900e625d84b50c3605e40bb84b90bea07841d3810f04360acc473897100722562159c5f5020a0dbc0b9421b82f205dc25c84bb0bea078425a8a99260a1814acc8919003e1cf43138a88821f05e40bb85f503c2043c54c9305003e086a087c17902ee17d40f085ff0ea637ea03bc00107222e444298116806701d40658032806b01dc8bc873b14da2ac454487d5103100ce03a8033006a0b3c159810f0cee46fc3d442cf866a02b405d813f0cf60f3a159c14705660d9c34742b3828e1a3c15983a902f200ac0bb8035071a078457c80750b5202b416785d7064e13ec3818107096612b4220840f12c62972083c0ad0bae041c214444180ea16a405685d7056605e4015817703c22be40a384b3095a103c1dc89450e0634944b18af7259d0c9e1d480750b5202b42eb817902ee07844b6897917fa0c9c25984ad081e25c41dc89750736353c6a6870308b63552214c17902ee07847cf8d4512da1d4c93b9012859f0acc1d48179005605dc01a838d03c22be414180df0cfa1b6c1678d471a7a3e7c6968d0903f225b44bc84278736506a1c6d5a32b690b3e27e85d1006600d419a8283056600ac0bb82cf054e0d041c687030cc90e360828326868305dc69b8d131aa635a4ad9947519a6049c681432782f205dc0f088af13121d4c3fd42cf82f200ac0bb81e109fa17441c582c32266041c45789890ea6528a083c1050acd00d60198075006a28cc08386850d0109ee2fa8ada83530c9c34f88bd060622ea083c075006600d40848c5d0b5206a44608a3306ce041c07c833d056600ac0a380ad02f205dc35986e70cea09ec0a182190146078c4718a9305d612b40a88703048e0d040f085dd19160a3c1938223071a1a7c16788bc871b28c413c8a0a86830ee40bb8219005617ec394819716261c5c53842eb805605e40bb85f5097a07844978105144509ee07c833d0056276c0bc81770d66049c1a0804b096612a445682e3077207841758391049a16e413d870312c50d0601589db02f205dc1ff821704c60b8c2fa824d04d609ec75283b7020a1e8c692934b13d909ee4b2896114ce25a201ac03303520cf403a85a9000232ec01a95d50182230413d83670db24f0421886e71542012a13dc0750b5206a40008033197603041598163006a00ac0a3817902ee1b9c33a868f0e0609ec0f081bb2a3201aa13dc00119760304051802b05d617ec0cb8ea51f3e09ec45e88bf059f09e445d427b9976028ca9f8a710a1e1e320cbc8af032e26220d4c03300ea0f3c33f87a9006b02b41ac879d277500ce03a85a9000200cc0248035017a06a43418075015a144c2eb843f286d06a601a8033008e07cc024841500620acc015814700ea16a40bb83ff067618545508217049a09ac13185f90352144c4608675174e10fc25483b90f1618f40b181231322097c3a98aaa835317e400080bd005605e40bb8589076e22bc4b2898512da21bc5fe82c909464b6a01ac033008e012400080350cee18542748465243900d601880750b5205dc359803501f2043c33e85131766508490e80a3059e20a40cbc51101c500d603a85a9015a46fc36986d7270e00d42eb8c39014b145c33e403582ee1104254878b284100ce01a80a5237e0acc0158197006607cc0a380750b52))) (q (ReplayFast.packedGroup 6 0x89411141478ce63e8201cc039028e0cec1ff81770436085c13586c684371b9c0a34039828e0cec0bb803904d60b3a01cc14706d211cc10d814706760ffc091803300ea000415783d1021600b4014803906d601145cb811325150dae23982af028e0ffc10d83d102460cec019810b005a00a401c8991006201d4056840f06d6175c2c3859d0db2561c07c80cd2562042c00985630ad61ce43b1852f13a224fc02a95e08a5f019c0bc817710d624d42978e8a8ac7019c0bc88750ac622222b5cb270936129c54f436b82460abc0a383ff067600b40148039006600c403a86b306d5158e43d819310d624d2250c87920f616dc9c1436b805a0f7c2498991077e00a40098067019a0dac2b18739164e128443a4563a22a1d8c9818a37155221aca4f403980ea02b42d380390bae12c4024855b81d204fa1e8c03300ce01d40568b8d0b4a00b42eb809109520f442ad87430f1221d400e89c88ab70e9c033817902ee13c408286750a1a253444c8a8914da2b8c558859b128a1c4c28383ad1cf114362f186f314ed13c60bc808f09d3003469243d1815a01d42d285d7092602445c6803300ce1b243428c3f087a092c3c483ad13c221d44e489e5003a0b4c28683d088e7051c1ff8033015a05e423984db16ba549a26dc069090a1bba239c14706d31b9c550421b828e0cec1ff8123006205dc437821b04c60b3e373821684372614253826100662484359895d00aa01e439c91150ec6086c36586c912d226042c781012bc1086e9649303131d06a60bc8e391d1608ac7254147824600c401980ad02f205dc35983cf0bae051c2599427095a12dc02480690672085c2fe86530cba091c10d82cf06fe2b6c0d4939502161e7c4c58971131225b44ba83690e2a1434889410b82f201a412381770122042c3a1808f19ae06b466c4369924221bc4ae898b12e225a41298055063a1b8a167c147024602b41e785d70966012419c821b02ee509c10b8ba30e0e048ca13817700920ce410b8ba30da60d54347421b815a0f3c2eb8177024612cca138217095a103c03a86a50d0a037c44993c10da1051e05683cf0bae048c018803300ea05e4359814715420b3c022821b095201a45ae863d06d21a9434286d315722644ac3802d0bf203e40488ad686d312a431e817902ee22b4214826b15b6077a167c123079e051c550807502ee012419c8217071606a434281eb92ae19fa0d4c6d10b6a1b4a0a3cbb30c2d048e01980ad02f205dc10c81230c2618541e781a903d6051c2eb89cb00d218f44ad8b5c83d7051c1b441a9824605dc10c8615043601d40f581a9170e4bcc1b441a983d6048c0bb82190c2a086c1e7803300ea02b423984a9059e102c36886d706b60abc03381a883d705dc10c81230c2a191c88681eb0dad11ce0bc803300d2091c09181770432185410d861300ea10a406f86850cf207ac368421b80ea145410d4429885202220d4c4a90351110627785d6885300b42fb8067021610f44ae89850c4e25d2167cc75089907ae03a81770432048c30a83cf059e10a41ba868b0d0a00cc19c892304c6019c88e80f904d6093430986b303d615345cb95db011200b42fb8067077216e4234886b0c4e257421ec105011d10a60bb82190246185436881eb0da50f3e03a859d1e810b3e0a382cf024605dc10c861504360da41e7802d0c2617e401980ad000205e435985d7087a272c2178069048e10a43ab83810716561c07b80f90226028c367899101221e42214c03300021b5c088888a879f05dc10c81230c2a184c03a817905ca191c13586d303be1a142fa436982ee08640918615015a09b425a875710e2175a167c177043200cc03a800101660b1634480d2843701d405684b1172e3d042eb414782ee08641628074824705dc10c807502460ffc1378f870eae0dd41be86d70da6086c0a384bb1872037a10dc633055d051e36986d710e200cc03a80ad00ce051c20789cb0c6206a689e85d6828f00cc000811100ea4f0406f412382ee2a0208dc86b127e222402a89d0821f24cc43e8055138d042e435878913a1041e42d8cea812305e40bb8804811f1d0c67340898bf200b40bc817701120414b1d8fa4811317e4033892110de25743a987ea807300cc00086cb0d920462019c075015a05dc2d480330112023cae68091096a00e403bc219021e185a01cc107006602b403a85a90112023c04884b509720ee4ae680770d66186c08580f90212032c0a993d90886046c0918685158217d401c411b8066022403a8077020e023c08580ad0b52024425c83b902a6110cae693d90196042425a840f028e4bec4c8868f0d7619dc33a912d0b12247c7748dc51de1042e05685a9012212d44a0408f820e022403b88ef0066051c03a85a9015a000422085d7096a103c047804f0212058c9c393c101960df4369868f0daa19dc060408f806601d42d480ad0882175c25a84bb0112023c0b195551541023e019803f00ea16a405684410bae023c03b814702a6042c364833b0d1e1a941c8410b80ea11042d48033015a175c25c80cb097612d497d86170d0a1d1c10d4107811201dc477803300ea16a405684af0bae0244083836902c64e1c63f84f106fa1b4c09f896b091e046c0274107815a01d42d48033011212bc2eb80770a9a042a03bc089006601d42d480ad000201dc25785d70a26) (q (ReplayFast.packedGroup 6 0x264c0678033015a175c072811500a612e425a84bb095e27344f089d10772180c229c4530ec2427c230908e8ec3118c22e90a688a705dc3a98e2a80a70454494899302ee014c22984b113a2046c1dc87531c5a389422d8e228ea71d4c72281f91ce51d4e3a981f91c9e116c7234753a64e3a32029c875132605e40bb804b139a014c1d383e907ce0782029c0370d7a014c6be42f9819e00cc056817902ee091c13285e5048a0dfc1ab895b03be04d437385d72c46021ca8c8068819f00cc03a80ad02f205dc38180cf0b4a175c1a384ad0c76099485e81df171a2072067c7030c4200cc03a80ad0d66190431c82650a661d842eb85870b3a04d436b873d2b0a1d4c1ab830b07224dfc02884db01f2076c0678aef00820be23b0c6390c8202b40bc8177068e452c85e81b68eb7059c0b588aa8eb303a40a1475382f21d4a1a3c475068e136a3a9c3571d291cf603a85a50dae25cc366473b8a26555a394c7150e2e2b92379c6cb12d10dc606782f992762a449519302819f033c1b8814d0ed21dac3f088610dfe2aa417c8ad8819f24fc4a4855f05f2100c06787de86e3059c1b8835306962aa45748ad9146e125452082db0a222382377c5a50b4e18e2372c02d068a021c45246e3895a1902366c03300ea00042ce86cc8daf0f3c198813485d712bc25484ad05d51b564fd862913851b3659481348d93166c0a7469f803e1d8234bc17900c6091a323c1790f1235cc1158d748bcb05e40bb826503ba0dfc12245bb9ed608a47ae45b9840207dc81a45b5924a015443944f18b4a175c277848687a312ecb0242af87a239b2111c17902ee088c7164291866a573a0d7c5150972175a09ac0750b3a5692091c78910ae40ca059c5170d1d00e64e189fb00ba24b200bc075015a048c01c8043007e005c28a84b9026902964988a1f00ba271200bc123007209b40bb8017011a02940d782910e0a00bc1c282df0166085a148c123007200fc00b808d035e00cc03a80ad000214642eb859d0b4e0f3c36c81130676440434741af80ea02b428b961e814b048c01c8017011a010c01f8075015a02942fa8517026b175c2ce85a7079e1b643738312814b048c01c8017011a01d405683ff079e0292053d3830436274200bc17902ee005c05381e10b0a15ac1bf83850d4a2bdca928134814f048c01c8017264a06bc0418075015a029c2fc85fb07fe145c1e785d6814f005c05382af154205a6373895a814f048c01c8017264a06bc0418043074e00fc03a80ad00020a44473896d12e205a499585a70bae144c28b8519017e25e408288af014e0e6c76c4169824600e401f80170522239c0b49325035e020c021826d00ea17641ff91330c6617f410986d1187225da148c039264a06bc1208123010609b403a829107fe44cc3198ba30da21a941b5cc390cf90a460918039010600fc0218075015a00040bc81772656169c2eb85130a3202fc1db85892aaa1d1a0d7c17906d6091a00bc1230072010c1d3826d006605e40bb801707f602640d7856b0bf212bc1dc863d044a27244f0895d163e178c0b9875f09e108963c48091024b25d402e8920802f048c01c803f008609b4018803300ea02b4000817902ee1acc08a806f0b4a175c28985170a3202fc00b81250bf608941db85890cfa0a443a34225800202fc1d388e712f222bc4b68971014e0e6c76c8cf90b6a0f2c2418ed2824b000428c8513017e145c27e83a702f205dc0f0858516ae08942b585dd0b120ffc33486e50bfa20342da812514e21d6453945b582f216d475541258dca44c4190812512121d6c1cd9123280a2a2a2dacedd04563ada00bc03f000202fc02183a703e63b044e689c913aa22dc1cd80a7002e33e20d7c043074e00fc136817902ee0fec04c84af1b060ee431e80890ac627244e889350ad625742fc808f035e25122b5c17902ee07842c286a50be9158e1dc81790a160b3c1b783c71c620f461158e4286df05e4719822b1c890b3e536862714b9022671e80111ce900e601980750072174428985170a32145401582cf07a20dbc044450b82f2336c1158cd88113087c033817902ee07841498089020a1e240d443d180660b3c10f806700ea00e428a85190056145c28982250bf62be4285852f07a20412297cd370452339a285c0750072146428a802b044a2be428b85fb02f2349408280750072145c28983d187fe19f2167c0750072145428c802b0a2e144c2e8803302f214bc285822507a217ec57c82cf1a49142e01581790a1617ec57c856b1a49142e015817902ee142a297c0750072145428c802b0ba2145c289803302f205dc2b1852f0a1709ac0f0858516ae17d41bf83ff0cd22bdc4f385fd10ea27244ea88b71386006c285452f8ad614bc15785b186ba4f822b5c5fb06d2098c3358105820a1d4a2b1c0750072145428c802b0a2e00cc11283d10ac60b3e1678369020a18d4034836a8ac701d401c85190a2a00ac1128af90a2e17ec019852f0ac601a424180111ab1158e13180750072145c0bc836b27aa18dc347452f8bf62be4015806708e7003467343d180ea00e428a85170a3200ac11285fb0066115c034836b12ba21ac1b4808e86d705e45ae895b0e120ffc31c4369939227942f2895c859f25d44ae86350ea5089628a851702f205dc0f085852c6a17d41c28134844738741158e1a8437) (ReplayFast.packedGroup 6 0x4940288053006601d40568179096628742eb8c3f0b4e0f3c09a95850eda2f1406c83fb0b6a046a06cd26307de19d42fd408987aa0494028808900a6005c0198075015a05e435980d90bae169c377824712ba24a44e889e1023626444f5932909324c0c42f882d0e3619344e485dd0bc202444f280230d121df206cc3d50b8e4f6406c442181ee3a6c1f0c0b70d010f5609280510112014c00b8075015a05e45c685a50bae039425784ad0952012c01683d5048e25744c989cd13c221d430180370bfd0f5625483a7095a17e4257802d009611c423683d512b2267c43989b7134605cc00e85e3084235a21eac04b06e305dc0078da8824b0224029801700ea02b40bb8371171a16942eb80e5095e12b4254804b005a17e41d383d508e211b423a8125034d0f5625685f9095e00b40bc83d5048e25744f089c90bc6023a1eac4a9074e12b42fc84af005a012c056846f09020f544ac899f162621ca1eac5f9005a012c0bb8da907c20f544c2896d10de25c485483cb006e45e21eac3a70bfe4a841ea43e1874e17e4016804b144e0f541f0860311310f561d38c77162622121b8c089002e00cc03a837108a203642ce85a7026a56141ea806f06ae265a1eac17902ee091c4c989911c5a3a340fc8e4e81b302240298017006601d405681790bae039406c84b1096a00b42fc80690216091c4ae40d987aa01bc034962301b2265c04380830bf20d94229895910720242229c3a7081e114c4ba8a9f14f6180c95085fe88a717e41d3845312e22a2454886230121114e0bb8da90bf2114c42686030d7a29b4211817288a705dc9508b3a87ab103c0568179048e264c4e889cd13c2180c22983d507720f7c0d780a488a30dc40448053002e00cc056817908a2175c07284bb068a12dc2598069074e103c12380a488a30dc40448017006601d405681770b8e161c2ce85a7079e04d436b8c3f2b0a4a9c3348993125201bc4e889eb0702093413a8353061621d407c849b029a1da4395807900621144092c31f02490dc60198075015a05e41b893d90966175c50e85a7026a1cf40678c3f2b0a0d5cb00826909b6090a1b8d3d9006614340378241015a136c17b862100ea1acc25d86330bae161c2ce81350dae0c2c1c880f90d4a0dc2286c05300ea02b40bc850d0bae04d437780cf0b6b0d5c8a3450d802e55bc28693d8863f0c7c464450d881e0d1425b84bb0cae0ee41d3804b024a191c0d3831f8a8e07e46be41a782f205dc4ac899f011e1d0c4a240a5809625744c989cd07c221d2044c21f034e43dc019821f034e01bc0528053002e01d405682230112175c2ce85a7079e04d436b8c3f2b0a0c7c28689911cfa3a3472781f9134e1f744d1450d80ea169c2ce95850dae0f3c00b86690702509c366854322fa2c8218fd5850066087c0378017015a05dc228844b063e0e8c2868991249219941c0838b04ea17b41858a0f0d011436517821a863f0ea433a85fb178a04140d440898066087c0d3806f014a088c02980170b8e039404484b3096212d42fc83b9005a042c4ac8975130a151c3a98627174e35fa044c179081e0c7c025808d097212ec1dc83a70ac6022218fc223043e05e42a1831f024a0e9c1f483e70a1608ac1df81a923ee38ea0d3c0a5043e014c00b803300ea02b45c685a50bae039408a84af095a12a402585f9074e16d410d81a90a8604140d38685145e1434964464782ee38844648e2319ae0f1c4cf412582ee38747238e4d1b8a35d2052c21f006601d405680a5019e175c09285b5895a549a0bfcd311a5d049631e84bb0235033e2d285a70c8102963c4801700ea02b405280cf0b4a16742d38c3f2b0a13d414240cf814a08a42dd8789002e00cc05681790bae03947fb81f9124a16d402e84af134d02962dd878900a2087c0298017006602b405285d701ca033c25784a9009616d42dc86ba819f56e42dd8789043e046c09284b9097606b42fc9032814b56e42dd8789043e005c01980750b4a16742d381352b0a04940c981ab014a34e4067892500ba269a067c11b00a216e435d817d0072022c61a4053802e00cc03a80ad0d6606940678053043e191c2e385870b4a16742d3813500de30fcac282ed2abe26440bf811b04e2026401283b9050a003c80f42858b7605e41148ff71fce3f840fc845d134d05fe10d817904463a347278e3d188e07e4113822103de26fc3c0828502fd191e029821f019e00cc05681790bae045410d8647145e221c11586731c6d191e10d81790f12191c339902e8c8f19ccacd45bb8f1205e40bb85ba8a87087c111831f0c8e151c4d18543083e108c732454783ee0804726431f9d1a39f46e286ba85f30f1c1e29460834f087c08a80ad081e2e3425784ad074e012c4a689b711322a2402a80370c8e1b72029c017006601d405682f900a630fc2a385d701ca069c18f89e0834f02b42eb8115187e264c3b089d12bd212bc4e688750096180c01b81a68ec3190c05685d7125205e40bb8457081e12c425a8875023620740f0801300563e3c0668739138a1d8ca4f405380660be449480171326033c03a86b300a6171c2c385a50b3a169c4e8958513d60d4caaf89e11322096c24c86ff10be1cac416864d0bba1d8498f860313991d860bc817703c2004c36b83cf0b8e1144018807d10ea09c402081df06fe1b32029c01705f2)))) (q (q (ReplayFast.packedGroup 6 0x36fa3f7d0c3083647623f5c0170bb51fa61d884048fc70d5c6cb830a8fbf0cac88047dd8a3228723ecc4b514391f5e4af895d00091f4e01080d2829b16640a640438086499a0a5c59902951ea645780048f4f393417e8e5c8de70b6437947a5a56e1b740a8924c8f471a0c30e84c722d10806211820116fe4f7a3d0cf37033d0e0e023804903e60e0a3cfc1fb29b51e7620f811d292d1e6e17293c68f231e44832853b20a91e4629b853920b91e3e12c802c8f1b19cc80c477da7520e423b6c82322551d860fc88248ebf118441240ff81fe07ba1acc35900cd031606080c5013e4472157c75f055e38c23afd015045208b47ec475b898e037a3a9c5ad026d1cf632c85f68e770c740ea81d107211c8e28d8c3a8e3736643c78dc305fe37421dac5a507691c066bd81f71c4d1bee25b85ed01511bce132819d03b91b86131826728691b7611a82b72c251b2e20583a30d951b5e16080da8d9b0e04b0646cb8b8e4fb21bbc16b06ed13fe27f8b3e8d93577c06f46bd85922c52358c4d72b7d0bae25582ea814f092c05346af895a24ba34fc35311d91a5e2c987008ccb0b9c9c0464d8b8e2e12323c7a113d1180e135914c87b70f6c90f45b5813a2c8a2b2c3530d9114f62598d948a57027cb15443b872e10ea286c83b084d0f062d683c0852b17bc14a44ef89661db224dc0a121a5114e19891fc884f15ccaf4440b8a364ee21eac6a10cfa0cdca8643418d22169c347431d85421bc49e8431981420352127c4470422093c9e142b385f60a020e5c1cb0d5e17da12cc21904d64962012c4b9004a554a127c3ab0cf6187209ac41b03f2431c861852b0f7a1f04860880f0ef207bc0f6860d030206141a18251063a1b84165929281cb19cc7fd40898a2e175a03ac28b1c59014e3398fbe806719cc77b401f86c60d74069401780ea014c28985170d02022400f8017116a14f431b82d70d1d005e00f808900ea014c28b85130cfa1b6c34080170b8a039428a85d118ea146400086b10e7604d499286df15f200ca09ac02b0e0a1a5c31a85f480670a0c1c686df26fa04141a08d44803f022403a80530a2e144c33e86eb0d02005c2e280e50a2a174463a851909fa02b400081770066264c4f288b713920b5409a89cd089611542058031003e0a9c0518c8310ea129412c92da803f272445b80ad02ee0b7cad18b9912ba0da400f82b2826b01d402985150066272428c88b70a26275428b86810b8a174463a80ad02f205dc1cd81350a7a0b7cad18b9911ea257209ac07500a6144c01989d50aca14544e4839b0a3222dc28b89e505aa028c35887230026007c36f895c8067022403a80530a2e144c33e86eb006614643ad8681002e171407285150ba231d427e80ad000205dc359813505be0a9c36f80a30e76004c015870504e217742fa924707221884318833f084e11441ea835508a6268c49d8a8b152228fc12793030e2e0c62229c45314ee2ba424d8aba88a71c4c2298937133e29c451d9303049e0c6616a8319222d114e22989511286126e16a8bbc88a71c4c2cd93031016217455a9123162111463ad88ab1186233c5a588e110ee231a213c04108a90f561b880e70e921d3c88a88410df61a74574437185920b54518413580ea014c277813485672c34689425f820a25b44c4898505aa128c9754135826a01d40298517289d04d603a80530a2e14542fd80330a321d6c289867d002e171407284fd0ba219941718105026a24844ac896d131222bc4c2834f049e0b5434e84a310864bac8ee92c906321bca09ac0530ba2171403a85170a2a17ec00b80e50cca041428c80ad173231d412f8135133e1a7c459413584a201d402985170a2a041428c85c5015a2e642fd801701ca174463a817902ee04d41598173163e04940fc8d30826b01d4029851705c600cc28c875b0a2619f428a84fd126e29b453888c3069e189416a869d14ee210c36591dd063228ea092c17902ee05cc3af8b1e811301d402985170a2619f437586db0d02005c2e280e50a2a174463a8519006602b41dc8089024a014409a83710bf62e641fd83d50c7a08921eac5fb1326279445b89c911ca25721b8c13500ea00cc00b80530b8a039428b85130d0219f436d86eb011214542e8817902ee0b7c13881df072217d4aaf87090c8104d603a80530066005c2e280e50a2e144c340867d0db61bac044812500a205e412390bd0886062438480b2824b01d4019801700a6171407285170a261a0433e86db0dd6022428a85d10a3204942fa85fb2b4609ccaaf83910e12190463280b2824b0a0c63a80ad024a2e6416f8704824b0ee40bc817703c20494037937d020a04d484d80111fe504d60bc817703c20ee409a8959133e26ac0b98427163d04d60bb83b902f204d47c680111eb504d60fc95b90022406a092c17902ee07841fd81a7020a392c74481f91c51022628a83b90b8a174463a85190a2e05e40bb806900560e340f08af90112046c0d38ce919b607e466b408982f205dc28a8517071a078414185c50ba231d4000937d217a04141538d4506821cea029c017006604941ea808900a655bc09a84bb096e012c1dc8371124a269c02b887287df103c0bb8da90d7a36ac1e7c45d14f504d600b80532ade02241ea812500a200cc03a80ad0bae04d406c80cf023609d433440d982f216d2029c08907aa) (q (ReplayFast.packedGroup 6 0x3470842f5802e139c17a8f1c89cf57fc00b87c6898b03fc00b82fb08f319cc660445f802e155c07f831102f23c1cadc8a4905f653da1edc0172846000420980ad0aa6168c06a43b39322046c675412b82f205dc1db8cfd19f658bc67c40ff802e02b409580ff043e0ecc10d87e509ce19021d9c12b015a005c07f821f2c5a154a18dc5f502f205dc01581e1020a2be46a240ff802e04ac3628017025602b4a0e801706220c6c5238a43076603fa0b2c1f903ee377207fc12b07b6059463880fe886708644cd43db802e04ac05684e70d190c6e35f871b0fca1b0c34683db081e13142e285c7077a03fc454826908660c6c1de8017062211e422f44338bda0fd4219866c88f3005c08e88ab0d7211e456348ab95960ebc53b48a9825613142d18639132e0d7434946c38d7e03fc36189ea8fcb04ac3dcc017015a507238dc12b002e1b16056859d0aa51b062fa860f2ac51afe0958513802e02b4273c5a10aa513964e689d507362722265c00101a9131600b812b07b302b42a9417593a227641d789c8825703fc00b8311098a2924272801706221314524812b07b6104420980ff015a05e47878f0302ea26cc6148ad50d722b6462694e107b2277423e82291c19131600b831101fe0f6c20984cb098a53843608a56898b132c1ed84c5082603fc00b831102f2271c27385391f8a08ac114906308fa3962273c4cb002e0c444e383db098a05e47818229045638344038f2a89970f6c2628411082603fc00b80ad02f204ac36286bf06023c0c0ba84cb189a53841ec847d1c1a08a44f38c291325132e00b8aeb185226fa0bac01703ee07e438d81751151131607f8f0f0a7240021ecc3d907b6104c00b86a329610f661ed93f3015a0f6427a84c487b303fc00b831107b2132c52484e5860254ba265c1790a7200447e244c581fe005c1888f21023a412c29c8a488983005c056859f0aa90f6e07f80170622155c26083db07b1130600b855706223c8c26087911491130607f8f2306023ffa240c00b1a3511e600b831114a629cc1d7811c88bf290c55486b9154910662f6868c882f02b41d483ab0a2a47d2095c01702ee04ac7af43db993654ba1eccef51e4908c632080a681ff005c07f8ddf08f241ac22f82312566167c0ba423188be005c796906507b6411c8048ca7062241743c88557149208c41ec8abf0982431c20b8419090241b4a64870b20a62b642729384890305e400b8fcd2012188411589dd048e535445543d9802e41743c8906509c616942d385a9098a2a6c56c89490992132c892849507b21f243dc84970739117e24080171e5a419423c906b07b6411c07f8ddf02f23f346538ca9015a2ecc2a985d702ea124c82e8791150a106427384e3098a13241cd8a69171a06bc25b8a9b112a2b34130800d230a117c2ac44c5802e05e47e684c50fca1ee4008839f20a60efc3f344e7802e05e47e693fb1155120600b906508f241ac1ed904701fe377c79681791f9a02b42e2855302ea41743c88481157e13043518aad218e2b449ce851b0a3e105c20c905314d223541e284e721d5120628985170a322ab456888d5099a0024a9f4137826e035223cc01707b6411c79681791f9a00340048e611a960044829937b090241743c8855708362a121edc01702f23f3423c80091a960f6c4554479802e03fc6ef847920d6111c00b80ff1bbe05e47e680ad001a398499780091a9511e600b8f2d01fe377c80481791f9a05dc7be80ad001200346a58e61265e105421a83d90f921f4486c87272a5103fe00b8479208e03fc00b81791f9a00246a591a5115503fe00b8479208e3cb40bc8fcd082a03fc455c01120a50f6600b905d0f22101a07fc017115640240bc8fcd02ee3df41ec9067001a524c73087770ee64dec39a87cf2182417401e80ff080d11e600b81791f9a11e40048d4b001a00447309053090302b4a5c848109ed11e600b81791f9a00246a5847902f2005c7e681771efa4024056800d002239848299397297241742408755043a1ddca49906688f3005c0bc8fcd083a4174207800d1cc2004423c9052915705dc80481f71ef922a645488ab2a7a3c62455c2fd05f63d32454d00520d60c0479448a5a78215c488280da914305542eb489b84c609141be8216912713ec06d4891896e175a445c35b0e21221e2558b64845f221c117822d1f65221e71a822b1c8d21c6310887090ef019c2d6848690e34d8c117922090d7566c74248699702036a42dc2172682086242bcce31a4208a4699485580be4a923cfc64504561e7a08ec11d1ffa52dc789411d823a210c1809052823b3c8417e8f3c82070474081485389620fd2421c2ff05f6408241dc17702f2078227ac4f5088110de21b842f143a30fa1f4c3e9074d173e3378fcc836b23a42e7883b036a3f52211c4231085213e3388dd8909b42c43389060909707eca344849a02e212418082fd1e3d21268878f1090874b34627483b8356173a2a3cd2d19ba08a468d431f863e35d42a38e1c89ef0ee41de84f723e906fe0de81bf072120e60de81bf178620de1508390905707dc3bc872723a920a603f9118904b5434a3c955a8c1b106c30648238dd619fa408c26521712036135943c8fcf14dc3f384c4900f4e442e9847d0ae6476c037815f0aa5201682c86732141200607480be8ff3195431d47f58012) (ReplayFast.packedGroup 6 0x225400d8d3a828b117c09e8057095612a41d384ad095e130400b8311028a0f644e3822b1191051602b84c101fe005c18882fb149a292420c8a3e827b040402b84ad0b8e00049c381630c760d7c9af824a82770414087cd630cde35b2080c145020203fc00b813b021e104a09dc13d00ae005c0568179048e538409d847b07b7175c28c814b8a4a1a32087c13d0202015c21a810f001a052a087c017062202b40bc89c7021e08a43c484af1e161ee423d8a490bae3c2428c851f07b510d6080805701fe005c18880ad02f2386470482fd138e08ac70b847b08da1ee42eb8a490a32147c70983db948e12fc522413d8202015c00b831109820f6c524813d1c22386429a8e86827b10d409e801706220f6c4e3822908bd10d600b831100ae13041ed82f514910f6e08080ff002e0f6c209c6711e390f6e00b8101029603fc17e86be8283015c2608e0b05ea25244ee8055112904f60808057002e05e4123813d02820474008814b81fe005c0bc94f72b71050623f847107b504f6336810180ae03fc00b8311015a05e408082fb027a052c26083db149212bc25584a914760e9c51f84130b0623e40a0810f24a204fc05b95fb1489050600b8311020203fc17d814b00ae1304524813d07b612bc2568a4d095612a41d38a3f0826106431080011616163c2c188f90abe21f4130871902da124c0568aed13360ce409f8141016e00c452291851df61324743441990fa005c0bc8247138e043c157822f083a106c29d8df51c7d104e02b813d02960f6c2568001270e4a94064863b0196585c125414b827a03fc08082fb00ae005c18880ad0aa603f452485d709fa146428f85230a4a291c52283bb097e123c310814b0b0623e41488680829703fc08082fb002e0c449c380c90d2e295a09ec0ff02020bec02b8017062202b40bc85c50b4a167c2d68a471492160c47c814b08f6104412389c7082612fc52280b709c210d409e441382f221c4435414b802e0c4407f82fb00ae167c524845f0296326c361414b80ae117c00b831101fe0bec2cf8a49001a39fc29b8e86820303fc02b80170622052c26084e714920bfc080903087b702b42eb84890a32148c1dd414b81fe005c0a582ff129d052e02b80fd0f7256e400b8311015a05e4524814b0bae11ec12389c707b614e498d903887b705e4438902e8297005c18885190a3e291c52284bf2a0103f600b80ad0b8e154c9f94057802e03f402b83db0aae052a179c17902ee494485e82a6820319cc07f405780ae005c080811d01fa03fc179841305fa386422e8f448827382c22e8f1485e7005c17d82ff205211747284101a56203f402b810101fe005c05682f307b60bec17f90291ca2117442183b922b6175c1ef80071a750f6e02b83d981fe005c23c42f3815a005c07e855500ae2a6c26282f482972a6c07e805701fe0bec17a40fd8826052c07e841300ae03fc00b85a10b461674554893f0d2622a432089d10d8a1e24179871b1ca103f6209840f00ae040400b80fd0fba052c1de85c50b42047434988a90c821b144c883d908320fd41eb933687b322ac314817481fb104c00b80ad0b8e154a02bc0570826052c00b83111486015c20980fd138e03fc00085a10b4619041468b0b00ba28ba0a5c01707b103f602b8413081e04040bc82470a2618e40a584b30fb9015e00b80ad00ae15543e385a101fa052e454869281fb015c05680170aaa1684000831107b62c2c52180ff138e1904146805d29f9015e000801706220f6c5858a43020202b40bb8a490d6a146402b85a70d16175c07e89c700ba052c388868506fe0e041178403147e22b425984b509621e64214422f82f208bc73e414b815a14642eb817902ee18f475d91a1096612dc4b483450e860e9c1dc8a3b128a339a07ec0011616290c0bc8247217a18cc1b28621149a1a14221898714a22434448887c80af040400b83111492290c00083db161616640bc8a570fca0d4c12386210c7243cc430876b217a05e49288353002e0c4405685650296015c07e887d11f24e341fd8b39245204fa35ac001002e0c441ed8b0b01b61ad445487e48d6b005c1888a43148e000452483bd0b7e0ebc51d810107b6036c16d8b0b02f21a1c52886b5048e49449c693d518ca2c64310887d0e7a2934448c96900ae1d0c2f094608d6b040400b83111486291c52483bd0b7e0ebc51d852305ea117c05689c70456232431e870b11210f6e0808145a70e032c35a4101802e0c44000817907b6040445d88bd0c8205145218b0b138e0a344638a491fd2232481c90270a763c6a464c017062208a470b8e7d19363a42463c017015a168c2aa48bd800205e4123801f1d2d051645d83db028a190436248bb80024e1c06a88b58d16034a0a2c0ff002e22ecadc88bd05fe40a4728931b116904061ed80ff0002051406a80d30f8e1a2c45486410fca1b1445d810105fe22f678a8e0b0f1222d2080d5b9002e3c7498d810113b922ee07f801702f20bec17e8f451e1a386411588b588c22742362c0ff002e1b1417d82fd1e9d22a60bc824724a242f463286388fcb005c1888a43138e1904146805d1c2e39f47488c9b1c9d1a5e34b8a148f8f005c05696108e370bfc70546c581fe005c78d82ff20711b0e29c800d1ced19b600b83110aae292422f866d0d7f003470c466d8cda0034709466d8a6a))) (q (ReplayFast.packedGroup 6 0x3743488001091a175c0fa86371486291c2c88633149a126431080510fc20e3c1bc8ab281fb005c188807b00c618dc52180dd148e164438580d50d222854310805700a202b40008b0b0696053c3b487e106f228ec29096230bad037600b831100c601ec31b870b00ae02b4a71855328462924657845e80c7005c18880d5142a01ec31080570002295c349868f0e2603741a686a5138e08e41208391062a018c02f80cb00ca21f41d28a430c7243d4299896913b60b24431825d23b9018e00b831114ae03744e380d50d1e1a4c28b8a15069a01ec310805700a202b40008b0b09b6166c03190f3148621843b5949e81ab01ec310805700a2005c188800101fa0db40dd8a5101aa1a2c0688a571616166ca8841bb802e0c4434381bb14ad035607e807b002e0c4434a868d01aa538431889c704aa293206ac0170622290c03d86950d1a1c2c523850301fa188402b8051015a000415c8289147608840fa80d52c46148c2eb4221849a05e40bb89c70c7a09444b485f103bd07d603d8057002e0c44319805f149a098443e40fd80f6188400b8311000205dc0fa8a570d161a1c5238a51044203241d282b901fa18dc3198a43149a126497685dd0bc220444b440fd85aa05ac38b850300f61c34385862100ae014400b8311015a271c51a85d701fa290c17b859107220c541448a3b0a36154c4038a451492117c25f82f509d6089c8ee87f6851316441d783790fe613b207ec16b0e2e01ec3108057002e0c4423e863100c21304526887d1492129c07e84ff1476146c5224221802e0c440fa8a570d0e29443458a470a06015c03d870b015a000411080d5051228d4191428980f6188402b8017062218dc3198a4300d2293459c849912d245742f092e88443000400b8311161607d452b868714a21c5c3458a4700f6188402b805101fe0b0c16d82d705b20e944f7896904420d3c4e386370c66290c526849911a108862ca8167029e1d9c3b1874d0f560a2441041f580f6188402b8051002e0c4400086f703761a340688b0b0b3607d20ddc07b00ae005c188862100a200043448a470b2606ec0af8b0b03eb0d4ca8841bb80ae01ec64f80170622291c37b80ad0aa629242e985bf0d46175c23a83471442290c25b83af1475037637b807b0c42015c00b8311015a087c1a88a350c8211f424284c10bae29242c690f310ba448c3518017062201ec02b847d0982292405684850bae120c0008a510d1a2e3428c8c7514760e9477d85bf078a509203dc07b01ba015c0dd81f50d2616bc387899700dd07d602b815f027906ee00b831100f6290c06e805700a200040bc81770376295c349868d027a0d7c06483a503ea21543ff8af710fa25a40148a4d0032188c6948d17035a51820fac0170622015c03d81bb14ae03745238a430b22014405689c700d60a341a890f310be1f841bc8a3b097214842eb41bb802e1c44986872c80f7037402b8017015a01ec34994e10b564d4c1b381150b66175a03dc017062203745238001037603241d2850500ae01944e3835f26a6295c1a8859300c221f412985ad00a202b4a58935b1476129400d807b0e720ddc88a87ed0dfa13ac2968553149106ee00b831101ba291c02b805101fe0004585859503764d4c52b83530aca1dac43086710df906ee00b831101ba291c0008b0b0b2a015c028833f07020d841ae814f138e1dac4308a57148e16548798625149a53ec9f5413d80de0d744cb40dd827a16742e280ad187e117c00b8311027a169c52b805700a200042d48b0b0aca1dac43087690fc21d9c89187650faa169406e89c7132e0e042e38a430376188c52686690bfa19ac2ee835d142a1c4c1a981670b3a29242c380ff05561bf435b8a530a7a28fc34c84950806157c5288467084a4f4c2f683c3147506ee00b8311027a16a42d38a5700022c2c1a9858700ae0144a88413d802e0c4406e89c700ae02b49868a5709e6175c09e8a43037612ec25c8087149a179431189690bf202420ddc017062204f452180dd138e4c3452b805700a202b4000806910fa05740dd80cb15ee2e644b483a5149a006431194610bba024209ec0ad09e6175c00b831101ba271c9868a5700ae014400084af095a12a44f1887d149a2c2c09e915f0e721d8c2b2413d947e05e40bb8031006e526c44d899a81bb037402b821f01a213cc09e40dd843e015c00b831101ba22fc28c80cb027b02b403781150b4a175a06ec017062228541a4821f00ae02b4000817701ba05ac16480d325de0574a918a570e2613cc2eb813d05d615540c98a4912d2163434782f50f2e08ac11090f310c6477418a81f5101a266a175c0170622295c10f8057015a05e409e855514923fa41468625148612b4526413dabce11bc25a806a820319cc07f801719820bec17f903081fb128c2ef92ec80af040402b8001082604f407e80570b4a02b427985d6828b0a9c340413d8202015c000813d028a171c95280d5000205e400f80d316ba1a241754145827a015c00b94e107b216940a243d980ae040400083d90b5a03521ecc01700ae04f4a708144827b040402b80ad000204f41ec84138ea603521ecc5a5088212220a2c0ad091213d4462868c827b040445d813c82832be408284731a4904f602b84ad0c7604f40808057095e12ac01584c101fe005c188814505ea050452488d514d2) (q (ReplayFast.packedGroup 6 0x186c0f981930bfa000402b80cb03ea046429484af0926033465986a508ae05e40bb8031024e082c07b8013005a077c2ee80351102223444c888510f216dc28382e30736095410f8b2d1ff500d600b816d006a538402a82610c9e01f68d6807c80ab2ac45718a6d129a2a24389859b2c8500d601a82e3129a01544f041f5815a0134292808f0b4a175c25680cb00ae005c197810d061a30fc74c835b0c760454968824a811f013429280ad011e175c080c1f502020cbc169408f811e03a40268017015a05e40bb84a9095e00b414782eb0e3a0964025882f02860e1c9e88be885eb26644cd89a304f2369a01bc879132a00dc4fb42eb851e023c257802d09520e9c2e380e9009a14944e5920b0cee54846f142e38a7e193c41887410fb601f4440888d10322212147c08f095e00b425484ad02ee012414789cb0c360cec1b9428f811e03a414784a9095e012401684ad009a005c056817902ee08643e182dd0dea0e1c33a83d517d10b760bb8219002e053c90d8834851f12a42578049095a01343528057000205e40bb8677054e4fe44e5832b0f86053c08881971b7d023e0268525002e02b40bb9317051e023c33b80b505a6175c25684a9095e272c3a382190f86053c98042d380ae0004169428f809a4c5c2928057015a000405b828f0bae0b4e0aa859f02250a3e0268177095a12a42578049032608643e1828f0cea053a147c1790fea33520cbc151001a35f20c9c04d0cea272a047c04d262e149402b8017015a00040bb92dd018604a434186f50202175c25684a9095e023ca4d92188203015c00b800102aa1be40fa408f815a013498b80570002030c09480170d061bd496e80a30d4a05dc24984ad095212bc30d949b0b0a08542fc8381061a023c649895304ba25b44bc898512e2050438c880b02121654490408f877612a425685f902e612bc2e384930752013400b80ad032e08ac114822108da18ec2a786870282064c080808e828305044c0422182f20abc048828f19d60f344b64197877612a425685f902e6065c0314173875200044e487d709ca05ca0cbc4af095a171c249804d002e02b40bc846d0c76153c34381971a3634ac6918d210a6a40da0cbc5f907520eec50690370282001c3a1414192f221bc4c2897d02da0f22031c5f9002e05e49a9806301223fd47f083051a51018e0bc92c90f12263466c406185b21b7a026c04d09e6018c02682ef044201840cb805709360502110c1970442018401681050bea013400b851906362be4a2e4061809a13cc0cb83bb002e088402685d100ae000434894b1057e018488d82ef005e500c18c8095070e09b418682d3225e010408b42d380ae1044084804e80c3171402b8017015a0004030847d0a9e0aae85b8118851f02446b59085137a4272110c1970bea0134000817902ee0784078870505b213cc06b404d832e015c056804d02a205542eb84ad095e41e40a0c5f502f200ac41d8140809b065c02b80ad0002013407e81f5022204642eb938b095a12bc11082d301d60b8457f8680809b065c02b80ad000201340fa81110bae12b425785f5051e00b416980f702520aaa169c02d020a17d418d8af90acd0aae0cb80ad009a07d42eb84af0002015c08884ad0bea0a3c0168420851f065c056817902ee1b7c0ef8705070e378c3ac404d832e005c056800102f205dc14785a50bae12b425484af0bea013406982ab03be0b261c0838706190aae2fa8105005a03dc15582c7816a0f82155c01700920aac19682ad8eae0e0418642ab809205e40bb87c30c36334c6de8daf1bf606ac513404d8bea005c066835500560c3441d832f065a01340828af90f86334a147c0170002036c1aa830d051a1f120cbc0ad171a12ac0cb8b650d19065e02b80ad171a148c24d819709fa146c18c800126260b640128153002e1a346d180e302f205dc15583f3051e077a155c51b051e44a2071c2e313b6015c00080a3017e042415680e311a6236446a88cf05562192156c2e3158a2ad456e8ad1113a0aae25384fe832f015c0568b8d0a460c640a980012626146c27e801702ee158416b868d2962368c31095f307220a9c12680a3017e459408481970e3a17f426782d30d36038c41f88d9105a1784324428d802e09ee195830c84bb05dc26c95b884ab0b741cd83d2844f1ab40ef42218d4a12b4257827a83eb015c000859f0b5a04620ddcaff0d0506e620d8d68829f186c30295c08037272445b801b10e9043e45c88590e5e26e2080ca1712ca178c51640ff95f2043a07ec01706fe0e1418640dd89e61a3206ac985131e188c4ba407b8daa2842031c0170d1a18c4a58405780ae040407f405780ae02b4000807b01aa018c38580dd146a175c279848d0d21037603d80630e1a1c2c00b831101aa2854310805700a203fc05680010c6e18cc11c8a4d0e32037434886a507220c5407e848d03ea017c2eb887d02da053c0dd8969058e1ec415681b90bc628ec258840f08bd06e607f80170622035450a807b00ae08e4031870d0e16037434886a507220c540a78633149a1c6407e81f500be21f40b680510c4206ec4b482c70f620ab4adc80ad000212342eb8177276a51844188833003a1d040dc8a3b22be12c401881f7293610ca0ddc17902ee077c89485dd1471053e00b831100ae03f402f887d015a01ec031870b01aa) (ReplayFast.packedGroup 6 0x38604d80e700c60382057c017015d039e02b80170002044c08c833d0619026e0318057015a000408a809b0bae039c02b80010b420d6c08c40e786820d5408c80e18b3a1a3204dc115015a005c1be86f5006a015c00085c50136039c959854f01c20462073c11500ae026c056837d09ae00040a1811101c30d548f6409b89fa0454070837d07020dfc031803500ae00040bc81770d020a9ca1782210a4e026c04b802b03ba0e3457c80e706ca1a2c08d845903fd039e0bb817906fe0e0401581dd006a1a3c1ae86410cd610a204dc0e100ae00041be837f02ee018c34082a7285e028c08a8381067e00d407c805100d201bc04d835d06ca090400987050bba1b04228837101ce1d243a7876310821a74551814d12a1088628a84ca822b0d9c1af80630d1d0386056805701c20d9c0ad83da81c302b400b837d0dea0e04031803500ae000407081150bae095413b828f02220464590859d0b42036c270835d248245bc037864100464d9c110428f86aa0d0213bc25500ae000405b81110226052e1aa814a84ab0e0402b80010d02315405a8111022630d40a5c59d0d21045628f89b081c3015c056800101c2175c28c851f0d02315405a814b06b60442070c38106fe015c00085c501ee023c34080b70222044c2ce835501b5023e02b8001016a04440898c350b3a036a031c6770cea018c05680170dea023c08a85210bae1bec352803500ae05e495886a1268a0ff45798a130c2a111c07080230326091c13b839102b61c3c110c11b132206ee748866f1d09038601a8057002e0004060802926de03848d98381061a567a08ac0ad0a42175c352803500ae005c000817902ee0a5c2f981df2562009c509838115e60304223830d26de567a047c0ad002e018c37a867502ee19dc352803500ae00040bc83b90752023c29285d701aa1a840549345022a06940f0802103be064c1c0826b04ca029c186861b082a113496e8155023604642d089911c0e38b473694451d09045605685250bae00d49a280d507520ee402b81770376113408a949b0c361e2c491802d02e6055411281f58ac608820ddc6a500ae000496e931702aa13e4016808b01b60afc1c84197a9fa00e601a81790072065c1458ee71d7e08a47594197802e05dc7cc85bb1f223eac7d0877f1ed501d603a8e06822b02b40bb82152691035601a958900ad023e33b80010cea0304031808f16420ea401a83b9015a005c37a86a500ae05e435186a10bae1c1441d80a9268a04040c98247022a30a45d1817302b61c3c112810b01aa08820c9c03500ae04960ac8068822b00d49a2883b0772015c0bc824704ee0e440ad870f0216046c06a822112b90406020803f0c35023e0bb8677000219d406083a9006a0ee43528057015a05e42c486a30d42175c382883b01520edc2c380e1025625d445788e712f225844b6898515f2125c287856906421c6404a80312289018e02b80ad00020cf41988111022e01362d1837a806b02b404782d3006a04942eb40358326018c01a8057011e01340bb81010cee44b43528017015a05e425684a9095e045430d802b0f861bd433a83870b12077457c8cbe8327018c01a8057011e01340808677225a0b4c00b80ad07fe30a41d386750b1204942eb84af005615ac2fc8af925a204aa092c6a30099040604782d300c600d402686a500ae02b4000817902ee040409289cb0bae145c28e83bb09360c6406b83a9017e123c0a9868727f22e8c5ae86a70b124fdc382883b15f204aa092c08f05a6018c01a804d00ae02b4000817902ee086455081150bae145c1dd849b01ae123c5ae86870d4e522c31d4115811e12a46364101822a272c0804115811e0b4c4bf804c8203023c0318035009a015c0008179095a12a4257804b0f86053c6df8197058a0c62047c10100c600d4056808f0b4a013428b85d7095e00ac25484ad0d4a015c0bc8177070e04b419c833d03ba186c0a785f902290406056808f0b4a013428b85d7095212b402b801702ee040409381250176064c38e8219029e4f4408a412580ae04040938063006a02b404785a5009a145c2eb84a9095a000406086771f0e272c0a7881d022b018c01a84af005605e40bb883b15f21abc6938d15035a35a2080c063006a02b404785a5009a145c2eb84af095232cc3528057002e00040bb8143054e012c34480d309c2054c3418ba30de9023e0318035009a015c056831902aa042404793f306f5023e0268063006a015c18c800101ae1a1c0aa849b0776122412584ad1441018e02680ad171a04049ad4035809a149402b8017015a000404785a50196175c25684a9095e00d4024811100c6272c30d83310559018e04780cb00ae000401a8113022202b402685250b4a175c25484af0626114c3e180ad0b4a175c25484af009212b416e4035815a0134292808f0b4a175c2548057006a04a419e8335037500d6056804d0a4a023c2d285d7095e12a4352805702ee00d4031812700961e3c07b4063802e00d438e804d0d4a3a6c0568927028500d602686a51d3602b4292808f0b4a175c25484ad019632cc0bc81770c36064c01a8143293608540748115070209ac2fc868525a218ec0b982af00aa03346988063045208ac11040cd8c760f341e3909d024a4b2202ac63b0bf225b44888090806b02b40268525011e16942eb84ad0952))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7a04ac0e1009a00d402b80ad00021a4434682db092205448ed8cb50b4204440c485d7025a03c404a40e7816200d41ab81e9132d038607080b100c6015c3fe91de81c302c407e8051009a018c01a805701f2005c05685250bae161c07381590a6601bc1ab89970c66204c1868621062a0cb404487150202043403089f3126e29dc4b680e1133d043601a805701f22aa449f89fb12ea03844d3410180ae03e44a38acb140626bc4be80e182ce05241a982cb04ae48c2044c035154a29cc56380618a020a22026c04d016205dc0bc80610d4a2cdc04440b1802e0b22044c061015a0dec0268061006a015c00b80ad013602c40378e9901120c62058c06101360354058802f009a0bb401a8057002e05e40bb80e101b20fec57c811b19c633b466d8cd719b23394350853519ce038c0d68383021a2602070c09b01aa1714058802f009a018c01a8057002e02b42fc934501c20c341468387065e0cb43418099225a011c30c91c115fd0386058802f009a00d41c083550132042c0ff40b180c202c435080e081cf00d402b801702b201a403783571d32265c2d0932a81c302b429085d7006a4ac41fe40b1815a018429085d701aa01343528063006a015c00b800102ee00a405892b10136284c07080e706fa0e041ad835506ae46cc11886410d2619ac2ce8991022656a407f82a7032d039e00b830d051a0e1c197832d0d0646cc1d1804e81c3018435280ad0a42175c058809b01aa01340318035002e05e4037807f010a0d5c4098e990eae091434185a126fe1c8430e40b18d420182026c00100ae013408c80ad0162026c2eb40b18d460182026c061015a01340568061099602262ce8088815f00d40bb8e2d04463894711845b13a1026e0aa805680c3018c33e801701ce043c1af805702aa03443468711057202b42eb84fd006a0ef40a880e100c61ca40008177098e146c080921d186a0bcc4ab93f909a618f408b854f081e1054030801301621c142ee80af0ff6234c46588c311ba026c45340af8e5200d45518917158a29c4572809b8b2215bc3d94061986a0a0c00b817900c20e341fd921315f2038c04d80af06d2151c114842b1e66266a087c063015a19f41a091ed0bad0406031867e81ff05dc19c803f1245039e03180570002039c089811901fa07aa071c01702f205dc66d8cbd19ba335c6768cd919ce07dc0d682fd2589025601a8095253e01ba070c05701c6038408480e780c60dac26540e181ce015c0718063015a00040bb811901c216bc2eb84f322c90386000805701ce0464070868e81cf015c0718129002e444418640e380ae005c056912d07c6175c06e828d0296150206ec0570002567a057c17702fd026e0bb8cd31a2634dc6a981f722ad018e02b80ad0002018c04d80af01ba05342eb80e3022203fc07384652259039e056809b01ba05342eb81010a364e74460801723da19ec0318001015e015c071811101fe045c07383990e2200d40bb938f02a2153c207810f0dea5494959860f0e0a02540308af9063604140958d590b7a344a087c017006a026c06e814d000202bc02b80e3022e02b403185d70e22039c08880ff0202146c0a8854f081e30a420a867b098e0e6427e86db02f205dc1c392510de218f489984550c8617742fd9213034a004c08792bd074245b43de81fd101e181a080c063013602b406e814d0bae13cc9c7868102ee570a07fc51901921a42071c0ad013603740a685d700c60bbc03180ad013603740a685d7002e0cf438e871101c647b4460851b09ae5494905938f07221c1432a80610202041407f40e380c602b404d80dd029a175c00b833d0e3a13f4388868109e6038a08ac97912da0e6c4b840e3806a015c0bb869105ae0a9c1c8849b06321954071863c81cf005c06e809b029a02b42eb84fd0e2202bc031803500ae00040bb80e702de045c19e871d022a19ec1108e9b054e0e4417b86550c7a13cc071c44301c5088600b84fd0e2200d4056817902ee0b0c16f82e105ae2ed434884170a2a2e640da8975131222bc4bc896d1302125c38b869b02d615742c592e2822b02b400b8001013602bc02b816f022e0cf438e806301ba05342eb871101ce00d40bc81770d021ac428d84d32416088408a91ed273a147ca9292f900c206d47b6907512d1088601a84f30d224e3c06483910caa18f4a8d8101163208820b7c09b01ba053400b80ad0a9e018c04d80dd029a02b42eb80170e22039c02b815102de0cdc1c38017006a103c614809b01ba0534388847700ae018c05685d701ce042427e80af02f205dc12184f30c7a1a4430780c9226644b434085dd0e46134c2fd80610026043c75b900b1ff616f47b0410f821e22e442887fb0e5d05be00b809b01ba05343888035081e015c03180ad0bae039c08481790dea05bc307863d049a090c22190bd09e616d490e82650e7a1a4434080c90e4608863828220849b005c04d80dd029a1c4405680630bae039c0a8805684432be40828d5281cf02bc01a8057002e02b400080e702220cf438e854f2566088459082f7064e1ac2110c017067a1c7431084fd006a00040bc8177081e4acc23b83d70c1e2c8431e86b10486110c05a824d04ca1cf401483f9036a097c457414d8b5e168407340dd80c61a3c06e806301c104562d488c081c3034434640dd80c602b407080dd0bad) (q (ReplayFast.packedGroup 6 0x15467580cd1cd9024e026817900c6091c01b80390ba200d402b800102ee103c0448119022603f405880f729a6049c05b809306ea0eac08d861b012b150c05240898072171c00b80ad0a9d018e01b8039006a015c00b80ad000205dc8ed8cb5132e039c25a808306fa4efc088949b0dea018a026c01d006e00e42e3803500ae005c05680010c7a013465a84b5081e153c04a404d806a18e431e836500721a142e88057000205e485e8243011203da00ec0370072171c01a8057002e02b4000817901b60074b1184b1096e103c026863d27aa02c403cc54f0231013601c84b7096212e4b1185c7002e05e40bb804d29a60a5c1c095f8809b00d41de840f02f2091c08d80af009a042c08385f70d0e2642026c035023600e4249805701f200043eb897110de26144ba892112fa094c3138591071e1da4af0401d800200dc06d804d05b600d41de803902f205dc32d84bb0966534c034840f074e4f5408d8079015e026c4ae887502ea272400e8ce0813700d41de8179055e08bc0478f6d020e142c22d83c714b9023e1b78e7480f305e49ea803909660e9c25d803502ee4684329864106c20e449a08219063e069a026c001006e036c16d80390ba221a401a805702f205dc02686390c7a0afc34386f30c8e041403c93d5011302c4163811080f300d431e803900ae00040bc8177144a32d41c884b5010604a4a4d8111022646ac229814f1ad200247f94075820a00d41de843d1eda39c2026c001006e036c16d8039006a171c00b8179027a091c15f8711132206ec01a811b167217e4112809112b900de01c85d100ae054406481530196013403a8387071602c432d80f70072171c01a8057002e02b40bc81770d261c443ca863d043e578c5ae888f00f212c430d86f5029e00dc747831f0f4e266a01bc61b006a103c02b888f077a005c0008037022e1f0c2948df31bda4cd46e6845d21c900de30d8035081e015c44783bd0072124c0bb80b5016e04241d581410bfe00dc17a817d1b524a841e78f9680f3015c44780a3006a0ef401c84930bf2078c03c80b5016e04244ce81410e32023c0b68089136626ac48189ae811f097402b80f9110221f443d88791de60bf4181408984ba00d41de817902ee05b4044801d163e07dc5a040898072124c5328a6909fe298203cc035007212f42fc83bd0b8e015c07c8017015a00040bc8177022e153c21786f516362af453183290e2a20f42b793050242097487785c103f2180458f8a6c80eb013401a80cb077a015c0a980c902a200e42e3849301f2005c000817902ee534c12186930d224e3c388931707221e5431e80a3062a04a425b86530966078c20793410546086455e80c316361f0c05282530cea047c531875d21de1c5441e856f0e5617041f78078809b032c02b8153019205440748693006a00e42e38017015a05e434887110f6a1e5431e925104862d7413286e50962012c30d81430dea037201cc057015a000402680e1011e00e406d80f11141018e05a8926807300d404d80891152190402682db011e018c02b80ad000205dc07480f1019201d41be838106aa0a9c088814300722644335866922de550a01cc001009a032402b807506aa044416d808f01d205dc1be82a7006a022404d88a901c20ef405680f10bae035411886410172046c07f8b39007101d6047804d00ae032407482db00c60004086811100ea1a0c0bb95ec8173022401a80e1077a026c4548641015a023c02680f10bae03541188097802e53f203ac001009a032402b810d0222038404d868d006a022445483bd015a023c07885d701aa08c432080170d4201d48ac8293017101d6056808f009a03a402b80f10bae00d4070809b01921384000810d0222022445483bd01aa08c4320801700ea0e1c0a1808b0096046c1d194ab020101d6070809b02f2013416d868d00ae02b404780f10bae00d406480e90cf21a84000810d0222022445483bd01aa08c4320806302ee0e440ef9395025a264430c80970d76470401c8075006d0436070809b02f2013416d868d006a022445483bd015a023c07885d701aa08c406480e90c82005c0bb80b1186a0c3419686a103be4e544c88039145d03763e182dc8173264408d94fc8137013416d808f00ae02b400080f10192175c2d08119022602c4749408f81c2013403180ad271e02e4047809b0bae03dc08680dc821f0c7c2a18992813702e40268063021d023e05c804d00c602b409580b1017203849c7804d0002171404d80f701b6023c74980c2817303849c78035077a02240268057002e02b400081790a3e02e461785d7016e035404d80dd0226036c05885a106aa4f5404c864104621a34186811b065a02bc0a584df07ed052e0bc804d02ee534c01a80e1077a02240a58ee70d42078c33581f4829700d407083bd011256840a4c6731cdd04ae2eb810f8a4a19f2086c0b50d0504064c894fc81c302b402685192c3d0226026803500ae005c0568001011214642eb85a90b3a01bc04ace9902310226026803500ae02b400083bd0112148c2eb8159032601bc01182670c9a477c9c788690312023cac5812701860cb485d804e811301340318057015a000407080950d4a14942eb858701ba05640c981191672168401a806f01fe0144349813d0312188418a833501121c54080810d00c224dc53b8a3b0d72) (ReplayFast.packedGroup 6 0xd401c80010966103c02b84bb196a007425b802b074e0ee40bc8177048e005c00c8af9003627444ae89630cba198c42d80a480371e242854019802e00d402b8039000212ec65a84b3081e12dc1dc8179048e029c010801d005609cc89482d905be03f4101807b04f24c7452140178072000425d84b7003a00ac00b80ad003214cc139883b22520b7c32e838500c5006601a80570072000425d8cb502f2091c259840f003a12dc01583b915f233ac6ad8d61003211744444001803a00e4249803500ae1764000817902ee008c010801b097212d4207804d00ea476c4c8807301fe00dc04681e10122015404487a911ce25c44c28975131e143c0b5856d0e32165c1a8914280e700d4011802100ea264402b91db0036013401c84b5081e12e41dc801702f205dc1e88073009e023438e81e101224c140448e8d050a40d203ac01b0046007401a800102f2091c235813d01a501ce01c801b07a20074011804d006a12d420784b9074e01cc92d809112e2256451392a10fe101ce01c801b07a2013400b80ad02f205dc13881df070a1a9416f80638dea19fa026c0390972207201bc039096a05dc03b401b8046008400e8039092600d402b801702f2276c65a82471322006c01b85dd009a12c41ee83f1081e029c0318073023600640a9888910de21d4451886511322d1c128859706a20b4441390ed222a0c5437f830d05e221f2039c179048e025c0534019806a00644e8895d23d2356c22e8d60803300d40bc8059119625d400c8d29045234e2031c023006a015c65a8039003a05e412380211322006c01b804d07e216142f982d90d1d0136015856b0bf100de0bc8247006a00040bb8037005607840488af910de25d43eb805919d500de0bc8247006a005c0008177006e0784048886f12ea1f5c02c94fd043500de01a80390962103c1df849302f205dc009925b18fa01343db826b04b2077c2fe838501fa0b6410a8469094200c4130807d0c95006e01a802302f2015c65a82470042264400e8039002e00dc00d8063107600ac258804b0c361aec3e1871d029e3a340068ff680c705e4123801702ee018c01585f519d634a46a48d391ade1a9411482fd03ba02c44e3406380720f741f88d5b001e33aa026c03902f205dc1bf8381225257140ef40218072171c00b871106ce008200dc179004600d402b8cb5048e264400d80971cbd006e01a802302f2015c65a8247132205dc01b801303c2069400e80390036013435088ac809b16ec0bc8247007200d420784bd0096186c1ee83e70d760a1415782012069006e0bc82470072006c43a84b100e6012c30d86ba806f008c0bc803500ae32d4123801d0072171c00b8177006e2be402684b10096186c18f811b02a61c444c887f10b7201cc2dd8874806f007401c925b004605e401a8057196a091c01b815300420eca01bc179048e00e42e38035002e05dc388899119d634a468b8d491a7235bc17e8229138e3b9c14689c28047007401c85c7006a015c00b80ad000205e431c863d06ca4c1c010802302a21e54207925104862d7425e830d04ca012c30d925b006e035c342890d0a9e0fe408b841709be050a026c8b310e600644ac4037807205dc343890d006e038c18f874312b100de0bc8c50804700d401c86390c7a007402b800102f205dc25884b5196a00acaf185f915f2008c06b8687020a13a403a4023807212d400e84b1006a015c65a81770c7a05e401595e315f217e431c80170d0a04ea010c01d00ae000445a8318803b00e401a8037003a03bc01084b1096612d401680230c7218f41b289868047008c01a80370072008425a80690ba202b427b84b30962171c0bc8177048e046c0268ba7085e086418f89a7124a264c4cf89b711f60abc1e2808e809b00e401084b5006e00d40348179048e046c2e880ad09ee12cc00b8079014d008e01c8021003a00dc05680e90b8e015c00b8001085a10fc2a795e48043007401c83e9006e0074077804d006a103c0748039002e05e4010962300460f7c0318247014e046c03cc101006e00e42e38057002e02b4000888b00f1018e01a8057002e00040bc86390c7a49441b2830d16ba0464088804b2779008601a840f007212f4043802100c618e431e83650dc9018e2fc803502f202241578063153e29744ba85e3024606a2031c0890bf200d41dc8063012625b449083c500ba023a049c179048e00d41dc8093126e0b3c02e8e3d035a02ba049c3c50bc6023c02e894c811305e412385f9006a0ee44e889e1139225742f180639686018c852845d2139018e23184612119013601a840f007205e40bb84b7068a12ec1d381b700d2195c32e824704b2046c025810e803b00dc01c85d10b8e00d402b8017015a00040bc8177003a12dc25d84b3074e01a4207804d0a9e046408980fd016203641978e9b01ee534c08d830d25ba0d6c3ab864100c6197404a4063806a01a41d383b902f2042c0b98115055d013601c85c7002e02b42a780390ba2015c0008119022603f43d6401d806e00e402b8001012612c400e83a9085a10fc04482872bc90076026817900c6091c01b80350072024c25a811b0ba202b427b84b1003a171c02b800102ee026c08c8089174e10dc10c831f1326267c43989b70ac6023c17c82ae813705e412380390b8e00d400b81770162222ca6989910bf2))) (q (ReplayFast.packedGroup 6 0x1d404d8deb024e03d403f817f01fa223c5d981f30126425204dc11f032600f40028039006207dc20e809b03ee046c01181950fa20544ade90772c3a1a2c0fe41758ce605d403a810682eb064c08f8175007905fe09394ba82eb004408d802300ea05d46ea812701ea01fc07e8049176606e20bac1f7083a06540da87c109860e8208fc11f02b301d4084411f8ce601d40ba40fd8a960564089403d802200f2072c57909c100f60c980230236039401e81770236048c048828b004600e407e807500fe0544abe8cb500ce087c0a5817f212903f602b8dea812301d4825403d806207a401e906f201e3b5ca7c828b012241fa01ec41d023e07dc07e828b030a006c0ca877705da1f4439a95bd252200f207ec1f7083a3b84a7c875501fa3bb208fc11f203107a681f904b200253e410e845703d103960c9811b01ca19cc0fa417f82fe037ca1f84e083fb14a4ac241f583ea06ec08d81fd0046064426681ff00ea01fc0a88cb500ce115c91384152afa087c8628c8f0092413c0f9820b025e2cb426d8529048a0c2424841ff823e37520fec0751d8907d633980f780ea3ff2072c0e501ee19cc08f903a81ef07dc20e867301ee13340f5c3a1032a1f0207bc41d03ee3b14a7c875501fa3b3a072c0e5083a03dc26683a10f7a1e143398ffd236e08720c9c0390022064c0eec0752115064e03a94c482ef01d480c4023815a0044011409b889e08644d2402380ae008c0bb929c804701d4011817720dd008e0c981dd023e00e401981772032008c84b8703014a026c84a4023a17e1e1c3df80a5212a037c643802283bb01d40ee41e9a0c63764115841d03ee48d20cac7790e4e06520eec1772095064e0ee803902ee064a0eec1770072047c8454193801235720bbc673002202b401c803302ee064c0ee81212505077608d94f9007206a429b903b036a105420d904f0ca255520dad0c7098e037c0dc4193832601d494141938072046c01981930352015c0bb8039006614dc08d903b20a206d46ea807f03721b2406f86e705da0e0c05d93d0837302948274193815a06a40c981212075064e29b81e9218e10740ee85370372064a0f4c4cd00ae3b120eec009038f015c69f41bb80ea40ea0dcc0751d8a13340c4d0c7082a06220c9cd891baa13340c941b583ee56f486690dc835301d482441a78ae6112a0cbc2390721064e1f2918909c61f9a0c4c07f000a4cbc99680490afa2aba0bfc0df0dce194427084490c2d05e6008903a82ef015c0bac0111ff905ce0088ec482df0efc9e4416d853a14aa0b3d56f2aea105432191ce829f194438186e729f6561440e8b970c2d053632194088297438ca6c41438952122208dd4f3023505063398e76827b116c89f40e381c6399a09dc7030dc6549a095c41d2631048e03a8ee082430e543f5411b8022046a08fc4fb2311046e03a800d022b5144737410f8ce637aa086c0111f15042e008906e8213004480c41078022412a082c09f004104061cb80b681ff027c03a40fd8f0e437207ac3f301ea4be207bc6731d69038e3398e5281c319cc7fe40cd801a3952053c00d1cdd02460fb809103090256223886c806701ec019408fa56e0b04a6e9307112616b4955407783ee0612019c08f12aa00cc77a808e806700cc071808f012a01dc06680a70ce63c3c79480e11e4d0336a7980f7019a1c0c36480df2b0a4f0447786d6819b033405586c881ef55949fe80cd8d921b9c06695870616187430c83872671039e099804681c7023c04a8be529d900ce019808e81ab08d40e3408f9e62025477e80d51e8e01dc78b80571e720f140078e132aca038404780dd1e91038620d949923cd037636486e70616561c19586190f4619fc32187bb0d2a179a06cd4b929aa2ecc64740d5811e01dc78b80a51e92033635086c90dce19fc0559288818b58cc873403787e200da04ac0951e0619cc78440b983f21de4393827d0309025e0d691ea812b025c04a40018002436a05bc00122c502c6000919c815f00048cc40ad80024742053c6731e523c3c052c1f90125026e06f9585278253ea04bc0010b9219cc0088f20812b015c48540938836209426387ef22ae1b6c14193d08123437c86e400580020012047cf4b0ce23c92044c0d326e6035a043c15d00cd009e1528c0b03c6009c03c407d80020e4c86d407b8002474a03cc4df018a0eaa03bcf3f0ce63c8a03ac001224d01ce18e80638e760e4432f86c680af00042e4405587aa0a9ca86404d85324da201cc0012b1d00de0cf92a70d8d00d616093ce80470004ac786e70d42207436493d10bf6197c61a832b05be1a3c383839080430004abf401d8002176a00dc1f721c1006628f851b0055005e254961a800300e401a805702f205dc00e8001096e12ec25983b9074e00ac65a80170cae078457c801b00320084011896d10de25d402c8ce1078a337a011c0210072000425d801d096e00ac01a8057196a12cc207817702f2005c32b81e115f2006c00c88570ca60e9c1dc81b5128a29744408a5900b250b2010c01b003200e400084bb003a12dc0bb81790056005c32b81e115f200d402b8cb50a5e349200dc017006a015c01c8001097632d400e86331179006601c80010976007425b817702f200ac00b865703c22be432980350966103c1d383b9116e25744e689c911ea24f44a281b8802f) (q (ReplayFast.packedGroup 6 0x94e0a881dc83cf41fc6a8828520f904a6001862a820753cc094808f04a604a413b95810066040c9fe83110aae09e400281e7051a400481182ff0a76292a146c5570602292c338879083cf426481890b32146419422d82fb0016359cab2807f15ea079c9a08133082a475c0234279852609e480c908b1bd604742df953a84f309e41469500852709e4a808301051a422c6f5906f0b7e07dc607841522f90a36427830123c21e1c3e7867120c62d2482a4279a13240c46fc90b32146419422d82fb0712107403e908084ef2f949fe81cd0cde560409481030066155c13b80050ce641743c8946508b64adc1608a9d00ca047a13bc67320d9097e0a38f8a8253040c0e4810302a24adc9a781dd0dba04a4088832b06624f420e4c1510582047a079c79b278a072401780f30a3656da11ad43f04bd079e79b827683bb4adc984934f046a079a0c4c6732a89040e03a8103050e0734081c1dd2a0256040ee8279006651bc1888293020619c476441038602155c146853b020619c46ec81890016350a149ceef20ca0bec14590e1003607cc6fc800b1ace001403f89f1008e0cd4a1a41ddaaba4ff4ac0827903ba00cc33782930ce641b409e87d10e4e1f2c40f87cf08b65594a3292b726123cdc10f91e703da18b483581f30c861bc430c42938ce641720c4c00500fe292c1c180ab03110a3eaae950084f34ff413c428da14619c482a4279ab0255940a8827105824c2436b8f370fa613e40348487287e12a42a7934104f1040e0fb810285130734143d04b0ce242620e6c673297d00de0e6803727910a161e591f685030f141e38d5e84ff0a84341427d82323a4c089427982a212449f4811284bb188412e427780521e6c1c8425d80ae051c12e427182a20b0436b934f1609097e2cf854e84bb3dc412ac6731f1508be28e868c842b00347ac4147a9e6051a0c4c32f061d051e0c48f7b0312051a0e2c1cd279106260e2825d1eea062401c94711ece08bc7c9845b1dfa0bec7c192b72612087c0e487cd001e105420e8e271b5a20a436e4189838a51c40e280211f260974117845b1eea3e0c95b9309006a07241328f9d078a19c400792391f46389c20e8b91031236b20e2d2a9038a19ccabc41c584be116c200825d256e00d410f81c5006614dc972823721ca3df47bb82ed03d61b247bc41c584aa097412f81c50ce609320e2c1c52612072495b82c108b610041d686dd02a2477c3e984f9196a121c25488290ce63a8410a8da484bf0084a8341c581d20b0495b9309038a0aec08f815104910976a2a8d1084ab08bcae44253a8de077633981dc84a312d42138cb4849b003c70f408580fe20a4042423785f614dc87242318582477a117cb7d0022211a114c4452a15089622b80711969088e2a785770221088604f80ac843b19c404b8fa2843707dca4742198cde419a10ac4cd26e106661528198840719c46fc42018ce6025a0ffc6711fe107f63398fd283eb508434140f7a5a203dc98341a9a9e606a20f5c76d227d07a62b985772975078693f8219089e2f9a0eec66f1ef9071e374939e8377106c9bb41b9a4fa55220dac38b048904c60988116835b107486795bc83570634583818e8333030c0c68c95031d065614c818c83270e4411b87a0831302843d24183870e1b820bcc37f0d9905de1728ca080f301e46054175813e50ba0b0c51b0d9505662b89436804f009cac84123813e562a08fc09d2c39046e16f8602821b12ac1da410b895e0f02000c17b000103de22b83bf24f1025e02b8001021902460b08550810b0eacae98048804719cc713400180220214000802300ae424a042c085002253cc0008176810b0024008810b29e606b404880010046046c01c8191012e00cc05881511dc2355c05690772c3a13cc15c95c703be20440428066812f03e417d92c503f207dc09180751aae42546f580f701d201fc97c83bf012d042e08594f3000200e400881dc82170244a798001023600e4085803302b206b40c187750f261ddc3e7828b023e087c0cc828105da476c8c68490823f1dcc86087710ef6066c13f81f0821706b40c187750f261dcc860828b002205dc17d9533056503de002839320dd0246008809081bb10748734091a9e6000404840d9975221da000d4f30001025e06e86c906ae0d62000c673002202b4011811b00023fec820903b29c641143928097208600240f981f71a7a03646e94001800200e426680f70352042c1ca92d1260e0efc22b839f0f7a1e1489f80b70065042e266810b0046046c01c8dd5001234fc03f811f02a232d40338457267a489c86284152aaa413a08fc4cd014600cc29b8188821710740fb81ea800306ec0858023023606440ba811f0026078403a81ab00263be41fc896f0001047e08f83950001047e08d80f7004600e48268d3f01d205e408f8dd50066000497c8537275e0efc9d390d10aa2413cac286c906b603720bcc1ad083a07dca498b33012e1ddc17690510f9e4a1c30441759d963b1475a930729c6115c767822b012e1c940f981671d99047e69f8dd501d20544093817f25f2126c5cb8112821700e40d44023a9e6008a01ec6732539008e05680230216002400886730079042e0118009013503d620a9226813700440e3403d80ae355a011c0750046042c339802300ea05e2011c01102ea064c01e811b0046) (ReplayFast.packedGroup 6 0x9cc0f241898312082a0c9c0110399052e0a5884c82cb004484c414b8cde19cc835413d82ba047a081c385020503561cc81b88143028406a412b8ba20942094c5cd045101e6152807881eb027440040f3811e3d62071c1d5032902960bd8022811f023c01140938ae602262a9809f0042153a01ac0351c4e511c01ac0350046085201ac023001a1d2a011c093006a09340958035004500de3398202806b04ac01b8e59289204ac01b808902ca024c07194f3006a505c9d481930e06198201ac3ad1cbe008472b9383014a00d472d40a5878a031493c8415083635dc72e8e4103ba55ba01bc12b014a059401a803701122df40b28093075a53cc381813d01e604a407a86d2827b022401b812b0e061984071809316fa19cc74083c51c920eb470294d7051604f4373801d0cfe08cc4fa413d9d0647ec10f814a82531984373812881eb0c24149403782560294071812b02ca024cac186731d0a39dc22d8e49006e03d40f081dd1af50226071812b02ca024c0448e5929e604f4a2480210e0607e41df83c5038a396a0fcce591c1a395c29b90d11cba0b0406f88a52b0904f672c94491cbe383472c94f31c82008472b813d0f921f4486c8727256e530c3f186c91cb9022609580a5047e04ac0b286731c9253cc38182c1291e022434981f30e0207e407884f92c4e3a0a11fc12b014a038c09581650126560c3398e77006e1b243f192b6806f3a14741841b018a00dc74040e382562df4071421b860e1822109c6e7273d02ae0558d4284174d0c82a41cb8ce655020b3c45d078e533a0b2c0930256002cb04414d80163392095c00f0127024c5f2812b18e5022695b82c1011104ae0498be5018f19c40e69098815719bc6a540a58ce6512a04ac09d0041024e04a809300ae3dc2049c23f17ca02545be903b0156560c82480931baa029482795830396031c72a4093ab0641240498279209d024e0fb958301264122055c09517ca2df411f8e550072412c824903b29e6053482780c70eb604ac6ea94eb02ca03cc05581dd01be135c970888f1766022c2a58b9282cb40ec3ad90490156077437380df0c3a55d420a84490caa495c86384e10a52147ca5a8b9281571d6c8248f210d9214dc055830b2b0e0cbc96f40c7a092031c828414da09a17f40fc875f0836414438191fb0576087c0a4c457294a536a04acbe5012a0952094c0f32c16064a063c461045a059c0f9923316121e0c20a881f029a555204acbe5029204a4ac18be5047e086c04a867302ca031c9e7934d20de0d7484580a5212a1b9cad88ba32aea03d432882128397194488181cb174655d204ac21b2b062f9411f8673012a092403d81650416037c373870303ba1b4caba8295052d092610580df0dce4e7c16088a48417507c84a4095854619cc10d958317ca08fc1258095000a424c84b821320de09c411689d301ea05a41058248812b025413b42a38ce6560c5f2908a852b495ca554293860e064a10dcbe50ce637ac10d823e84f3037c263812a80370bec00d4277a12609c684b909504261d8212fd2dd0a3e14aa129c0071ab908fea79823121223ff2118c0570f19084ea688e6e83930a8c9884165800e355a09ac41d0e6104c622d937081ab0544088408f81aa023c27d8230820715145c8813081ab04a49fe81352b06040c12f80d52002418c82590550392116c03d903f03c237640ee80f581be55bc26380f481ab04d412f958301aa425c80c908b015a41bc10981652129084e0fc841b014a02e4849881b26ed079e422937681ab04d4ac180d5204602b48078165205e40b420d800b018a34d401b902a83c320ac20e949c83bb07cc1058213056e47ba095c82b02550356ac1813504be02b40b281e101aa507c85740d58436040c22d823f01aa4adc16081dd043e47bc01981f305f6002c3e694a71ac9035610d845b047e040c0fc82bb04a600cc17d94b321fa1e0420a90d924463b5c06a81e7191e2bd4414821684a70774081423f9bca0aec6fb41e1a83e42820eec15104ee09c406a81dc83934004831904b20aa418422d80ad057640fa09ad583026a072411f91f126ca040c1568294839304d4ac181658206559413c81c904e2035412941478156561a09ad3fd0ce6051cac182b1026a00cc0b28ffd209e02b40f0903a82cb040c0b29007200a116c09e87cb103e4adc160821f225618bca8a900282cb02b40b2904520d2078615990ca82cb116c09e87cb0fa21f3c40f872723ce002c95b8d47043e0a4c0f8862f0dd64ad209ac673028e040cac182b10d6605947fe8c9d1932413c05681352075059633981472b060ac40b29007200a02b47fd841b018a002c80180371a59059608186b3015a05946528ca3208a41a409ac1350836130c96191e682cb040c0f0800b1a8e0b0413b816523dd078622d80ad03f2078415dd33105671f3c8f341e1a8ae00dc57a90410cce191413b81e0828f051c7b842b19ee63ffca0f9058852b1b2437387df2a4e19fc3298294855b08fca3391f126ca5594a93870305590356ab280d5249e1a841c882a3104509e63648279070e0c2a156c6552a5a2e4429841c995ea0a5c0e4815104ee001408883752416103214bc30717220adc9a8429395ea55943be428d8dda0ac213cc6c90dce0c2c13c86c92b0e4cea13cc6ed0d920cac9e8427795ea05449d495652bed)))) (q (q (ReplayFast.packedGroup 6 0x80e1ab8ac3061907fe000828e83f3281c4c1817d136907ae20d8fec83d30b6c16c946c83cb01fc19581e110260d641c841e185c20b7ca3641d3866a51aa0e7c35d06be019a0e3c00f1f9d057e0bb90fd1f5e45540af41779eae45547e84115a2f6023a011c02317ca04520a0d0ff173a05dc0c540238046505c9038171038d045608a80230c5600e45d5917b02823a143398e5e82830e4c1fc824b0282337c73281cf08b6297a0a0c39307f2092c97e8a5f08b605049c141d1934238da0e7c3c7079639a20e5c009000200d20e3c18d031e083c0df41c585f63ef2092c1251f6106ee903941707220ad4a0b81bf034106e6136921883574ff4011419785ae57620cac23d24ea582a0c9d215107207320c8c25d1eb9041e0838fc082ef06fc5ce920c82e707a49084171a78a20da0afc08f1ea105260048200827719cc031412580123d8c0009020819b03347ee412184b2012a084c07f021204940908151196a323cac69623287e112a090c26502410496131812180fe09141be8363042e01a4647943f285504260c1824506fa5102083c00f1c5d03963398fdc81b319cc0ff40cd801e38da042c43f0bad018e02b801100c60004639406380123dc2026c55703d2018c2a7403d8ce642b200ed58506b64fc2004c03900ae0074339804d0012048200ec057001201340b9400980ae00240c9400d8e0e53ea004c01d0012003405386a1037100369368ba1039a063c0e888368013002400e80a70322004404280d90f1a021403d801100120074026803d0ce641bc8499097212a106c1158645001a536c8e78e6f03e6115c03f946b031e323c65a82a12865021603d801d014e01340c880cd0dce037c9e18b590422021430e857905420a6c0e784e101ee17143849585113e1b4a066c07b00220024053801d007a0594339906f212a106c0068e6f019a115c23a848524720efc97c80f10bae07a40e340e3a1aa01fc65a8069030605c206cc6e727862d6410880d90c320a6c0ca40d98dce2d6410896290c32073c33540cda1aa572c11c824110520e42063cba12bde0912042c6e727862d641088619053619540f24009803a0214008807b2076002469f8b45042200348278e5500fe031c82540858022021481d801d014e01340068e55001234fc03f904b018e413c37380df04221874a4180e4818f133486294e708ae32d479040858022413400e80091a7e03340c8804d049e413c1c98ffd015a021403f90510456412c063956b016e07ac0c18457048a057403440c780fe036486a40a78022031c0088c72810b01fc1f6808501370e4c8dd4085810a10fc22285d702be136a031c07f090a049200ec0111b3a029c071809b009a041c0088dd52076412c20e8109209e037c03a8ffd2ade5554107865124da018c82881690456273c00e4109a9e613346ea841d009a47e400694e7218e1ef40048e551e4214a43998d3f02ee05440f992690225038e0088107018e375481d905301c6412a04dc0a70135038e26680e2813700440838dd5209240ec63890530136059409d80df098e2bf4294958527e20d6c5ce94e5021104ee0088ffd209a041c81d90491baa1074227904f02761e7c828413ba09e07ec6389053083a1fac0a4813b1349064e0088d9c82cb074c9354107814e041c1c9866f00220592083c0a7020d059602b87eb20a504860088ee082130e445ce95ee81ef0e445d095ee814f015c05386730211029e053816507261faa053c0390ce6026c0538673009a048407b8011211642546f58ee11e7207ec3ce91f328d103de09080110ce60134143817701ee44ec8e29218824301340088673050e422c8378deb01be1b9c20e84c700ea048430e83a1212e07cc91287bc81ef0c1c07b4177a6d6062c0c781cf17224efc19a80a081ef0ce4050409b8012026c00480f700f632b20b2c6710ce605920acc241032d04869cf87030ae2056411784e081ef00440bb800901ee048469f40f78ce6355c668803901ee35720bbc0090157072c055413d90ce377a03ac80301c901ce22e846120e5013602b8075054a00346058193289a01cc026809d01d202f45f082bf027901ce03a800d032651340c881bb054a4f0cac88c0b02ee06ac03993d12a3a0afc0ae86112c42588c40e419380ea064a0ddc2a52b22302ca828b1d0cca2fb20d4c1272b5a468a0cdc29f041a063a071c53515f9029e00880a680eb01d4048c39726f101d60908075037606a460581f3002201f4828903b1ffa038c0068e55012207148274075802206eca7980752b22069460581f3054a3ff4006822b1caa43743c180090ef634fc0cd80e9009a0aa406980bd02ba2f820ddc1bb0ce607840d48c0b03e600440fc8203238e406484a80e30389080e3398057212d07e60dd86730022471c84b800d012239ba0ddc01118160a940d4867303c208c40f990dd0f02205c0fc821101c6015c84a81bb212507e60f980a3238e53bc09a8dea83c3004403e805720dd06a600881a9002219cc02b908a83bb0e445c881d582ae048a048c7031816564415286e701be561410782090cfe1b4c26e86a5101a2e4404841cd9742062a0bbc09d05ca0ae48a98176838b106c09d8149829248d209dc21f2a4e04eca4540878482021a071d59103a20a9407186a110460e440dcc707057e1a3a0a9c20717422e440a98122832b) (q (ReplayFast.packedGroup 6 0x13bc3684025824e0e541cb80250b3e0134046873e809b0e540248067225d005e22b800d022a000c1c98397043e18d400c8017009a014403f848508ea090402a817f004a02f4225809307d6109a02ac00d0c42029c08a8397006200cc03280b500aa561c073830a816b03cc7a882371ea5019608a8397008101561cb8393022a01540328fb51f8a0bec43f8a4f0f9a106c2ac4065872e0454ace913f0fa21c9c972823729b23f343648fc880ab3f4c7e88faf046e3efa026c1150032005c02a82430116013202ac35d023d01361ca8397223600d408a8019002e003431b80a704862d74132822b111e011c014802d07e2081489b80b50db2011200cc395072e0d8c08580650b5a2d746ed8488802f00341ca8397002e0234045807f0032122200bc00d022a000c1c98397002e01342e185c70b8a12142cf84e1006a494408c8357061a090c5ae838b04ca012c153844b0eb605f2026c11507260e541cb804d22364eac244802d00561734172826509c201540ef404d802e003431b8003072e11d411c8241017a136c060804d01ae0e440f080be81af0a3408140bfa90602fa060d4830006046415581e5172202fe1038680817b172c0b94017822a003431a8395072e060c00c80bd017e005c024804b268232ec30b8216802f172c2c08449002e15fc0fa946a817f00341cb8395022a0e4c0c18019017a090431a84db265e52bca4180bf008e32ec30c40bf8c2a1d145d140bda4a212242e684a9027e012200cc635022a000c24286ef27aa036a006c11500060e541cb800d0032092ca1f807f0176019405e932f030612a41228487039e092205ec395072e0064125800d017601941c98115021206d403f943f014e064400180bd008e50640968487054e17142cf84e10232080c5c8875b04ca05f205ec395072e00641258393022a003405d810900ca06d40018ba306ae04640b4823481770e541cb824b00fe50fc03385ad090e12a490c932e8033029c08a800d072a0e5c039801903a101ce08a80e2801b03a40064041aa263f8a012c0032b4d0066123803f13a6003c2458fe0801b029c08a8395072e004c06b800d011601fc0e88019005e06940ef85dd004a00fe01f8fdb08c23f8201fc46308ba3f9a012c035004a0e541cb824b03a2028c52f88cd007e105424e839b152e01044fe82cd001e1d42020c0a3006202ec02794210cf617f40af403f800629f40208b2b017900961238395072e092c0e883931fa20abc03989d280330e541cb800d00fe092c053811503a200d4045808d0032035c0518003072600c400983bf004a0fd42ee803f0182105402080bd017e0a0c2638579089617f40e486790cf60e442fb833f0c86046c0ad916b04ae057c82d816311be2b9c48d816b05a21c5c19287ae82c7091c62f88f10ce64d8a0afc90718be2a9a0adc22703a1046e1ca83970496074401a8393135205dc8aa8072807f07cc01f80bd017e0a0c26381c681830e4c006808d00320e541fa807f004a0e5c12580a7022a074401a808b25c2013c019811b0182037c2ab83111e0e292c54e81c520b503061c9839501820fd208dc11501760114ab780c18cd21b1a022c39703f1003600c80d7022a0e4c1ca802b005200340ef88532489003606b802b0052504c05180a7022a0e5c01880130be60034024804b0242049c5d186170dce155c060400d805200ac2f981d907e2035c00c9413008a131c0d283bf014e04540018393072a0e5c0188415081615e422581c9072200342958127111e056c1418179274a07cc03382ed02ee057c01a81d122ce01ca006c0a3022a0e5c00980c10aae4f0400640c1872e00747838acf15a6235c44b8261094e0b5459a4045805200ac05180a7022a000c1c98395072e00c40098175017e030408d83f10be619f40b680452746155c7838acf15a6235c55789b5112e096c253816282db0e5c01881212aaa155c7838a87159e2b4c46b8aaf112e127c130816385aa14248ca411b823608a200cc0d7022a000c1ca83970ba217142438163003200ac01481750a2a0fcc0ef93b7026d058e03f816307e600941194163822a01fc053808b01ae058c2e8802f03be558426b816c844f3f441578fd900e6473a0b6c2470b8a172c0018393072e05d405f855100820fac78389df150e2abc535839b055d058e08a8521005e00ac045822681af0a7406b80030d61035e08a81b501ae082c0b140d780060e541cb90d503d24be4a1f8b8d01ad058e0018163005e00ac16f82d9011a02f4060857d0682175a0b1c37f000605b40ed82df05b24e9c295816301a505b60538115006a0e2c0018393072a0e5c01495b7011a17dc334816d053a02f459280412ade07e62ab8f0703f1071e6f881c680a7014c7e942498b4a036a0beca0112f605f44d642018572082c96b40a7814e018a0dac37f0369029e10080a6828b57d40a2423f87260e54a4895b6847b0e4ca9a84e10af215ec02793f90cfd08ce074800307260e54ae3802f0b8a145428d8175026d08c61c9839727a25484acb86f1067a52a2117c22f064e03a400181c8845f03a4001931107220ae41059572814f0e54053422b87260e540458263005a08a6429804a842b0e2c1c982df173e14ac33f857b286d082e1c9839505ce0ba435586a92b6d081e17382e928d9040e0018393072e0e1c41481030895) (ReplayFast.packedGroup 6 0x27c050815101d60cb41868113172203f4016812b0bad010e093809f0086452460580490b46048c2ce854b013e010c093820d061a583c8ef4049809215c4026404980b64b84021804901020154082854f0bae097c14c8b9103aa2e8202dc04300920204082809f000a15cc5c3854f03364db40ee404980aa04140938047009208442b9805b089501560218127010604ac0244043824e027c02e8043008e012410681a900aa15cc2e384310a9d015609380430092027c02e8047041a06a42b9821100aa0084225404380ca010c605406580ba027c970802d041a06a401580990b9a171c044405d805601740a9888f0096554c0c5405d81d60a64295405b824e016c26a85d701da05d202dc43f009212e41d3405589be013615292dc808b01140e8404b911e12d49704045870607bc1fd84af0f0e18fc3e7803f081100be7da8fed1a463f747f782851fd500b6093804904da4b82015c09f000900a6099809d01ea4f5c06140198f9e1cd420f9265044a4642006c00d016d00160068004802707ac7f1400d801a059400940178ce6005a009c01300fe0064043800d174203dc0e9818e8033004c03f800d0056006403380bb02ba00a200cc397072a004c015943f08ae01fc028800d0012045400183930062087c00c802d039e0d941ab80db023e13c45c68493095212b4ac6932f191e075c07c849103e614a4017804500960f147e88b2d1f5d012e7ed8b2d1f6101167f28b2d1f6d00be537888314f228f449c82610b363bfa016c00d022a031a015c07f001a4354034807306c600a60cd80f6804b000c1cb85570a9e04bc0884017872a0e5c7d68fc31f8211747e5822d13a5004e08a800d00120e540668673020d003608a8393072e029c0068013009a014400b86410c7209a412193d506c616c41ab8693016613e401286d912b615d427786fb0bae02343298054804b000c1cb80250446155a012c397000604647838a9d00b6252a00bc00d0e1a00a4045870b002e03bc1c8808d004a1c0c02680510026029c08a8003072e03a407885d7027200ac0168117270e3c1c54e89df00ba252a016c139065a0cac1988439009d00ae2b98c3b0aea012c341401780560ae400687030e1a00ac1c2830d0416005c01780290116004c012863d0e16013402880030d2206bc11f80d30ca24e1c10b812f022e15cc027402b8052022c006870d00060e440e4800d0e1a00a40458391002e00bc046870b07260e54015804b08160f5450995f480570034386802901160e4400b802f011a004c012863d0e161c0c0268051006a029c08a802b005a013c5d1833b27a244ca016c393072e13bc2058682805704b45928044802f00a4045808d001a004c012863d0e061c34026805107260e5c015865103b617bc1c880170b96112c016804b00ca04b4592823080cb540c027404ba7f24d62016c00302664c443db804e802f00343868029011600ac0ed8013004a18f42f7822f002d00ae0068013004a18f4386804d00a2045400181b705b20b9c34880d3042a4e1a014c00d0026009431e811507260e5401684b7009600ac01483f5142606dc28a84d0805b003400980250c7a1c3408a8393072e52ac05e802d0722077c9a086570ca213bc22585792ab5012e0068013004a18f43858393072a12dc29183f5237a194432c925f07260e5c277840b0cf90096006870b0e1a01340288115048609941318025011600b4023804b0a4612c4b0c404d80260034053811503a201fc86a8069196a0134006801321aa08e403f8069022a18e403281e9019251b401581de80cb0034009863900fe01a408a86930d1e032c10391bd036e51b2026c39700661c0c18895fd1e0e292c0e285cf1f8900ae01585f10051009608a83650486022c4954017847a0512009c025002e003405381150062004c028807f090a11d403380650c76013427980cb01a2175ca3692f90d1e17bc9d74065872e00cc3108393072a3104381855706223c1c5258897159e21240e2811d0ab20be48688fc2809b01fc0338393072a18ec349868d019246f450992f88027004c1cb80250066005c00680a7022a000c1c983952236019402685c30b8e4d1c2cf85ab28b2036c83b863b0d1a0afc27080b501160e441ea868d072e02a4368868306223c1c1488a4b129603ec48940b5822a46f49d381b7005901360018395072e122409b85cd095e12a40264065872a0e5c27c810d0912173425784a90056013602493410ab5004e1bf8025070a0c2c00b800d014e04541cb801301de0ae410582010aae3c1c56989df149628ac46b851106861af2012c017001a0e541cb8025011a022c03f810b0912033c2cf85ab009a082c346404d800609f43494025802e486400b800d072a0e5c0268127004a01249a38142809b005c006804d06fe0e043868395072e000c31d84ad09124d1c067859f04fa036a026c395072e446c00b800d072601941c58385009a085c05a8049025e54d405e84ab110e175457940bd805a0b9401540b5895211243098b650c7501361ca83972236000c023804b025e12a48978b65091218ec9a3804d055501961ca83972236005c00680651746012c0238bb3025a16ac3fc839080cb005c006800307260e541cb80650912170c9a3859f0b56112c15581190c76509c5c84065895212ac02ac121005901361c983971882))) (q (q (ReplayFast.packedGroup 6 0x3b1403e903a805700247ee828922f6355c015803f000e39ba01fcf3900123f7401090932096009c6f5806d21160274ab293fd212e00fc84a807b00aa561c021403f83f6107c0f3884a805700247ee8021212645ec6ab8289004e37ac036908b0006425420f80071cde48149fe807b212e199c83783f9089e1914aca8c0c804f009c04f802b005a39ba015c027013e001c8bd8d56804f009c03694c4804f00ac0138673013e413cabb8d3e8057027c3398007005a3952013c02b014200fca78807922fa078c0138523087e0ff201fc0a1013e00ac01f8673207641348288ec50836564460581a5038207cc79785e8807f00fc04f40a1813e00fc03d809f032601b4339903b2aca106c2669383244d027e0048034805700240158bab1fb900ae5d5802a813b038480c40778f0e1ddc9c4807723c22cbc16583170686525204cc6dd039e068a04bc59f090d024e0318fca811b02940e8408b8016001468d4089837e0732043c3c7078a334a042c13f06724d5a040c0631ea501fe61a956880e70014a3e40718836035400b8eb080d353cc0cc4067a9e604d200fd4f3003d0196a79873080c353cc08c405da9e6044202dd4f3022d016620e87bf0f9e1fa49ba4037806e04f202ac0030d9100be1bf802e80a306ec0d5404d80120102002d4f30009012e06c8fcc802b061c0d08015033d012601c8040805719cc015400180020a2201fd417032500f674080071ac500c65f2917b28be41ba00ec2a11045003629b879d083e1cda001c00d0ce6000c0108039007a010406f84c7007a000c018803d007e36dc03d8fbf0262007201fc03d29e6013400e4031829e3f2a00ec03d003a015c01a40219756023a006c031001a00f40108fc4806300340018bab007d00865d58002801b00f4047800d011e00f47e2400380ae0074001803500120004a218030800700f4001801d00f601247df8fc7004201040258db7009b0014240404b878a49e40d6845b0a52084c7e54049803a00fe01e800d8202003201ec14900c500c600480968007000c05b401d807201ec047801d007e010a00ec21116b200f4ab7400d803a00c4339800d28fd0076025807b00921b9c021801d041e2e7414d867f101a0632025c04b008214a43ad8afd00f607f2024c049009719cc6dd40498082011403d81fd01be131c3738031083a0e8457e87bd0a5243043c293f125360bb48f0939f1f75011633980f28063015c072803f007201140478031087653a2018c031007f023c3738209242a2e745c895708063100401f8031008b01ec047804381be55bc6058074807f01ec01f8de12ade023c5ac803da6da551c0de8b91007900feab78415021e037c04784c7032656bc00e403d8dce064caba86d30e124ce201dc457007607b40388059043e01ac0e8403581ca3f02017c37d06be2c02016d565032500ae0318fc0805342b401e8218802f027c0938029111e4b840258017006a00b40158123022614341648099005e0d5c037402f806a4b7401492e10056223c0178127013e00b408987d90096005c09182c90132058402885790bae15242868043011e00c407c80a3061a0cc405680b723b6112c12285fd0c42057c01f8061121e20f4564403f91fe20f453a4035805e005c014804b25c2223c093809f006a15cc28685d70b46048c13d838102f200ac0378098805f097c0178035802e027c8d1832b035100be01485c5002e024c9704017844200a497080170a9a012c2b9854b0bae0fac225401781fe049c04f8113005a02b400b402d8052012c97092dd04be15e44504017805a049c04f81130052012c970888f0086023c0178035007e4794015826704ea037c057810b274618f4aad8016807f468c1848307024e027c089802900964b844478579053a0e4413a84d72aea175c22585ad290100be093809f229100b6093809f022605440e54029813e00a41be802d23460c240d4402d83e60414294802f0b46048c176802d082a152c0c48c0f051d00b6014802f0b46048c1ab859f0b8e027c093806f005900be2948029024e027c01785cd0ae215cc2a292dd02f200fc002812723b6318201fc029005e04140f98457007e055c09182ed031210243e8872703de0a3a01fc5cd00ae1222017c105008600a41be8381042e00bc184812306ce4e4a016c00518c100a60218049011e049c04f800d016201140aa802d065a00a48d194290042153c0e58c5103a100b6026829d0086023c006804d16ae0a0c022815500922d740f9812717460e442da802d04de00fc0948084807f05545d380b1001a010c01a808f013e00fc24485d707ee15cc0d481cb0c7a02bc2fc8016807f10540218035011e1734254802f039618f402081d1007e1dbc202402f813e00ba026c04502aa02c40068043011e01245ae8035024e027c96e852b04be50a407585d717460e440578021005a09ac13784a9096218f42fc8017039600be2a781a8802f074400b802e808b02c40068043011e01245ae81f3024e027c091811305da0cb418685290a9a1b3c2a2854b03960104026825f0bae0114ad5404d853a0124021808f02460cb418681cb03a2049c04f81130a9a01042a585450d6614a417680b1001a2e8c1c885b5005a09b42eb8383087e3ee40928d1902ce3eba024c09f00920ccc0a8819707221c7c0dc4049a5ba137412f852b024e) (ReplayFast.packedGroup 5 0x4a5c04181bf066a013c0d3805a801f469c00a818b001e0cd4023810b00b9003e02b8039037e026401781950106025c0304007800e003c0138022801f55940a04007800e19cc04892b717ca0b0410f8001261635040e18f2f0002006c60582a503e607b43c387810f7e019c007839d0836461c0168ddc800f4adc01281c30056087c04a801721fe066c04486dd003e03a4019803d006235940038e828067094c73b40318036009c6728e1324024b2c98a4027801e009a015c21f004a02540e1906120be415420d90ff0336014436e9063297a3962012d2b717ca0b049858001043e302c03481f3098e560c00d81ed0f0e1efc1d0800b0065004e01a8005006200d40028673005645ec69e400980c2167c0124005800a00d40048052800b00d400280390099001601a803f000a0024025801300061d6c3398f030a6e2bf46db82111161004e01a803f000a00240258013007619cc7548f0328723f2201dc0090ce63aa47e484cd23f2106c86490c50f7a14a422b8785247600045bd929b001607440498d1b23b6086c0b28158802700d401f80050026006c051800900e2005c3398fc91b6e07ec152806900ca131c3c090c326e248f401d4013803600d401f80050012012c60582a503e619cc7818fc92196106c3e487d1102e1c9c306860b03da1b6c321821f27a2549c7e3937701250016004804b007200240208005082a004c20e956f042236ea002d1c70012010402187bd0002002c69180010012010487380051fd636ec0eb816f26e9010e00d800921821e1420384050a52115ca6f800125363fbc38186090c820bb4930403f806a002433786711f8900d60478081008a04ec10e80628067359420d8d5c8037015c000800b00363604019401b80364af4019867322f600247d6403380363d9c0048fb522f634d400d8f6700123ed4015c00b004f2f9400040218016000200dc17b011e07fc0064019801e0002006d5ab00ae01240bd8001080200347e28073001e002c6dd808d03ee0064019801b28d20a2c3c38ead00b201f47e9401981b23224646800300f63fb47e98019017201dc3e080dc801b19cc0068001011636da006c001001a19cc03d8fbe801b07dc20e800f0ce63204642805900161ddc3c38077030206148f08b2f018a06cc0d883170686470a000c021001a000409d8f8a80030004010c00d011e00d2006c00d0136009c01586731baa01b48248289001a000c827841f00123f04010917b1e5e113c1fc8a5b0fd50036004802b0ce63f04144802700da3c84006904f00f601540a38042801b01b40158673209214dc0048fc122f634fc010904d004e375404e800d24e2)) (q (ReplayFast.packedGroup 3 0x400a80868013006c34a839f00121ef400090c1192207c434292ba80130e7c3dd87bd101243042f5800b0011005600a805926e2002c3c38815076217ac004401580360a042118804801f083c378806d04fe01d48f6861f2ab2319a004c01b19a6313c6b44003800655945e1400380ae00e490a8007002a062c0018009001e067415081bf013200bc0ca808300de50fc04293dc801f068c11d8192801300545d5921500124d940d186dd066e0cd430c8b0f008d002615e81928007469c00a9205002e01fc007800302e200bc0049296802f2bec0d186dd066a011c02f805c801f00540c592050072067403f800f00d6) (ReplayFast.packedGroup 2 0x1801100ae0002001c005001a000a002c08f02f6000e03d8003006a00145f2917b000200640a680212c0d000e0098035000a485400182c126ca584c00d81a3043e06840d2838726ba45ec003800f001200a401b80ab079a108c0a54009800e45ec00e86eb00da1a54351827f098e13842b8800917ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44604 : (runProg 6 (evenMask 217) (s44604,get4 s44604 0) p44604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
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
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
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
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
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
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6531 := (m.poolC false [24, 60] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h66 h69 h75 h85 h89 h105 h114 h115 h117 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s44604 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R (R (R Z7636 u85 85) u89 89) u105 105),(R u65 Z31 65)⟩,⟨Z1114,Z4444,Z1114,Z1114⟩,⟨Z1871,Z5680,Z1871,Z1871⟩,⟨Z2749,Z7030,Z2749,Z2749⟩⟩,⟨⟨Z382,Z4010,(R Z7753 u105 105),Z382⟩,⟨(R (R Z1275 u9 9) u17 17),Z4596,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2021,(R Z6405 u89 89),Z2021,Z2021⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7152 u105 105),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z634,Z4154,Z634,Z634⟩,⟨Z1486,Z4775,Z1486,Z1486⟩,⟨(R u48 Z2247 48),Z6784,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3236 u59 59),Z7410,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4294,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5200,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6902,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3517,Z7523,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z184,Z3823,(R Z7659 u85 85),Z184⟩,⟨Z1149,Z4484,Z1149,Z1149⟩,⟨Z1941,Z5871,Z1941,Z1941⟩,⟨Z2787,Z7085,Z2787,Z2787⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4044,(R Z7798 u105 105),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u122 Z1351 122),Z4636,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2045 48),(R Z6509 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z7204 u89 89),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z694,Z4190,Z694,Z694⟩,⟨(R u32 Z1531 32),Z4921,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z6810,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7435 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4332,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5239,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6945,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3589,(R Z7548 u105 105),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z288,Z3863,(R Z7691 u89 89),Z288⟩,⟨Z1194,Z4520,Z1194,Z1194⟩,⟨Z1966,Z6110,Z1966,Z1966⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7107 u85 85) u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R Z509 u66 66),Z4080,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u123 (R u75 Z1406 75) 123),Z4678,(R u123 (R u75 Z1406 75) 123),(R u123 (R u75 Z1406 75) 123)⟩,⟨(R u57 Z2086 57),Z6716,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3117 57),(R Z7237 u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z721,Z4224,Z721,Z721⟩,⟨(R u32 Z1573 32),Z4951,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,(R Z6831 u89 89),Z2329,Z2329⟩,⟨Z3397,Z7463,Z3397,Z3397⟩⟩,⟨⟨Z1018,Z4368,Z1018,Z1018⟩,⟨Z1819,Z5333,Z1819,Z1819⟩,⟨(R u48 Z2471 48),Z6967,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3641,(R Z7579 u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z335,Z3885,(R (R Z7713 u89 89) u105 105),Z335⟩,⟨(R u32 Z1221 32),Z4562,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1993,(R Z6324 u105 105),Z1993,Z1993⟩,⟨Z2882,(R Z7127 u89 89),Z2882,Z2882⟩⟩,⟨⟨(R Z587 u11 11),Z4118,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u96 Z1451 96),Z4716,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2184 u105 105),Z6739,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R Z3181 u58 58),(R Z7258 u105 105),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z770,Z4262,Z770,Z770⟩,⟨(R u96 Z1605 96),Z5136,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z6859,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3458,(R Z7502 u85 85),Z3458,Z3458⟩⟩,⟨⟨Z1038,Z4406,Z1038,Z1038⟩,⟨Z1852,Z5455,Z1852,Z1852⟩,⟨Z2646,Z6992,Z2646,Z2646⟩,⟨Z3684,Z7601,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3761,(R (R Z7642 u85 85) u89 89),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1134,Z4454,Z1134,Z1134⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5704,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7069,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z389,Z4018,Z7762,Z389⟩,⟨Z1313,Z4606,Z1313,Z1313⟩,⟨Z2025,(R Z6421 u105 105),Z2025,Z2025⟩,⟨(R u123 Z3035 123),Z7158,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z648,Z4162,Z648,Z648⟩,⟨Z1508,Z4780,Z1508,Z1508⟩,⟨(R u48 Z2254 48),(R Z6795 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3252,(R Z7416 u105 105),Z3252,Z3252⟩⟩,⟨⟨(R Z931 u114 114),Z4302,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1650 96),Z5206,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),(R Z6906 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3525,Z7530,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3827,(R Z7666 u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨Z1160,Z4494,Z1160,Z1160⟩,⟨Z1948,Z5970,Z1948,Z1948⟩,⟨Z2807,Z7089,Z2807,Z2807⟩⟩,⟨⟨Z475,Z4052,Z7811,Z475⟩,⟨Z1360,Z4646,Z1360,Z1360⟩,⟨(R u112 Z2058 112),(R Z6531 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 Z3087 123),(R Z7216 u89 89),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z703,Z4198,Z703,Z703⟩,⟨(R u32 Z1535 32),Z4926,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,Z6814,Z2295,Z2295⟩,⟨Z3333,(R Z7439 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z991,Z4340,Z991,Z991⟩,⟨(R (R Z1762 u66 66) u114 114),Z5264,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2434 112),Z6950,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3613,Z7560,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3873,(R Z7697 u89 89),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1198 u85 85),Z4534,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1970,Z6155,Z1970,Z1970⟩,⟨Z2862,(R (R Z7111 u85 85) u105 105),Z2862,Z2862⟩⟩,⟨⟨(R u75 Z544 75),Z4088,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1419 32),Z4688,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2138,(R Z6720 u89 89),Z2138,Z2138⟩,⟨Z3134,(R (R Z7241 u89 89) u105 105),Z3134,Z3134⟩⟩,⟨⟨(R Z746 u11 11),Z4234,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1577 32),Z5014,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2336,(R Z6835 u89 89),Z2336,Z2336⟩,⟨Z3432,(R Z7469 u105 105),Z3432,Z3432⟩⟩,⟨⟨Z1023,Z4382,Z1023,Z1023⟩,⟨Z1826,Z5374,Z1826,Z1826⟩,⟨(R u112 Z2476 112),(R Z6974 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3661,(R Z7583 u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3978,(R Z7723 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1236 96),Z4570,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2001,Z6345,Z2001,Z2001⟩,⟨Z2890,Z7131,Z2890,Z2890⟩⟩,⟨⟨(R u75 Z593 75),Z4128,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1458 96),Z4726,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2211 u11 11),Z6743,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R u122 Z3190 122),Z7268,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4270,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1624,Z5152,Z1624,Z1624⟩,⟨(R u48 Z2361 48),Z6869,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3464,(R Z7506 u85 85),Z3464,Z3464⟩⟩,⟨⟨Z1044,Z4416,Z1044,Z1044⟩,⟨Z1857,Z5511,Z1857,Z1857⟩,⟨(R (R Z2651 u50 50) u51 51),Z7000,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3708,Z7611,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3794,(R Z7646 u85 85),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1140,Z4466,Z1140,Z1140⟩,⟨(R (R Z1922 u69 69) u117 117),Z5797,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2775,Z7074,Z2775,Z2775⟩⟩,⟨⟨Z398,Z4026,Z7775,Z398⟩,⟨Z1328,Z4618,Z1328,Z1328⟩,⟨Z2029,Z6425,Z2029,Z2029⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z7169,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z665 u69 69),Z4170,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4802,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R Z6799 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3261,(R Z7424 u85 85),Z3261,Z3261⟩⟩,⟨⟨Z936,Z4312,Z936,Z936⟩,⟨(R u96 Z1658 96),Z5215,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),Z6913,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3540,Z7535,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z247,Z3831,(R (R Z7672 u85 85) u105 105),Z247⟩,⟨Z1172,Z4502,Z1172,Z1172⟩,⟨Z1954,Z6007,Z1954,Z1954⟩,⟨Z2821,Z7097,Z2821,Z2821⟩⟩,⟨⟨Z486,Z4060,(R Z7826 u105 105),Z486⟩,⟨(R Z1382 u59 59),Z4658,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u112 Z2067 112),Z6549,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z3094 122),Z7222,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z707,Z4206,Z707,Z707⟩,⟨(R u96 Z1549 96),Z4933,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2304,(R Z6820 u85 85),Z2304,Z2304⟩,⟨Z3372,(R Z7446 u105 105),Z3372,Z3372⟩⟩,⟨⟨Z1002,Z4348,Z1002,Z1002⟩,⟨(R u3 Z1772 3),Z5302,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2453,Z6954,Z2453,Z2453⟩,⟨Z3617,(R Z7569 u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z300,Z3877,(R Z7701 u89 89),Z300⟩,⟨(R u32 Z1206 32),Z4542,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1974,Z6298,Z1974,Z1974⟩,⟨Z2867,(R Z7117 u85 85),Z2867,Z2867⟩⟩,⟨⟨(R u75 Z557 75),Z4096,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1430 32),Z4698,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2162 u58 58),(R Z6724 u105 105),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7247 u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u75 Z761 75),Z4242,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1581 32),Z5087,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2343 u105 105),(R Z6841 u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3439,(R Z7489 u85 85),Z3439,Z3439⟩⟩,⟨⟨Z1028,Z4390,Z1028,Z1028⟩,⟨Z1843,Z5395,Z1843,Z1843⟩,⟨(R u112 Z2481 112),(R Z6981 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3670,Z7589,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z353,Z3988,Z7736,Z353⟩,⟨(R u96 Z1244 96),Z4578,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2009,(R Z6357 u89 89),Z2009,Z2009⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7139,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R u75 Z600 75),Z4136,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1473,Z4736,Z1473,Z1473⟩,⟨(R u75 Z2224 75),Z6750,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u122 Z3202 122),Z7283,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4278,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1631 32),Z5170,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2375 112),Z6887,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3489,(R Z7513 u89 89),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4428,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1863,Z5565,Z1863,Z1863⟩,⟨Z2673,(R Z7009 u105 105),Z2673,Z2673⟩,⟨Z3719,(R Z7617 u105 105),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3813,(R (R Z7653 u85 85) u105 105),Z158⟩,⟨(R Z1144 u85 85),Z4476,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1929,Z5837,Z1929,Z1929⟩,⟨(R (R Z2782 u114 114) u117 117),Z7081,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z404,Z4034,(R Z7781 u105 105),Z404⟩,⟨Z1347,Z4626,Z1347,Z1347⟩,⟨(R u48 Z2038 48),(R Z6497 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3074 u58 58) u59 59),Z7197,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨(R Z670 u69 69),Z4182,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1521 32),Z4811,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R Z6806 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7429 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u3 Z953 3),Z4322,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1712,Z5222,Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R Z6935 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3566,Z7542,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z267,Z3859,(R Z7684 u85 85),Z267⟩,⟨Z1184,Z4512,Z1184,Z1184⟩,⟨Z1959,Z6045,Z1959,Z1959⟩,⟨(R (R Z2834 u115 115) u117 117),Z7101,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,⟨(R u123 (R u75 Z1396 75) 123),Z4668,(R u123 (R u75 Z1396 75) 123),(R u123 (R u75 Z1396 75) 123)⟩,⟨(R u112 Z2074 112),Z6613,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,(R Z7230 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z717,Z4216,Z717,Z717⟩,⟨(R u96 Z1559 96),Z4943,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,(R Z6825 u85 85),Z2314,Z2314⟩,⟨Z3392,(R Z7454 u105 105),Z3392,Z3392⟩⟩,⟨⟨Z1011,Z4358,Z1011,Z1011⟩,⟨(R (R Z1814 u67 67) u115 115),Z5309,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2464 48),Z6961,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3632,(R Z7573 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z310,Z3881,(R Z7707 u89 89),Z310⟩,⟨(R u32 Z1215 32),Z4554,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1984,Z6314,Z1984,Z1984⟩,⟨Z2873,(R (R Z7121 u89 89) u105 105),Z2873,Z2873⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4106,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1444 96),Z4706,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2179 122),Z6735,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7251,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z765,Z4254,Z765,Z765⟩,⟨(R u96 Z1601 96),Z5104,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2347 u105 105),Z6850,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3452,(R Z7494 u105 105),Z3452,Z3452⟩⟩,⟨⟨Z1034,Z4398,Z1034,Z1034⟩,⟨Z1847,Z5407,Z1847,Z1847⟩,⟨(R u113 Z2520 113),(R (R Z6985 u89 89) u105 105),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3675,Z7593,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z377,Z3998,Z7743,Z377⟩,⟨Z1255,Z4588,Z1255,Z1255⟩,⟨Z2016,(R Z6373 u105 105),Z2016,Z2016⟩,⟨(R u122 Z2988 122),Z7146,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,⟨Z1481,Z4768,Z1481,Z1481⟩,⟨(R u123 (R u75 Z2234 75) 123),Z6754,(R u123 (R u75 Z2234 75) 123),(R u123 (R u75 Z2234 75) 123)⟩,⟨(R Z3232 u59 59),Z7401,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4286,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1639 32),Z5192,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2385 112),Z6892,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3496,(R Z7517 u89 89),Z3496,Z3496⟩⟩,⟨⟨Z1102,Z4436,Z1102,Z1102⟩,⟨Z1867,Z5576,Z1867,Z1867⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7021 u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3733,Z7629,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R (R Z7637 u85 85) u89 89),(R u65 Z32 65)⟩,⟨Z1119,Z4446,Z1119,Z1119⟩,⟨Z1873,Z5685,Z1873,Z1873⟩,⟨Z2750,Z7044,Z2750,Z2750⟩⟩,⟨⟨Z383,Z4012,Z7754,Z383⟩,⟨Z1307,Z4598,Z1307,Z1307⟩,⟨Z2022,(R Z6406 u89 89),Z2022,Z2022⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7153 u105 105),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4156,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1489,Z4777,Z1489,Z1489⟩,⟨(R u48 Z2248 48),Z6787,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u123 Z3248 123),(R Z7412 u89 89),(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4296,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5201,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z6903,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3519,(R Z7524 u105 105),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z185,Z3824,(R (R Z7660 u85 85) u105 105),Z185⟩,⟨Z1151,Z4486,Z1151,Z1151⟩,⟨Z1943,Z5895,Z1943,Z1943⟩,⟨Z2795,Z7086,Z2795,Z2795⟩⟩,⟨⟨Z459,Z4046,(R Z7802 u105 105),Z459⟩,⟨(R u122 Z1352 122),Z4638,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2047 48),(R Z6517 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7205,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z695,Z4192,Z695,Z695⟩,⟨(R u32 Z1532 32),Z4922,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),(R Z6811 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3318,(R Z7436 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4334,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1749,Z5241,Z1749,Z1749⟩,⟨(R u112 Z2431 112),(R Z6947 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3591,(R Z7551 u105 105),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z289,Z3864,(R Z7692 u89 89),Z289⟩,⟨(R Z1195 u85 85),Z4522,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1967,Z6115,Z1967,Z1967⟩,⟨Z2840,(R Z7108 u85 85),Z2840,Z2840⟩⟩,⟨⟨(R Z510 u66 66),Z4082,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1413,Z4680,Z1413,Z1413⟩,⟨(R u57 Z2089 57),Z6717,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3118 57),(R Z7238 u89 89),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z723,Z4226,Z723,Z723⟩,⟨(R u32 Z1574 32),Z4955,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2330,(R (R Z6832 u89 89) u105 105),Z2330,Z2330⟩,⟨Z3399,Z7464,Z3399,Z3399⟩⟩,⟨⟨Z1019,Z4370,Z1019,Z1019⟩,⟨Z1820,Z5338,Z1820,Z1820⟩,⟨(R u112 Z2472 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3654,(R Z7580 u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z336,Z3886,(R (R Z7714 u89 89) u105 105),Z336⟩,⟨(R u96 Z1229 96),Z4564,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1996,Z6326,Z1996,Z1996⟩,⟨Z2885,Z7128,Z2885,Z2885⟩⟩,⟨⟨(R Z588 u11 11),Z4122,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1452 96),Z4718,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6740,Z2189,Z2189⟩,⟨Z3182,Z7261,Z3182,Z3182⟩⟩,⟨⟨Z774,Z4264,Z774,Z774⟩,⟨(R u96 Z1606 96),Z5137,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),(R Z6863 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3460,(R Z7503 u85 85),Z3460,Z3460⟩⟩,⟨⟨Z1039,Z4408,Z1039,Z1039⟩,⟨Z1853,Z5464,Z1853,Z1853⟩,⟨Z2647,Z6993,Z2647,Z2647⟩,⟨Z3688,(R Z7605 u105 105),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3762,(R Z7643 u85 85),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1137,Z4458,Z1137,Z1137⟩,⟨Z1899,Z5712,Z1899,Z1899⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7070 u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z391,Z4020,(R Z7769 u105 105),Z391⟩,⟨Z1315,Z4610,Z1315,Z1315⟩,⟨Z2026,(R Z6422 u105 105),Z2026,Z2026⟩,⟨(R u123 Z3044 123),Z7159,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z651,Z4164,Z651,Z651⟩,⟨(R (R Z1513 u85 85) u89 89),Z4782,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),Z6796,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u123 Z3254 123),Z7419,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4306,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1652 96),Z5211,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z6907,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3528,(R Z7532 u105 105),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3828,(R (R Z7667 u85 85) u105 105),(R (R Z189 u66 66) u67 67)⟩,⟨Z1161,Z4496,Z1161,Z1161⟩,⟨Z1950,Z5973,Z1950,Z1950⟩,⟨(R (R Z2808 u51 51) u53 53),Z7090,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z478,Z4054,(R Z7819 u105 105),Z478⟩,⟨Z1362,Z4650,Z1362,Z1362⟩,⟨(R u112 Z2061 112),Z6533,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u123 Z3088 123),Z7217,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z704,Z4200,Z704,Z704⟩,⟨(R u96 Z1546 96),Z4928,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2300,Z6817,Z2300,Z2300⟩,⟨Z3335,(R Z7440 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z992,Z4342,Z992,Z992⟩,⟨(R (R Z1763 u66 66) u114 114),Z5266,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2435 112),Z6951,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3614,Z7563,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3874,(R (R Z7698 u89 89) u105 105),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1200 u85 85),Z4536,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1971,Z6209,Z1971,Z1971⟩,⟨Z2864,(R Z7112 u85 85),Z2864,Z2864⟩⟩,⟨⟨(R u75 Z545 75),Z4090,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1424 32),Z4690,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,Z6721,Z2141,Z2141⟩,⟨Z3135,(R Z7242 u89 89),Z3135,Z3135⟩⟩,⟨⟨(R Z747 u11 11),Z4236,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1578 32),Z5055,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2337,(R Z6838 u89 89),Z2337,Z2337⟩,⟨Z3433,(R Z7473 u105 105),Z3433,Z3433⟩⟩,⟨⟨Z1024,Z4384,Z1024,Z1024⟩,⟨Z1828,Z5383,Z1828,Z1828⟩,⟨(R u112 Z2477 112),(R (R Z6975 u85 85) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3663,(R Z7584 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3982,(R Z7726 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1238 96),Z4572,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2002,Z6346,Z2002,Z2002⟩,⟨Z2891,Z7132,Z2891,Z2891⟩⟩,⟨⟨(R u75 Z594 75),Z4130,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1463,Z4730,Z1463,Z1463⟩,⟨(R (R Z2212 u11 11) u59 59),Z6744,(R (R Z2212 u11 11) u59 59),(R (R Z2212 u11 11) u59 59)⟩,⟨(R u122 Z3191 122),Z7271,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4272,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1628 32),Z5158,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z6870,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3465,(R Z7508 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4418,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1858,Z5525,Z1858,Z1858⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7002 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3710,(R Z7612 u105 105),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3795,(R Z7647 u85 85),Z141⟩,⟨Z1141,Z4468,Z1141,Z1141⟩,⟨(R (R Z1923 u69 69) u117 117),Z5800,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2776,(R Z7075 u105 105),Z2776,Z2776⟩⟩,⟨⟨Z400,Z4028,(R Z7776 u105 105),Z400⟩,⟨(R Z1329 u58 58),Z4620,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2030,(R (R Z6449 u85 85) u89 89),Z2030,Z2030⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7191 u89 89),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z666 u69 69),Z4172,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4804,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z6800,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7425 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z941,Z4314,Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5216,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),Z6916,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3559,(R Z7539 u105 105),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z261,Z3832,(R Z7674 u85 85),Z261⟩,⟨Z1173,Z4506,Z1173,Z1173⟩,⟨Z1956,Z6035,Z1956,Z1956⟩,⟨Z2822,Z7098,Z2822,Z2822⟩⟩,⟨⟨Z491,Z4062,(R Z7829 u105 105),Z491⟩,⟨(R (R Z1385 u11 11) u59 59),Z4660,(R (R Z1385 u11 11) u59 59),(R (R Z1385 u11 11) u59 59)⟩,⟨(R u112 Z2070 112),(R Z6574 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3105,Z7223,Z3105,Z3105⟩⟩,⟨⟨Z714,Z4210,Z714,Z714⟩,⟨(R u96 Z1556 96),Z4935,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2306,(R Z6821 u85 85),Z2306,Z2306⟩,⟨Z3375,Z7448,Z3375,Z3375⟩⟩,⟨⟨Z1004,Z4350,Z1004,Z1004⟩,⟨(R u3 Z1783 3),Z5303,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2456 48),Z6955,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3618,(R Z7570 u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3878,(R Z7704 u89 89),(R u3 Z305 3)⟩,⟨(R u32 Z1209 32),Z4546,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1975,(R Z6302 u85 85),Z1975,Z1975⟩,⟨Z2869,(R Z7118 u89 89),Z2869,Z2869⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4098,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1431 32),Z4700,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2176 122),Z6725,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7248,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u75 Z762 75),Z4246,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1582 32),Z5091,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2344 u105 105),Z6842,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3447,(R Z7490 u89 89),Z3447,Z3447⟩⟩,⟨⟨Z1029,Z4392,Z1029,Z1029⟩,⟨Z1844,Z5396,Z1844,Z1844⟩,⟨(R u112 Z2483 112),(R Z6982 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3671,(R Z7590 u105 105),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z354,Z3990,Z7737,Z354⟩,⟨(R u96 Z1245 96),Z4582,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2010,(R Z6359 u89 89),Z2010,Z2010⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7140,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z605,Z4138,Z605,Z605⟩,⟨Z1477,Z4737,Z1477,Z1477⟩,⟨(R u123 (R u75 Z2225 75) 123),Z6751,(R u123 (R u75 Z2225 75) 123),(R u123 (R u75 Z2225 75) 123)⟩,⟨(R u122 Z3203 122),Z7286,(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4280,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1634 32),Z5173,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2376 112),Z6888,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3491,(R Z7514 u89 89),Z3491,Z3491⟩⟩,⟨⟨Z1095,Z4430,Z1095,Z1095⟩,⟨Z1864,Z5570,Z1864,Z1864⟩,⟨Z2674,Z7011,Z2674,Z2674⟩,⟨Z3721,Z7618,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3817,(R Z7654 u85 85),Z159⟩,⟨(R Z1145 u85 85),Z4478,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1930,Z5849,Z1930,Z1930⟩,⟨(R (R Z2783 u114 114) u117 117),Z7082,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z405,Z4036,Z7782,Z405⟩,⟨(R u122 Z1348 122),Z4630,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2039 48),(R Z6498 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7201,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z671,Z4184,Z671,Z671⟩,⟨(R u32 Z1522 32),Z4861,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R Z6807 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7430 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4326,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1723,Z5233,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z6938,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3572,Z7545,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3860,(R Z7688 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨Z1191,Z4514,Z1191,Z1191⟩,⟨Z1960,Z6061,Z1960,Z1960⟩,⟨(R (R Z2835 u115 115) u117 117),Z7102,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z504,Z4070,Z504,Z504⟩,⟨(R u75 Z1403 75),Z4670,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2076 112),(R Z6649 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3111 57),(R (R Z7231 u85 85) u105 105),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z718,Z4218,Z718,Z718⟩,⟨(R u96 Z1560 96),Z4944,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,(R Z6828 u85 85),Z2315,Z2315⟩,⟨Z3393,Z7455,Z3393,Z3393⟩⟩,⟨⟨Z1014,Z4362,Z1014,Z1014⟩,⟨(R (R Z1815 u67 67) u115 115),Z5312,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),(R Z6964 u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3633,(R Z7574 u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3882,(R Z7708 u89 89),(R u3 Z318 3)⟩,⟨(R u32 Z1216 32),Z4556,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1989,Z6315,Z1989,Z1989⟩,⟨Z2876,(R Z7122 u89 89),Z2876,Z2876⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4110,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u96 Z1445 96),Z4708,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2180,(R Z6736 u85 85),Z2180,Z2180⟩,⟨Z3158,Z7252,Z3158,Z3158⟩⟩,⟨⟨Z766,Z4256,Z766,Z766⟩,⟨(R u96 Z1602 96),Z5108,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,Z6852,Z2348,Z2348⟩,⟨Z3454,Z7495,Z3454,Z3454⟩⟩,⟨⟨Z1035,Z4400,Z1035,Z1035⟩,⟨Z1848,Z5414,Z1848,Z1848⟩,⟨(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R Z6986 u89 89),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121)⟩,⟨Z3677,Z7597,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z378,Z4002,Z7747,Z378⟩,⟨(R u57 Z1258 57),Z4590,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2017,Z6377,Z2017,Z2017⟩,⟨(R u122 Z2991 122),Z7147,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,⟨Z1483,Z4769,Z1483,Z1483⟩,⟨(R u123 (R u75 Z2235 75) 123),Z6755,(R u123 (R u75 Z2235 75) 123),(R u123 (R u75 Z2235 75) 123)⟩,⟨(R Z3233 u59 59),Z7403,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z883,Z4288,Z883,Z883⟩,⟨(R u32 Z1642 32),Z5194,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),(R Z6894 u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3500,(R Z7518 u89 89),Z3500,Z3500⟩⟩,⟨⟨Z1105,Z4438,Z1105,Z1105⟩,⟨Z1868,Z5586,Z1868,Z1868⟩,⟨(R (R Z2678 u114 114) u115 115),Z7022,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3735,(R (R Z7633 u85 85) u89 89),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3759,(R (R Z7638 u85 85) u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1121,Z4450,Z1121,Z1121⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5686,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2754,(R Z7046 u105 105),Z2754,Z2754⟩⟩,⟨⟨Z385,Z4014,Z7755,Z385⟩,⟨Z1309,Z4602,Z1309,Z1309⟩,⟨Z2023,(R Z6407 u89 89),Z2023,Z2023⟩,⟨(R u123 Z3031 123),(R Z7154 u105 105),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4158,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1490,Z4778,Z1490,Z1490⟩,⟨(R u48 Z2249 48),Z6793,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u123 Z3249 123),Z7413,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4298,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5202,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2399,Z6904,Z2399,Z2399⟩,⟨Z3521,Z7525,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z186,Z3825,(R Z7662 u85 85),Z186⟩,⟨Z1154,Z4488,Z1154,Z1154⟩,⟨Z1945,Z5955,Z1945,Z1945⟩,⟨Z2796,Z7087,Z2796,Z2796⟩⟩,⟨⟨Z471,Z4048,Z7804,Z471⟩,⟨(R u122 Z1353 122),Z4642,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2048 48),(R Z6519 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7209,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z697,Z4194,Z697,Z697⟩,⟨(R u32 Z1533 32),Z4923,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),Z6812,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3322,(R (R Z7437 u89 89) u105 105),Z3322,Z3322⟩⟩,⟨⟨Z989,Z4336,Z989,Z989⟩,⟨(R Z1759 u114 114),Z5251,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2432 112),(R Z6948 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3595,Z7553,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z293,Z3866,(R Z7693 u89 89),Z293⟩,⟨(R Z1196 u85 85),Z4526,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1968,(R Z6143 u105 105),Z1968,Z1968⟩,⟨Z2841,(R Z7109 u85 85),Z2841,Z2841⟩⟩,⟨⟨(R Z511 u66 66),Z4084,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1414 32),Z4682,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6718,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3121,(R Z7239 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z724,Z4228,Z724,Z724⟩,⟨(R u32 Z1575 32),Z4957,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2331,(R Z6833 u89 89),Z2331,Z2331⟩,⟨Z3417,Z7467,Z3417,Z3417⟩⟩,⟨⟨Z1021,Z4374,Z1021,Z1021⟩,⟨Z1821,Z5346,Z1821,Z1821⟩,⟨(R u112 Z2473 112),(R Z6972 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3656,(R (R Z7581 u89 89) u105 105),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z346,Z3974,(R (R Z7717 u89 89) u105 105),Z346⟩,⟨(R u96 Z1232 96),Z4566,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1998,Z6330,Z1998,Z1998⟩,⟨Z2887,Z7129,Z2887,Z2887⟩⟩,⟨⟨(R Z590 u11 11),Z4124,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1456 96),Z4722,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2191,(R Z6741 u105 105),Z2191,Z2191⟩,⟨(R Z3184 u58 58),(R Z7265 u105 105),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z777,Z4266,Z777,Z777⟩,⟨(R u96 Z1607 96),Z5146,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),(R Z6864 u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3462,(R Z7504 u85 85),Z3462,Z3462⟩⟩,⟨⟨Z1040,Z4410,Z1040,Z1040⟩,⟨Z1854,Z5476,Z1854,Z1854⟩,⟨Z2648,(R Z6994 u105 105),Z2648,Z2648⟩,⟨Z3697,Z7606,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3763,(R Z7644 u85 85),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1138,Z4462,Z1138,Z1138⟩,⟨(R Z1919 u69 69),Z5757,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7071 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z392,Z4022,Z7770,Z392⟩,⟨Z1321,Z4614,Z1321,Z1321⟩,⟨Z2027,(R Z6423 u105 105),Z2027,Z2027⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z7163,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z654,Z4166,Z654,Z654⟩,⟨(R (R Z1514 u85 85) u89 89),Z4793,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z6797,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u123 Z3255 123),Z7422,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4308,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1653 96),Z5212,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6909,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3531,Z7533,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3829,(R (R Z7668 u85 85) u105 105),(R (R Z190 u66 66) u67 67)⟩,⟨Z1164,Z4498,Z1164,Z1164⟩,⟨Z1951,Z5977,Z1951,Z1951⟩,⟨(R (R Z2810 u51 51) u53 53),Z7091,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4056,(R Z7822 u105 105),(R (R Z483 u2 2) u9 9)⟩,⟨Z1371,Z4654,Z1371,Z1371⟩,⟨(R u112 Z2064 112),Z6535,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z3092 122),(R Z7220 u105 105),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z705,Z4202,Z705,Z705⟩,⟨(R u96 Z1547 96),Z4930,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2301,(R (R Z6818 u85 85) u89 89),Z2301,Z2301⟩,⟨Z3337,(R Z7443 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z993,Z4344,Z993,Z993⟩,⟨Z1765,Z5291,Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R Z6952 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3615,(R (R Z7567 u85 85) u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3875,(R Z7699 u89 89),(R Z297 u69 69)⟩,⟨Z1201,Z4538,Z1201,Z1201⟩,⟨Z1972,Z6293,Z1972,Z1972⟩,⟨Z2865,(R Z7113 u85 85),Z2865,Z2865⟩⟩,⟨⟨(R u75 Z548 75),Z4092,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1425 32),Z4694,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2145,Z6722,Z2145,Z2145⟩,⟨Z3141,(R Z7243 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z748,Z4238,Z748,Z748⟩,⟨(R u32 Z1579 32),Z5071,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2341,Z6839,Z2341,Z2341⟩,⟨Z3434,Z7482,Z3434,Z3434⟩⟩,⟨⟨Z1025,Z4386,Z1025,Z1025⟩,⟨Z1834,Z5385,Z1834,Z1834⟩,⟨(R u112 Z2478 112),(R Z6977 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3665,(R Z7587 u89 89),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3984,(R Z7729 u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1241 96),Z4574,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2006,Z6347,Z2006,Z2006⟩,⟨Z2892,Z7133,Z2892,Z2892⟩⟩,⟨⟨(R u75 Z595 75),Z4132,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1466,Z4732,Z1466,Z1466⟩,⟨(R (R Z2214 u11 11) u59 59),Z6747,(R (R Z2214 u11 11) u59 59),(R (R Z2214 u11 11) u59 59)⟩,⟨Z3193,(R Z7274 u105 105),Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4274,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1629 32),Z5160,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z6873,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3467,(R Z7511 u85 85),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4422,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1859,Z5537,Z1859,Z1859⟩,⟨Z2671,Z7004,Z2671,Z2671⟩,⟨Z3716,(R Z7613 u105 105),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3799,(R Z7648 u85 85),(R u3 Z146 3)⟩,⟨(R Z1142 u85 85),Z4470,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨Z2780,Z7076,Z2780,Z2780⟩⟩,⟨⟨Z401,Z4030,(R Z7777 u105 105),Z401⟩,⟨(R Z1330 u58 58),Z4622,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2032 48),(R (R Z6465 u85 85) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3052,Z7192,Z3052,Z3052⟩⟩,⟨⟨(R Z668 u69 69),Z4174,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1519,Z4806,Z1519,Z1519⟩,⟨(R u112 Z2273 112),Z6801,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7426 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u3 Z942 3),Z4318,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5217,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),Z6932,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3563,Z7540,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z262,Z3854,(R Z7678 u85 85),Z262⟩,⟨Z1180,Z4508,Z1180,Z1180⟩,⟨Z1957,Z6041,Z1957,Z1957⟩,⟨Z2823,Z7099,Z2823,Z2823⟩⟩,⟨⟨Z497,Z4064,Z7833,Z497⟩,⟨(R u75 Z1394 75),Z4662,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2071 112),(R Z6576 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3106 57),(R (R Z7227 u85 85) u89 89),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z715,Z4212,Z715,Z715⟩,⟨(R u96 Z1557 96),Z4936,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,(R (R Z6822 u85 85) u105 105),Z2312,Z2312⟩,⟨Z3378,Z7452,Z3378,Z3378⟩⟩,⟨⟨Z1005,Z4352,Z1005,Z1005⟩,⟨Z1796,Z5305,Z1796,Z1796⟩,⟨(R u48 Z2458 48),Z6958,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3619,(R (R Z7571 u85 85) u105 105),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z308,Z3879,(R (R Z7705 u89 89) u105 105),Z308⟩,⟨(R u32 Z1210 32),Z4548,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1976,(R Z6307 u89 89),Z1976,Z1976⟩,⟨Z2870,(R Z7119 u89 89),Z2870,Z2870⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4102,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1432 32),Z4702,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2177,Z6726,Z2177,Z2177⟩,⟨(R Z3154 u121 121),Z7249,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u75 Z763 75),Z4248,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1599 96),Z5093,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,Z6844,Z2345,Z2345⟩,⟨Z3449,Z7491,Z3449,Z3449⟩⟩,⟨⟨Z1030,Z4394,Z1030,Z1030⟩,⟨Z1845,Z5398,Z1845,Z1845⟩,⟨(R u112 Z2485 112),(R Z6983 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3672,Z7591,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z374,Z3994,Z7740,Z374⟩,⟨(R u96 Z1247 96),Z4584,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2013,Z6361,Z2013,Z2013⟩,⟨(R u122 Z2984 122),Z7141,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z606,Z4140,Z606,Z606⟩,⟨Z1479,Z4740,Z1479,Z1479⟩,⟨(R u123 Z2232 123),(R Z6752 u85 85),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3208,(R Z7399 u85 85),Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4282,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1637 32),Z5176,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2377 112),(R Z6889 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3493,(R (R Z7515 u89 89) u105 105),Z3493,Z3493⟩⟩,⟨⟨Z1100,Z4432,Z1100,Z1100⟩,⟨Z1865,Z5571,Z1865,Z1865⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7016 u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3722,Z7619,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3818,(R Z7655 u85 85),Z160⟩,⟨(R Z1146 u85 85),Z4480,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1931,Z5852,Z1931,Z1931⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7083 u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4038,Z7783,(R u75 (R u65 Z434 65) 75)⟩,⟨(R u122 Z1349 122),Z4632,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2041 48),(R Z6499 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3077 u59 59),Z7202,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z676,Z4186,Z676,Z676⟩,⟨(R u32 Z1523 32),Z4904,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z6808,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7433 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z967,Z4328,Z967,Z967⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5236,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z6939 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3575,(R Z7546 u105 105),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3861,(R Z7689 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1192,Z4516,Z1192,Z1192⟩,⟨Z1962,Z6063,Z1962,Z1962⟩,⟨(R (R Z2836 u115 115) u117 117),Z7103,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R Z506 u66 66),Z4074,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u123 Z1404 123),Z4672,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2079,Z6713,Z2079,Z2079⟩,⟨(R u57 Z3112 57),(R Z7233 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z719,Z4220,Z719,Z719⟩,⟨(R u96 Z1561 96),Z4945,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2318,(R Z6829 u89 89),Z2318,Z2318⟩,⟨Z3394,Z7460,Z3394,Z3394⟩⟩,⟨⟨Z1016,Z4364,Z1016,Z1016⟩,⟨(R (R Z1817 u67 67) u115 115),Z5321,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2467 48),Z6965,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3635,(R Z7577 u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z320,Z3883,(R Z7711 u89 89),Z320⟩,⟨(R u32 Z1218 32),Z4558,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1990,Z6318,Z1990,Z1990⟩,⟨Z2878,(R Z7123 u89 89),Z2878,Z2878⟩⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,⟨(R u96 Z1446 96),Z4710,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u122 Z2181 122),(R Z6737 u89 89),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3179 u58 58),Z7253,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R u75 Z767 75),Z4258,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1603 96),Z5110,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R Z6856 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3455,Z7497,Z3455,Z3455⟩⟩,⟨⟨Z1036,Z4402,Z1036,Z1036⟩,⟨Z1850,Z5417,Z1850,Z1850⟩,⟨Z2628,(R Z6987 u89 89),Z2628,Z2628⟩,⟨Z3680,(R Z7598 u105 105),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z379,Z4006,(R Z7748 u105 105),Z379⟩,⟨(R u57 Z1261 57),Z4592,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2019,Z6381,Z2019,Z2019⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z7148,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z622,Z4150,Z622,Z622⟩,⟨Z1484,Z4770,Z1484,Z1484⟩,⟨Z2242,Z6758,Z2242,Z2242⟩,⟨(R Z3234 u59 59),(R Z7404 u105 105),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z894,Z4290,Z894,Z894⟩,⟨(R u96 Z1643 96),Z5197,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z6896,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3510,(R Z7521 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1107,Z4440,Z1107,Z1107⟩,⟨Z1869,Z5609,Z1869,Z1869⟩,⟨Z2734,Z7023,Z2734,Z2734⟩,⟨Z3737,(R (R Z7634 u85 85) u89 89),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3760,(R (R Z7639 u85 85) u89 89),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1133,Z4452,Z1133,Z1133⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5692,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7049,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z4016,Z7758,Z386⟩,⟨Z1312,Z4604,Z1312,Z1312⟩,⟨Z2024,(R Z6408 u89 89),Z2024,Z2024⟩,⟨(R u123 Z3032 123),(R Z7157 u105 105),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z647,Z4160,Z647,Z647⟩,⟨Z1502,Z4779,Z1502,Z1502⟩,⟨(R u48 Z2253 48),(R Z6794 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u123 Z3250 123),Z7415,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨Z920,Z4300,Z920,Z920⟩,⟨(R u96 Z1649 96),Z5203,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R Z6905 u85 85),Z2401,Z2401⟩,⟨Z3524,Z7526,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z187,Z3826,(R Z7663 u85 85),Z187⟩,⟨Z1159,Z4490,Z1159,Z1159⟩,⟨Z1946,Z5963,Z1946,Z1946⟩,⟨Z2797,(R Z7088 u105 105),Z2797,Z2797⟩⟩,⟨⟨Z472,Z4050,Z7808,Z472⟩,⟨(R Z1354 u89 89),Z4644,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2050 48),(R Z6529 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 Z3086 123),Z7210,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z702,Z4196,Z702,Z702⟩,⟨(R u32 Z1534 32),Z4924,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2292,Z6813,Z2292,Z2292⟩,⟨Z3328,(R Z7438 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z990,Z4338,Z990,Z990⟩,⟨(R (R Z1761 u66 66) u114 114),Z5263,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2433 112),Z6949,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3596,Z7556,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3868,(R Z7696 u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1197 u85 85),Z4530,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1969,Z6153,Z1969,Z1969⟩,⟨Z2861,(R Z7110 u85 85),Z2861,Z2861⟩⟩,⟨⟨(R u75 Z541 75),Z4086,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1418 32),Z4686,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2136,(R Z6719 u85 85),Z2136,Z2136⟩,⟨(R u57 Z3124 57),(R Z7240 u89 89),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z745 u11 11),Z4230,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1576 32),Z4961,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,(R Z6834 u89 89),Z2335,Z2335⟩,⟨Z3418,(R Z7468 u105 105),Z3418,Z3418⟩⟩,⟨⟨Z1022,Z4378,Z1022,Z1022⟩,⟨Z1822,Z5361,Z1822,Z1822⟩,⟨(R u112 Z2474 112),(R Z6973 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3660,(R Z7582 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3976,(R Z7722 u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1235 96),Z4568,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1999,Z6334,Z1999,Z1999⟩,⟨Z2888,(R Z7130 u105 105),Z2888,Z2888⟩⟩,⟨⟨Z591,Z4126,Z591,Z591⟩,⟨(R u96 Z1457 96),Z4724,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2200,Z6742,Z2200,Z2200⟩,⟨(R u122 Z3189 122),Z7267,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4268,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z5150,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R Z6868 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3463,(R (R Z7505 u85 85) u105 105),Z3463,Z3463⟩⟩,⟨⟨Z1041,Z4414,Z1041,Z1041⟩,⟨Z1856,Z5477,Z1856,Z1856⟩,⟨(R (R Z2649 u50 50) u51 51),Z6996,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3701,Z7608,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3764,(R (R Z7645 u85 85) u105 105),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1139,Z4464,Z1139,Z1139⟩,⟨(R (R Z1920 u69 69) u117 117),Z5759,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2774,Z7073,Z2774,Z2774⟩⟩,⟨⟨Z395,Z4024,Z7771,Z395⟩,⟨Z1324,Z4616,Z1324,Z1324⟩,⟨Z2028,(R Z6424 u105 105),Z2028,Z2028⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z7166,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z660,Z4168,Z660,Z660⟩,⟨(R Z1516 u85 85),Z4800,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2260 48),Z6798,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u123 Z3256 123),(R (R Z7423 u85 85) u89 89),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4310,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1655 96),Z5213,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z6912,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3536,Z7534,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3830,(R (R Z7669 u85 85) u105 105),(R (R Z191 u66 66) u67 67)⟩,⟨Z1167,Z4500,Z1167,Z1167⟩,⟨Z1953,Z6005,Z1953,Z1953⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7096 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4058,(R Z7823 u105 105),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1381 u11 11),Z4656,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2065 112),(R Z6541 u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z3093 122),Z7221,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z706,Z4204,Z706,Z706⟩,⟨(R u96 Z1548 96),Z4932,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2302,(R Z6819 u85 85),Z2302,Z2302⟩,⟨Z3339,Z7445,Z3339,Z3339⟩⟩,⟨⟨Z999,Z4346,Z999,Z999⟩,⟨Z1770,Z5301,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z6953,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3616,(R Z7568 u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3876,(R Z7700 u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1203 32),Z4540,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1973,Z6294,Z1973,Z1973⟩,⟨Z2866,(R Z7114 u85 85),Z2866,Z2866⟩⟩,⟨⟨(R u75 Z550 75),Z4094,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1426 32),Z4696,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2159 u58 58),Z6723,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3147,(R Z7244 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R Z749 u11 11),Z4240,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1580 32),Z5072,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2342 u105 105),Z6840,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3437,Z7485,Z3437,Z3437⟩⟩,⟨⟨Z1027,Z4388,Z1027,Z1027⟩,⟨Z1840,Z5390,Z1840,Z1840⟩,⟨(R u112 Z2480 112),(R Z6978 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3668,Z7588,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3986,(R Z7734 u105 105),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1242 96),Z4576,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2007,Z6349,Z2007,Z2007⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7138 u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R u75 Z599 75),Z4134,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1471,Z4734,Z1471,Z1471⟩,⟨(R u123 Z2223 123),Z6749,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u122 Z3201 122),(R Z7277 u105 105),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4276,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1630 32),Z5163,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2364 48),Z6880,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3488,(R Z7512 u89 89),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4426,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1860,Z5564,Z1860,Z1860⟩,⟨Z2672,Z7005,Z2672,Z2672⟩,⟨Z3718,(R Z7614 u105 105),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z3810,(R Z7651 u85 85),(R u3 Z150 3)⟩,⟨(R Z1143 u85 85),Z4474,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1925,Z5827,Z1925,Z1925⟩,⟨(R (R Z2781 u114 114) u117 117),Z7078,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z403,Z4032,(R Z7778 u105 105),Z403⟩,⟨(R Z1333 u58 58),Z4624,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2035 48),(R Z6489 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3073 u58 58) u59 59),Z7194,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨(R Z669 u69 69),Z4178,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1520 32),Z4808,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z6802,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7427 u85 85) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u3 Z944 3),Z4320,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5220,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2409 48),(R Z6934 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3564,Z7541,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z263,Z3858,(R Z7681 u85 85),Z263⟩,⟨Z1181,Z4510,Z1181,Z1181⟩,⟨Z1958,Z6042,Z1958,Z1958⟩,⟨Z2833,(R Z7100 u105 105),Z2833,Z2833⟩⟩,⟨⟨Z498,Z4066,Z498,Z498⟩,⟨(R u123 Z1395 123),Z4666,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2073 112),Z6609,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,(R Z7228 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z716,Z4214,Z716,Z716⟩,⟨(R u96 Z1558 96),Z4937,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,(R Z6823 u85 85),Z2313,Z2313⟩,⟨Z3380,Z7453,Z3380,Z3380⟩⟩,⟨⟨Z1010,Z4354,Z1010,Z1010⟩,⟨(R Z1812 u115 115),Z5308,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2460 48),(R Z6960 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3620,(R Z7572 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z309,Z3880,(R Z7706 u89 89),Z309⟩,⟨(R u32 Z1212 32),Z4550,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨Z2872,(R Z7120 u89 89),Z2872,Z2872⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4104,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u96 Z1440 96),Z4704,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2178 122),Z6734,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7250 u105 105),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z764,Z4250,Z764,Z764⟩,⟨(R u96 Z1600 96),Z5100,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u105 105),(R Z6849 u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3451,Z7493,Z3451,Z3451⟩⟩,⟨⟨Z1031,Z4396,Z1031,Z1031⟩,⟨Z1846,Z5402,Z1846,Z1846⟩,⟨(R u112 Z2487 112),(R Z6984 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3674,Z7592,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z375,Z3996,(R Z7741 u105 105),Z375⟩,⟨Z1250,Z4586,Z1250,Z1250⟩,⟨Z2015,Z6365,Z2015,Z2015⟩,⟨(R u122 Z2985 122),(R Z7145 u105 105),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z617,Z4142,Z617,Z617⟩,⟨Z1480,Z4753,Z1480,Z1480⟩,⟨(R u75 Z2233 75),(R Z6753 u89 89),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3211,(R Z7400 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4284,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1638 32),Z5177,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),(R Z6890 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3495,(R Z7516 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z1101,Z4434,Z1101,Z1101⟩,⟨Z1866,Z5575,Z1866,Z1866⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7017 u105 105),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3724,Z7623,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3820,(R Z7656 u85 85),Z161⟩,⟨Z1148,Z4482,Z1148,Z1148⟩,⟨Z1934,Z5862,Z1934,Z1934⟩,⟨(R Z2786 u114 114),(R Z7084 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u65 Z437 65),Z4042,Z7787,(R u65 Z437 65)⟩,⟨Z1350,Z4634,Z1350,Z1350⟩,⟨(R u48 Z2044 48),(R Z6500 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3078 u58 58),(R Z7203 u85 85),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z692,Z4188,Z692,Z692⟩,⟨(R u32 Z1530 32),Z4911,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z6809,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7434 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4330,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5237,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6941,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3579,(R Z7547 u105 105),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z287,Z3862,(R (R Z7690 u89 89) u105 105),Z287⟩,⟨Z1193,Z4518,Z1193,Z1193⟩,⟨Z1963,Z6065,Z1963,Z1963⟩,⟨(R Z2838 u115 115),Z7106,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z507 u66 66),Z4078,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u123 (R u75 Z1405 75) 123),Z4674,(R u123 (R u75 Z1405 75) 123),(R u123 (R u75 Z1405 75) 123)⟩,⟨Z2084,Z6714,Z2084,Z2084⟩,⟨Z3115,(R Z7234 u85 85),Z3115,Z3115⟩⟩,⟨⟨Z720,Z4222,Z720,Z720⟩,⟨Z1572,Z4946,Z1572,Z1572⟩,⟨Z2319,(R Z6830 u89 89),Z2319,Z2319⟩,⟨Z3395,(R Z7461 u105 105),Z3395,Z3395⟩⟩,⟨⟨Z1017,Z4366,Z1017,Z1017⟩,⟨Z1818,Z5326,Z1818,Z1818⟩,⟨(R u48 Z2469 48),Z6966,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3639,(R Z7578 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z334,Z3884,(R (R Z7712 u89 89) u105 105),Z334⟩,⟨(R u32 Z1219 32),Z4560,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1991,(R Z6322 u105 105),Z1991,Z1991⟩,⟨Z2879,(R Z7124 u89 89),Z2879,Z2879⟩⟩,⟨⟨Z580,Z4116,Z580,Z580⟩,⟨(R u96 Z1450 96),Z4714,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2182 122),Z6738,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3180 u58 58),Z7256,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R u75 Z768 75),Z4260,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1604 96),Z5113,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6857,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3456,(R (R Z7501 u85 85) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z1037,Z4404,Z1037,Z1037⟩,⟨Z1851,Z5421,Z1851,Z1851⟩,⟨Z2645,(R Z6991 u89 89),Z2645,Z2645⟩,⟨Z3682,Z7599,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z380,Z4008,(R Z7750 u105 105),Z380⟩,⟨(R u57 Z1267 57),Z4594,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2020,Z6397,Z2020,Z2020⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7151,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z628,Z4152,Z628,Z628⟩,⟨Z1485,Z4773,Z1485,Z1485⟩,⟨(R u48 Z2243 48),Z6759,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3235,Z7406,Z3235,Z3235⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4292,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5198,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6897,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3515,Z7522,Z3515,Z3515⟩⟩,⟨⟨Z1108,Z4442,Z1108,Z1108⟩,⟨Z1870,Z5611,Z1870,Z1870⟩,⟨Z2748,Z7027,Z2748,Z2748⟩,⟨Z3741,(R (R Z7635 u85 85) u89 89),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44604 ok44604)
