import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s28103 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 1433767) (lf 7379481342685233922078) (lf 1433767) (lf 1433767)) (node (lf 14027448525) (lf 1157559254988521498) (lf 14027448525) (lf 14027448525)) (node (lf 136905641205941) (lf 135255500439656) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 43433863536651) (lf 878304192522305566) (lf 43433863536651) (lf 43433863536651)) (node (lf 11437260579666835947558) (lf 8855401018067335692328) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14564368585) (lf 1157562556476244038) (lf 14564368585) (lf 14564368585)) (lf 13946306040904549089338)) (node (node (lf 32437539397643) (lf 981897974504865827) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107757) (lf 7896107285733515526202) (lf 8389107757) (lf 8389107757)) (node (lf 14967070935) (lf 111060204470286) (lf 14967070935) (lf 14967070935)) (lf 3211535)) (node (node (lf 1026919682631073957) (lf 9372026936926361485336) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1468220762757849154) (lf 9150666044325327929434) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 128108474212521) (lf 8560090981101837107236) (lf 128108474212521) (lf 128108474212521)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 11879702697) (lf 9297996769550045495326) (lf 11879702697) (lf 11879702697)) (node (lf 133605361361107) (lf 1157552658589745188) (lf 133605361361107) (lf 133605361361107)) (node (lf 69826975031351) (lf 9224471026222716846154) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 927837191354310790) (lf 1134999473396146216) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9076653869361651925158) (lf 8855355984270085161004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 1157560359734657128) (lf 121510733439131) (lf 121510733439131)) (lf 114852675792889672658288700)) (node (node (lf 119859250970779) (lf 1135039055815114787) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228309039) (lf 9150566947541339553850) (lf 4228309039) (lf 4228309039)) (node (lf 1827033) (lf 6567779565245240213530) (lf 1827033) (lf 1827033)) (lf 3326235)) (node (node (lf 1035923583082487942) (lf 9371657643955939688476) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118761216090310) (lf 738678858970333196) (lf 118761216090310) (lf 118761216090310)) (node (lf 7583932461) (lf 9076743930354720194596) (lf 7583932461) (lf 7583932461)) (lf 3490127))) (node (node (node (lf 1188989886728962052) (lf 900799095143686160) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 133603213631667) (lf 9298239963929923944478) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1125991177113255974) (lf 1761367) (lf 1761367)) (lf 9372063017957162926262)) (node (node (lf 14295441541) (lf 981880382318559267) (lf 14295441541) (lf 14295441541)) (node (lf 12416622761) (lf 8855401021365870575662) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 6125057699778824273932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17114783935)) (node (node (lf 10551960982613844549658) (lf 8043483056850111528976) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 516157) (lf 8855401035659521736776) (lf 516157) (lf 516157)) (node (lf 194620672196642) (lf 97866870046746) (lf 194620672196642) (lf 194620672196642)) (lf 3260711)) (node (node (lf 828759099802173604) (lf 7600896313666168111132) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5167996941) (lf 725164211931660302) (lf 5167996941) (lf 5167996941)) (node (lf 131956832059566) (lf 9224281855247157641254) (lf 131956832059566) (lf 131956832059566)) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 981868287690563608) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622771) (lf 9150422822457658785832) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061571270) (lf 17248600134) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445854497302812229816)) (node (node (lf 12282224775) (lf 1135009369000796218) (lf 12282224775) (lf 12282224775)) (node (lf 12819325083) (lf 7896107283534492270646) (lf 12819325083) (lf 12819325083)) (node (lf 16980353237) (lf 6051225688587089690638) (lf 16980353237) (lf 16980353237)) (lf 3260675)) (node (node (lf 1319057) (lf 9298077826646756917264) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 9150666036628746534988) (lf 1450145) (lf 1450145)) (node (lf 2023655) (lf 9076743924857162055706) (lf 2023655) (lf 2023655)) (lf 3391797)) (node (node (lf 12684992677) (lf 8855401011470265925660) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 1157560353694859278) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 111063962566726) (lf 16846315699) (lf 16846315699)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 12819226791) (lf 6863008537417445982238) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 747687706754334756) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 137455463252086) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9961593105863934074890) (lf 927828389891956766) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639155) (lf 9298140890235679752232) (lf 12416639155) (lf 12416639155)) (node (lf 16711884953) (lf 1157552661139882058) (lf 16711884953) (lf 16711884953)) (lf 1144052860663513306)) (node (node (lf 50031738740763) (lf 1144030862041055299) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 8043699252721969889338) (lf 12685107357) (lf 12685107357)) (node (lf 14967038159) (lf 135249460641806) (lf 14967038159) (lf 14967038159)) (lf 3440913)) (node (node (lf 1368103) (lf 6420178592157042720796) (lf 1368103) (lf 1368103)) (node (lf 127007486173319) (lf 9372081016405773746266) (lf 127007486173319) (lf 127007486173319)) (node (lf 136904835670185) (lf 108862657576996) (lf 136904835670185) (lf 136904835670185)) (lf 3342663))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 11879686289) (lf 8043681222930297585694) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970819895490) (lf 1157522971909570598) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 136905775538391)) (node (node (lf 5435957263) (lf 927836086473351212) (lf 5435957263) (lf 5435957263)) (node (lf 3825655833) (lf 8855419034664868462636) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356819) (lf 1157562559563251828) (lf 138003676356819) (lf 138003676356819)) (lf 1153060609606779068)) (node (node (lf 85837127663781805736280076) (lf 1144046259834699888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 9298239979323086733370) (lf 8523341871) (lf 8523341871)) (node (lf 1810649) (lf 7748371185964799000602) (lf 1810649) (lf 1810649)) (lf 3359007)) (node (node (lf 26940786663461) (lf 7527046286976412385308) (lf 26940786663461) (lf 26940786663461)) (node (lf 127557846040777) (lf 801729253753634828) (lf 127557846040777) (lf 127557846040777)) (node (lf 1639371844128178220) (lf 9224471005331995918372) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3293523))) (node (node (node (lf 1812062219) (lf 963849490866135056) (lf 1812062219) (lf 1812062219)) (node (lf 133053390684339) (lf 7527046293573482151976) (lf 133053390684339) (lf 133053390684339)) (node (lf 119311441748167) (lf 891810593559330866) (lf 119311441748167) (lf 119311441748167)) (lf 66528440393817)) (node (node (lf 14295670941) (lf 1135002771930857507) (lf 14295670941) (lf 14295670941)) (node (lf 16711622825) (lf 9372026949020989390894) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 7748380185467472363532) (lf 8389369947) (lf 8389369947)) (lf 1056893)) (node (node (lf 12819095707) (lf 8043492064049366286352) (lf 12819095707) (lf 12819095707)) (node (lf 1564861) (lf 8855419050058031251528) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 108861986488346) (lf 1990887) (lf 1990887)) (lf 3391789)) (node (node (lf 1044936280432255142) (lf 8855274910680699322396) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 990906280989769868) (lf 1157516373229092878) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13577380161131920359472) (lf 108863597101106) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3195235))) (node (node (node (lf 774704907479523460) (lf 837755297094647836) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12148170917) (lf 7600959370658021179432) (lf 12148170917) (lf 12148170917)) (node (lf 8120901719) (lf 15570575464) (lf 8120901719) (lf 8120901719)) (lf 69827377979499)) (node (node (lf 100066162573446) (lf 1117002666804314179) (lf 100066162573446) (lf 100066162573446)) (node (lf 138001260109979) (lf 9298077847537477845046) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353181) (lf 6125057700878335901710) (lf 16980353181) (lf 16980353181)) (lf 3326211)) (node (node (lf 1351717) (lf 5829873772398985314328) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 9372062994310682837068) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 9224480007033692536858) (lf 16577781927) (lf 16577781927)) (lf 3473719)) (node (node (lf 846773498580074636) (lf 9371927859933582409756) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 747686059164614682) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867061) (lf 135253218738246) (lf 68727597867061) (lf 68727597867061)) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3244411) (lf 1089541) (lf 1089541)) (node (lf 3288719377) (lf 7379535385880762466334) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 11006910500) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618382004) (lf 8560235114981610897478) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 113811198713999) (lf 981891931754414110) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015642841255) (lf 9372026945722454507560) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 1107996569813041226) (lf 52232909905947) (lf 52232909905947)) (lf 1144052310303523002)) (node (node (lf 102815008792731) (lf 1144031961552699427) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 8043708259921224646714) (lf 16980091061) (lf 16980091061)) (node (lf 14966972575) (lf 8560181040999756775438) (lf 14966972575) (lf 14966972575)) (lf 3408153)) (node (node (lf 1324087979945549858) (lf 7379409283991684235292) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 8486466154191170060422) (lf 9372081032898448162936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579047833768) (lf 134151425392676) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162443))) (node (node (node (lf 4899282949) (lf 119859854393379) (lf 4899282949) (lf 4899282949)) (node (lf 16174686353) (lf 9371864810638310735902) (lf 16174686353) (lf 16174686353)) (node (lf 1531287651155116117) (lf 1157533967026012198) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 140204310421719)) (node (node (lf 792721505079378060) (lf 1135001672419213347) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8120639541) (lf 9372080991117006307372) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 7305550241306580729868) (lf 120410684874907) (lf 120410684874907)) (lf 69827243728959)) (node (node (lf 14832345243) (lf 1144052852273938499) (lf 14832345243) (lf 14832345243)) (node (lf 12819325087) (lf 8855355999663247949896) (lf 12819325087) (lf 12819325087)) (node (lf 1777873) (lf 9224110711864247484442) (lf 1777873) (lf 1777873)) (lf 3178789)) (node (node (lf 7046766631) (lf 8043564128240474112028) (lf 7046766631) (lf 7046766631)) (node (lf 99740291179273090748661770) (lf 909815644810723340) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114734767) (lf 111061815083046) (lf 17114734767) (lf 17114734767)) (lf 3539285))) (node (node (node (lf 15944059559941) (lf 1080943082922860560) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864371) (lf 7379517376979811090472) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577667287) (lf 1157540564901183538) (lf 16577667287) (lf 16577667287)) (lf 113643749955257345633878072)) (node (node (lf 116560313385092) (lf 981883680853491747) (lf 116560313385092) (lf 116560313385092)) (node (lf 67624193450011) (lf 8043618184630142189620) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241820701) (lf 7453286323483111211020) (lf 6241820701) (lf 6241820701)) (lf 2105597)) (node (node (lf 1318945) (lf 7379472327789397770256) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 9298276015816687157320) (lf 2105535) (lf 2105535)) (node (lf 16443580645) (lf 134150754304026) (lf 16443580645) (lf 16443580645)) (lf 3457327)) (node (node (lf 1425580) (lf 7527172387765978988572) (lf 1425580) (lf 1425580)) (node (lf 120960239378572) (lf 17248141326) (lf 120960239378572) (lf 120960239378572)) (node (lf 16577896691) (lf 134152364916786) (lf 16577896691) (lf 16577896691)) (lf 3342691))) (node (node (node (lf 918828892453707908) (lf 927827290380328988) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16443187381) (lf 9298059825442386935848) (lf 16443187381) (lf 16443187381)) (node (lf 5973385241) (lf 17248993398) (lf 5973385241) (lf 5973385241)) (lf 68727732002875)) (node (node (lf 117659959279750) (lf 1080976068271767587) (lf 117659959279750) (lf 117659959279750)) (node (lf 4094124085) (lf 9298122883533751631926) (lf 4094124085) (lf 4094124085)) (node (lf 8523604059) (lf 91268994875406) (lf 8523604059) (lf 8523604059)) (lf 3482023)) (node (node (lf 10773132748219717271556) (lf 6862900447727854010392) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630403) (lf 9372062995410194464846) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 7453232293481722200100) (lf 66528037642281) (lf 66528037642281)) (lf 3350935)) (node (node (lf 1360113478899384334) (lf 6862945487022662680606) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1712209) (lf 17248239642) (lf 1712209) (lf 1712209)) (node (lf 1675405039931916340) (lf 134153975529546) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3342709)))) (node (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 3288670225) (lf 7896044219945569435678) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157712302146) (lf 909817295487451172) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 2023543) (lf 9002956974950468698186) (lf 2023543) (lf 2023543))) (node (node (lf 783713206245908614) (lf 900827139132686376) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16577388723) (lf 9371765739143089799212) (lf 16577388723) (lf 16577388723)) (node (lf 67626072694811) (lf 1157552661676752978) (lf 67626072694811) (lf 67626072694811)) (lf 8389615709)) (node (node (lf 102265185861787) (lf 1135026961187029059) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341815) (lf 8855401027962940342330) (lf 4228341815) (lf 4228341815)) (node (lf 761945) (lf 8560235084195285319694) (lf 761945) (lf 761945)) (lf 3195163)) (node (node (lf 127005338443943) (lf 8043492070646436053020) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 725157614727577612) (lf 7047028807) (lf 7047028807)) (node (lf 8255266891) (lf 9076707901557701165092) (lf 8255266891) (lf 8255266891)) (lf 3342667))) (node (node (node (lf 4899282969) (lf 756683906732064784) (lf 4899282969) (lf 4899282969)) (node (lf 1378133375302656034) (lf 8855419026968287068190) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14832804051) (lf 1157540564095877158) (lf 14832804051) (lf 14832804051)) (lf 9372063017957968363734)) (node (node (lf 10537345157) (lf 900815587818102830) (lf 10537345157) (lf 10537345157)) (node (lf 12416639157) (lf 7600959373956556062766) (lf 12416639157) (lf 12416639157)) (node (lf 8191345281055680184474) (lf 6567734521552385032204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 14093889002893577273406)) (node (node (lf 1302559) (lf 5829873768000938803216) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 8855365006862502707272) (lf 17114325175) (lf 17114325175)) (node (lf 1712289) (lf 7748380193164053757978) (lf 1712289) (lf 1712289)) (lf 3309861)) (node (node (lf 101716168335525) (lf 8043600157037493141532) (lf 101716168335525) (lf 101716168335525)) (node (lf 113263389532354) (lf 1157559254048997388) (lf 113263389532354) (lf 113263389532354)) (node (lf 15503843503) (lf 135251071254566) (lf 15503843503) (lf 15503843503)) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 1143993478645571600) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950966136882) (lf 7379535391378320605224) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430134471) (lf 1157562555134066738) (lf 14430134471) (lf 14430134471)) (lf 136905775456473)) (node (node (lf 14429708441) (lf 1144021519950659638) (lf 14429708441) (lf 14429708441)) (node (lf 12685107379) (lf 9372026952319524274228) (lf 12685107379) (lf 12685107379)) (node (lf 14832853197) (lf 127552744914956) (lf 14832853197) (lf 14832853197)) (lf 3195139)) (node (node (lf 270353) (lf 7527172381168909221904) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 8855401037858544992332) (lf 2105533) (lf 2105533)) (node (lf 1908967) (lf 9076689881661633511450) (lf 1908967) (lf 1908967)) (lf 3227955)) (node (node (lf 3020201997) (lf 9371864809538799108124) (lf 3020201997) (lf 3020201997)) (node (lf 12322848423588720590862) (lf 1044923633766301710) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846348531) (lf 7748542335944778924082) (lf 16846348531) (lf 16846348531)) (lf 3342697))) (node (node (node (lf 25840603766799) (lf 1134992876326379548) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 8855364989270316662824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 1157540566243360838) (lf 14564384981) (lf 14564384981)) (lf 69827243499579)) (node (node (lf 1777817) (lf 1144026463994478627) (lf 1777817) (lf 1777817)) (node (lf 4094074925) (lf 9372026953419035902006) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 9224119712466432475150) (lf 6376054815) (lf 6376054815)) (lf 3211529)) (node (node (lf 125905692598437) (lf 8043618169236979400728) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 9371927891819419615318) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598065704) (lf 9076545771971115532324) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473729)) (node (node (lf 11879702671) (lf 6862963501421172195358) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 1157536165243994138) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028069) (lf 134154512400466) (lf 139104933028069) (lf 139104933028069)) (lf 3309943))))) (node (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 12819226767) (lf 8043564129339985739806) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 1157560354500165658) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 137454523727976) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43433863667727) (lf 900806791725080606) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855654) (lf 9150548923247225389096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885013) (lf 945866983227408458) (lf 16711885013) (lf 16711885013)) (lf 139105067032763)) (node (node (lf 50029725442059) (lf 1080977167783411779) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107741) (lf 8043681238323460374586) (lf 8389107741) (lf 8389107741)) (node (lf 14967070927) (lf 115458251046926) (lf 14967070927) (lf 14967070927)) (lf 3244303)) (node (node (lf 1026915284316102788) (lf 9372080980121890029592) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393167559) (lf 9298239996915272777818) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 9002812838871671652388) (lf 136905372803273) (lf 136905372803273)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 11879702673) (lf 9371783745845017919518) (lf 11879702673) (lf 11879702673)) (node (lf 133605361377491) (lf 1157560355171254308) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537923153974) (lf 9224480033421971603530) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1140973581) (lf 1144006672785104936) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 9150503889449974857772) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 1126027460996972648) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609606975708)) (node (node (lf 1286173) (lf 1135039055815114819) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 9298140900131284402234) (lf 4228309023) (lf 4228309023)) (node (lf 1827025) (lf 90170288537626) (lf 1827025) (lf 1827025)) (lf 3391773)) (node (node (lf 1035927981128999046) (lf 6862945485923151052828) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127557309112518) (lf 747674506507853836) (lf 127557309112518) (lf 127557309112518)) (node (lf 8389238829) (lf 9224317882944665042980) (lf 8389238829) (lf 8389238829)) (lf 3195219))) (node (node (node (lf 1006739467) (lf 918813493921341456) (lf 1006739467) (lf 1006739467)) (node (lf 102266796671155) (lf 9372026940224896368670) (lf 102266796671155) (lf 102266796671155)) (node (lf 48934106587207) (lf 1157562554328760358) (lf 48934106587207) (lf 48934106587207)) (lf 9372058511608756486326)) (node (node (lf 14295670937) (lf 981880382318731310) (lf 14295670937) (lf 14295670937)) (node (lf 12416622745) (lf 9150548926545760272430) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 86441664369572614550798350) (lf 6862900443329807499280) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516153) (lf 9150548940839411433544) (lf 516153) (lf 516153)) (node (lf 1892581) (lf 7305712378589747757082) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 8560118009301034123428) (lf 7822257242551085383708) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 738678859104550926) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654084542638) (lf 9002956955159259398182) (lf 139654084542638) (lf 139654084542638)) (lf 3514795))) (node (node (node (lf 112711552868493) (lf 1134990677303123992) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025331) (lf 9297996775047603634216) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 17248632906) (lf 1777753) (lf 1777753)) (lf 9445854497302006923448)) (node (node (lf 14429708423) (lf 927851479636181059) (lf 14429708423) (lf 14429708423)) (node (lf 16845889723) (lf 8855337975369133785142) (lf 16845889723) (lf 16845889723)) (node (lf 14832803997) (lf 6125012664882062114830) (lf 14832803997) (lf 14832803997)) (lf 3285391)) (node (node (lf 303139) (lf 9371864802941729341456) (lf 303139) (lf 303139)) (node (lf 2105521) (lf 9298239989218691383372) (lf 2105521) (lf 2105521)) (node (lf 1892551) (lf 9224317877447106904090) (lf 1892551) (lf 1892551)) (lf 3424565)) (node (node (lf 11611185293) (lf 8855419025868775440412) (lf 11611185293) (lf 11611185293)) (node (lf 14966972619) (lf 1125988427059118094) (lf 14966972619) (lf 14966972619)) (node (lf 16309182643) (lf 115462009143366) (lf 16309182643) (lf 16309182643)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3162491) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 8043600158137004769310) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 1157522971775352868) (lf 16174948557) (lf 16174948557)) (node (lf 134705544077493) (lf 7748542346939895201862) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 87420906365063) (lf 963857187447529502) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802102669491) (lf 9371927866530652176424) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 1098989367538040865) (lf 1794139) (lf 1794139)) (lf 1144052860663513274)) (node (node (lf 50031738707979) (lf 981902372551442467) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 8855355991966666555450) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 137448483930126) (lf 17114587351) (lf 17114587351)) (lf 3457297)) (node (node (lf 30239724216359) (lf 6641539521041959993372) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489772093634) (lf 9298276037806919712880) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052579048063176) (lf 111061680865316) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375433))) (node (node (node (lf 1677860869) (lf 3473791) (lf 1677860869) (lf 1677860869)) (node (lf 16174686381) (lf 9150485867354883948574) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970954113218) (lf 11141390374) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 140204444672215)) (node (node (lf 5436219409) (lf 981879282806915107) (lf 5436219409) (lf 5436219409)) (node (lf 8120639543) (lf 9298140892434703007788) (lf 8120639543) (lf 8120639543)) (node (lf 138003676356811) (lf 1157562559697469558) (lf 138003676356811) (lf 138003676356811)) (lf 1153060609204125884)) (node (node (lf 10478164998020239958028) (lf 1135043453861691427) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341855) (lf 9298276008120105762874) (lf 8523341855) (lf 8523341855)) (node (lf 1810641) (lf 8560027925209495666714) (lf 1810641) (lf 1810641)) (lf 3408159)) (node (node (lf 2751782949) (lf 8043555121041219354652) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 10805673996) (lf 1663051) (lf 1663051)) (node (lf 1639378441197944876) (lf 97867675353126) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3342675))) (node (node (node (lf 5033287691) (lf 963849490866397200) (lf 5033287691) (lf 5033287691)) (node (lf 133053390700723) (lf 7379481348182792060968) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804250415315) (lf 1157533967831318578) (lf 135804250415315) (lf 135804250415315)) (lf 66528440393785)) (node (node (lf 98966516727940) (lf 1135002771931029550) (lf 98966516727940) (lf 98966516727940)) (node (lf 1531963) (lf 9372062977818008420398) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 9076545758776975998988) (lf 6241869853) (lf 6241869853)) (lf 1056889)) (node (node (lf 122606218076303) (lf 7379454313390888255504) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564857) (lf 9150566955237920948296) (lf 1564857) (lf 1564857)) (node (lf 1892547) (lf 111061009776666) (lf 1892547) (lf 1892547)) (lf 3359023)) (node (node (lf 1044936280432255140) (lf 9150422815860589019164) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114362968260748) (lf 801729253887852558) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175145169) (lf 111062620389426) (lf 16175145169) (lf 16175145169)) (lf 3228003))) (node (node (node (lf 918820095555379332) (lf 878304192388087836) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702322573477) (lf 7896107275837910876200) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401625) (lf 17248878696) (lf 5973401625) (lf 5973401625)) (lf 69827377979483)) (node (node (lf 117658348617862) (lf 1135017065582231619) (lf 117658348617862) (lf 117658348617862)) (node (lf 16845856923) (lf 9371864823832450269238) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 90169483231246) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 6198808653873847435288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 9372081008709192351820) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 6567788577942053109796) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 1157516374034399258) (lf 13893165199) (lf 13893165199)) (node (lf 66528305913909) (lf 137452242026566) (lf 66528305913909) (lf 66528305913909)) (lf 3506545)))) (node (node (node (node (lf 106501) (lf 3277179) (lf 106501) (lf 106501)) (node (lf 7583703087) (lf 7527109338470707314718) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 17248321572) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150688575524852891828) (lf 9076843028238220197958) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 96217938911367) (lf 1080950779504255006) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819292339) (lf 9298275998224501112872) (lf 12819292339) (lf 12819292339)) (node (lf 67626341195803) (lf 1157560357721391178) (lf 67626341195803) (lf 67626341195803)) (lf 2072701)) (node (node (lf 120407194837147) (lf 1080983764853276707) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 9150512904345811009594) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 7748542316153569624078) (lf 17114587295) (lf 17114587295)) (lf 3424537)) (node (node (lf 1324087980348203042) (lf 7600770212876601507868) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8486466157489704943750) (lf 2105377) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052578913616040) (lf 135250937036836) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195211))) (node (node (node (lf 2751668241) (lf 702640711203520528) (lf 2751668241) (lf 2751668241)) (node (lf 1466419) (lf 8043708244528061857822) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 909818394999078950) (lf 134704738771155) (lf 134704738771155)) (lf 140204310421687)) (node (node (lf 7674638256168252850316) (lf 1135001672419401772) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 7896026214343152943150) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855771) (lf 7748272099076415275020) (lf 138003407855771) (lf 138003407855771)) (lf 14093889002893577470046)) (node (node (lf 12684861581) (lf 1144052856904466556) (lf 12684861581) (lf 12684861581)) (node (lf 17114325179) (lf 9150503904843137646664) (lf 17114325179) (lf 17114325179)) (node (lf 2105561) (lf 91269800181786) (lf 2105561) (lf 2105561)) (lf 3195173)) (node (node (lf 7046766629) (lf 6862999529118679597084) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233316286277107722) (lf 945844441829752844) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16174932143) (lf 115459861659686) (lf 16174932143) (lf 16174932143)) (lf 3359063))) (node (node (node (lf 24740957921293) (lf 1116971880478695440) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524299827) (lf 8855256902879259574312) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804653068499) (lf 1157552659529269298) (lf 135804653068499) (lf 135804653068499)) (lf 136905775554793)) (node (node (lf 116560313417860) (lf 1135006070465789987) (lf 116560313417860) (lf 116560313417860)) (node (lf 67623924949019) (lf 9298077846437966217268) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369933) (lf 108861046964236) (lf 8389369933) (lf 8389369933)) (lf 2105593)) (node (node (lf 270367) (lf 7379481334988652527632) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 9372062992111659581512) (lf 1548473) (lf 1548473)) (node (lf 15638241445) (lf 135250265948186) (lf 15638241445) (lf 15638241445)) (lf 3506479)) (node (node (lf 1523884) (lf 7896107269240841109532) (lf 1523884) (lf 1523884)) (node (lf 1695823) (lf 891801246435426318) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 135251876560946) (lf 16846332147) (lf 16846332147)) (lf 3178857))) (node (node (node (lf 1171471) (lf 981870486713819164) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 9371846801737359360040) (lf 12685058213) (lf 12685058213)) (node (lf 8120901705) (lf 16778535034) (lf 8120901705) (lf 8120901705)) (lf 68727731871803)) (node (node (lf 1253401) (lf 1080976068271767619) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 9150566945342316298294) (lf 4094124077) (lf 4094124077)) (node (lf 6376087583) (lf 7453232281387094294542) (lf 6376087583) (lf 6376087583)) (lf 3514795)) (node (node (lf 10773132750418740527108) (lf 8043492068447412797464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 9372026969911710318676) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 7748380198661611896868) (lf 62129453998121) (lf 62129453998121)) (lf 3375425)) (node (node (lf 1360121175547961358) (lf 7379454321087469649950) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465229) (lf 891801247240732698) (lf 5436465229) (lf 5436465229)) (node (lf 1675407238955171892) (lf 135253487173706) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3211639)))) (node (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 7583703081) (lf 8043618172535514284062) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846519874) (lf 1157536165915082788) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827109511255) (lf 9076743951245441122378) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927828394321764486) (lf 981877083783626787) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819292327) (lf 8043618180232095678508) (lf 12819292327) (lf 12819292327)) (node (lf 67626072629275) (lf 1157560358258262098) (lf 67626072629275) (lf 67626072629275)) (lf 8389615677)) (node (node (lf 119857371906203) (lf 1144034160575987747) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228341807) (lf 9298122885732774887482) (lf 4228341807) (lf 4228341807)) (node (lf 1056857) (lf 9002956941965119864846) (lf 1056857) (lf 1056857)) (lf 3244315)) (node (node (lf 127004935774343) (lf 8855148809891132719132) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532535098593321030) (lf 1157503178955145228) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8389533803) (lf 9224281854147646013476) (lf 8389533803) (lf 8389533803)) (lf 3359055))) (node (node (node (lf 1188972293469110276) (lf 783705503086960656) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 1378133375436873762) (lf 9150566932148176764958) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16443416787) (lf 1157552658723962918) (lf 16443416787) (lf 16443416787)) (lf 9372063017957968363702)) (node (node (lf 12147990681) (lf 927837185984806947) (lf 12147990681) (lf 12147990681)) (node (lf 12416639145) (lf 8855337970971087274030) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 84671790792716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093889002893308837950)) (node (node (lf 34636696870927) (lf 6198808649475800924176) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 9150512912042392404040) (lf 12819226783) (lf 12819226783)) (node (lf 9445732885817342951584) (lf 9002758790178584969242) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326245)) (node (node (lf 128104447402149) (lf 9150404801462079504412) (lf 128104447402149) (lf 128104447402149)) (node (lf 119860459299010) (lf 1107974028415385612) (lf 119860459299010) (lf 119860459299010)) (node (lf 17114456239) (lf 137450094542886) (lf 17114456239) (lf 17114456239)) (lf 3375457))) (node (node (node (lf 80999653353768227677749252) (lf 711652308504789016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716797751741530148) (lf 7600896320263237877800) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16577650899) (lf 13288128545) (lf 16577650899) (lf 16577650899)) (lf 136905775456441)) (node (node (lf 12282175623) (lf 963872580610506787) (lf 12282175623) (lf 12282175623)) (node (lf 12685107355) (lf 8043618185729653817398) (lf 12685107355) (lf 12685107355)) (node (lf 16980353243) (lf 135249326424076) (lf 16980353243) (lf 16980353243)) (lf 3219847)) (node (node (lf 1319071) (lf 7600959357463881646096) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 9298122895628379537484) (lf 1515697) (lf 1515697)) (node (lf 16577798375) (lf 9224263834251578359834) (lf 16577798375) (lf 16577798375)) (lf 3277107)) (node (node (lf 11068316686594672459788) (lf 8043708243428550230044) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448523) (lf 1098966829294845966) (lf 14027448523) (lf 14027448523)) (node (lf 16577880275) (lf 8560199075189475590194) (lf 16577880275) (lf 16577880275)) (lf 3178861))) (node (node (node (lf 43432789811215) (lf 783713199668355102) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 9150512894450206359592) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 1157552660871446598) (lf 14564384969) (lf 14564384969)) (lf 67627146502203)) (node (node (lf 1269787) (lf 1144026463994478659) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 9298276005921082507318) (lf 4094074909) (lf 4094074909)) (node (lf 8523604047) (lf 97866064740366) (lf 8523604047) (lf 8523604047)) (lf 3293449)) (node (node (lf 125905424130181) (lf 7527172385566955733016) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027664488512367419458) (lf 9150666042126304673878) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 132506789404873) (lf 9224119724561060380708) (lf 132506789404873) (lf 132506789404873)) (lf 3506497)) (node (node (lf 1450159) (lf 7527046288075924013086) (lf 1450159) (lf 1450159)) (node (lf 5436448841) (lf 945844442769276954) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028053) (lf 135254024044626) (lf 139104933028053) (lf 139104933028053)) (lf 3342711))))) (node (node (node (node (node (lf 548875) (lf 3473785) (lf 548875) (lf 548875)) (node (lf 1564847) (lf 6862999530218191224862) (lf 1564847) (lf 1564847)) (node (lf 16174948559) (lf 1157562553523453978) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461525) (lf 135256305746036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961448981879765196810) (lf 900827138461597726) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11437512784544570728498) (lf 8855419032465845207080) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564368537) (lf 1157540566511796298) (lf 14564368537) (lf 14564368537)) (lf 140204578660539)) (node (node (lf 50031738724379) (lf 1117005965339246659) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 8855337977568157040698) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 127552879132686) (lf 17114587355) (lf 17114587355)) (lf 3326223)) (node (node (lf 1026919682362613892) (lf 6198817663272125448220) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 113812943986823) (lf 9298276025712291807322) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803241) (lf 9076599815166644076580) (lf 136905372803241) (lf 136905372803241)) (lf 3260743))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 7600959365160463040542) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739748034) (lf 1125990077601628196) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1684412239320891446) (lf 9076843034835289964626) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 26939175854093) (lf 918828887084204067) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655861) (lf 9298077842039919706156) (lf 3825655861) (lf 3825655861)) (node (lf 121510733373595) (lf 1157562558757945448) (lf 121510733373595) (lf 121510733373595)) (lf 1153060609606975676)) (node (node (lf 51129237069837) (lf 1135039060579942512) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341879) (lf 9371927876426256826426) (lf 8523341879) (lf 8523341879)) (node (lf 2105567) (lf 7305649328194964455450) (lf 2105567) (lf 2105567)) (lf 3473693)) (node (node (lf 1035927981531652230) (lf 8043537106642709839900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127557845983430) (lf 747686058225090572) (lf 127557845983430) (lf 127557845983430)) (node (lf 1639378441600843852) (lf 9003056033251550101540) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3227987))) (node (node (node (lf 1812045835) (lf 927820693310300176) (lf 1812045835) (lf 1812045835)) (node (lf 1089973376620331187) (lf 9372062969021915398174) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 65426781003847) (lf 11946696754) (lf 65426781003847) (lf 65426781003847)) (lf 2039929)) (node (node (lf 12147990661) (lf 1080959575597277230) (lf 12147990661) (lf 12147990661)) (node (lf 16711622837) (lf 9371909855430677545006) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 91268860657676) (lf 6241869909) (lf 6241869909)) (lf 2105473)) (node (node (lf 10551960982613844549646) (lf 7379409277394614468624) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1056831) (lf 9298122893429356281928) (lf 1056831) (lf 1056831)) (node (lf 1990885) (lf 7748434236359582302234) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 1044931881915957412) (lf 7896044218846057807900) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 121509793849485) (lf 747686058359308302) (lf 121509793849485) (lf 121509793849485)) (node (lf 139653413453998) (lf 9224317884044176670758) (lf 139653413453998) (lf 139653413453998)) (lf 3539297))) (node (node (node (lf 112711552835717) (lf 711654507528044572) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996995749) (lf 9371783751342576058408) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973401685) (lf 14094180434) (lf 5973401685) (lf 5973401685)) (lf 9445854496202495295672)) (node (node (lf 14429905055) (lf 981894683016511560) (lf 14429905055) (lf 14429905055)) (node (lf 12550824091) (lf 9150485880549023481910) (lf 12550824091) (lf 12550824091)) (node (lf 16980353229) (lf 84671925010446) (lf 16980353229) (lf 16980353229)) (lf 3293443)) (node (node (lf 319523) (lf 9372026932528314974224) (lf 319523) (lf 319523)) (node (lf 2105505) (lf 9372026965513663807564) (lf 2105505) (lf 2105505)) (node (lf 1892519) (lf 9224416956638909235226) (lf 1892519) (lf 1892519)) (lf 3359031)) (node (node (lf 12684992653) (lf 9150566931048665137180) (lf 12684992653) (lf 12684992653)) (node (lf 13893197967) (lf 738678859909857306) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 127556637229126) (lf 2007157) (lf 2007157)) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 3288719405) (lf 9150404802561591132190) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 11006148641) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 8560199086184591867974) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96216999387271) (lf 963857187447791646) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639143) (lf 9150666016837537234984) (lf 12416639143) (lf 12416639143)) (node (lf 67626206978131) (lf 1098989370558283850) (lf 67626206978131) (lf 67626206978131)) (lf 1144052860663316666)) (node (node (lf 10404369013426366930954) (lf 1135024762163740707) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058221) (lf 9298077849736501100602) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 7453376396575170412558) (lf 14967038111) (lf 14967038111)) (lf 3490065)) (node (node (lf 10846928735012546469922) (lf 6715326497336932417564) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7896134315035445444742) (lf 9372063014101892137072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063144) (lf 115459727441956) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424585))) (node (node (node (lf 2751602693) (lf 3506559) (lf 2751602693) (lf 2751602693)) (node (lf 11879653521) (lf 8855355976573503766558) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 17248337958) (lf 1744981) (lf 1744981)) (lf 140204444672183)) (node (node (lf 82209907429036952849072140) (lf 1080958476085461027) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639465) (lf 9372026947921477763116) (lf 3825639465) (lf 3825639465)) (node (lf 122610245001371) (lf 6051171644292049518604) (lf 122610245001371) (lf 122610245001371)) (lf 2089087)) (node (node (lf 10537361549) (lf 1135043453861691459) (lf 10537361549) (lf 10537361549)) (node (lf 12819325111) (lf 9372062984415078187066) (lf 12819325111) (lf 12819325111)) (node (lf 2105565) (lf 9002749782979330211866) (lf 2105565) (lf 2105565)) (lf 3490079)) (node (node (lf 57727112241189) (lf 6715398554930970476572) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979639883) (lf 17248124940) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114734823) (lf 9076599816266155704358) (lf 17114734823) (lf 17114734823)) (lf 3391829))) (node (node (node (lf 5033385995) (lf 981863889644052496) (lf 5033385995) (lf 5033385995)) (node (lf 1482805) (lf 8855220874082240544808) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 909824992068845618) (lf 14564384979) (lf 14564384979)) (lf 113643749955258445950812216)) (node (node (lf 116558702772356) (lf 1144009971319988270) (lf 116558702772356) (lf 116558702772356)) (node (lf 67624059232307) (lf 9372080992216517935150) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241820749) (lf 9224119711366920847372) (lf 6241820749) (lf 6241820749)) (lf 1056881)) (node (node (lf 12819095695) (lf 8043537100045640073232) (lf 12819095695) (lf 12819095695)) (node (lf 1564849) (lf 9298239987019668127816) (lf 1564849) (lf 1564849)) (node (lf 1990851) (lf 115459056353306) (lf 1990851) (lf 1990851)) (lf 3408175)) (node (node (lf 12550791341) (lf 9297996768450533867548) (lf 12550791341) (lf 12550791341)) (node (lf 990906280989769868) (lf 9529729038) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175145137) (lf 115460666966066) (lf 16175145137) (lf 16175145137)) (lf 3260771))) (node (node (node (lf 918828891648401540) (lf 900827138327379996) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443154611) (lf 8043681228427855724584) (lf 16443154611) (lf 16443154611)) (node (lf 5973385289) (lf 17248977012) (lf 5973385289) (lf 5973385289)) (lf 69827377979451)) (node (node (lf 117659959279768) (lf 1144024264971190339) (lf 117659959279768) (lf 117659959279768)) (node (lf 9224227824150620029082) (lf 9150512902146787754038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 7453223274187839537166) (lf 6376087639) (lf 6376087639)) (lf 3416479)) (node (node (lf 10773132750418941878306) (lf 6862891440528599253016) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 614467) (lf 9150666037728258162766) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 91270471270436) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 11142112670088899641358) (lf 9372026939125384740892) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972559) (lf 1157522971104264218) (lf 14966972559) (lf 14966972559)) (node (lf 68727329169461) (lf 115462277578826) (lf 68727329169461) (lf 68727329169461)) (lf 3539313)))) (node (node (node (node (lf 303109) (lf 3309947) (lf 303109) (lf 303109)) (node (lf 3288702993) (lf 7600896314765679738910) (lf 3288702993) (lf 3288702993)) (node (lf 12470404365078758056002) (lf 891802896977936420) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9298262528114529304756) (lf 9224480031222948347974) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113811198697607) (lf 1116979577060089886) (lf 113811198697607) (lf 113811198697607)) (node (lf 12282388647) (lf 9372062974519473537064) (lf 12282388647) (lf 12282388647)) (node (lf 67626072694859) (lf 1126010968322555978) (lf 67626072694859) (lf 67626072694859)) (lf 8389615733)) (node (node (lf 120409073885339) (lf 1117012562409111587) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091053) (lf 8043735281518988918842) (lf 16980091053) (lf 16980091053)) (node (lf 778329) (lf 9076707889463073259534) (lf 778329) (lf 778329)) (lf 3490073)) (node (node (lf 100617059377319) (lf 7822131141761518780444) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 141303753916449) (lf 1646665) (lf 1646665)) (node (lf 1007723) (lf 137449960325156) (lf 1007723) (lf 1007723)) (lf 3244363))) (node (node (node (lf 4899151889) (lf 711647908310794256) (lf 4899151889) (lf 4899151889)) (node (lf 32439284441139) (lf 8043735266125826129950) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368595) (lf 1157536166049300518) (lf 14564368595) (lf 14564368595)) (lf 140204310192311)) (node (node (lf 936845490254913678) (lf 1144008871808360492) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8120639529) (lf 9150404811357684154414) (lf 8120639529) (lf 8120639529)) (node (lf 138003407790235) (lf 6051225687487578062860) (lf 138003407790235) (lf 138003407790235)) (lf 14093889002893577470014)) (node (node (lf 14832345229) (lf 6715299469142098378768) (lf 14832345229) (lf 14832345229)) (node (lf 12819292335) (lf 9371864833728054919240) (lf 12819292335) (lf 12819292335)) (node (lf 1777825) (lf 7305658335394219212826) (lf 1777825) (lf 1777825)) (lf 3227941)) (node (node (lf 89464347826477860678582308) (lf 8043591149838238384156) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 99740291233317385788735498) (lf 1157540562351046668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114652879) (lf 127554489745446) (lf 17114652879) (lf 17114652879)) (lf 3473751))) (node (node (node (lf 42333143965709) (lf 1134986279256350736) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 9150404808059149271080) (lf 64324987412517) (lf 64324987412517)) (node (lf 14967038163) (lf 1157559256599134258) (lf 14967038163) (lf 14967038163)) (lf 136905775554777)) (node (node (lf 10671562887) (lf 981884780365135907) (lf 10671562887) (lf 10671562887)) (node (lf 11584834534455804051482) (lf 9371864822732938641460) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8389369885) (lf 111060070252556) (lf 8389369885) (lf 8389369885)) (lf 2105585)) (node (node (lf 270365) (lf 9371765723749927010320) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 9372081006510169096264) (lf 1548465) (lf 1548465)) (node (lf 16443547813) (lf 137449289236506) (lf 16443547813) (lf 16443547813)) (lf 3162419)) (node (node (lf 1523886) (lf 8043681221830785957916) (lf 1523886) (lf 1523886)) (node (lf 43435743043599) (lf 909815644944941070) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 137450899849266) (lf 16443662547) (lf 16443662547)) (lf 3211625))) (node (node (node (lf 25839664226315) (lf 981891931620196380) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702859460773) (lf 9298077839840896450600) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973286937) (lf 17249026170) (lf 5973286937) (lf 5973286937)) (lf 69827243630683)) (node (node (lf 1261056277933719577) (lf 1135019264605519907) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4094124061) (lf 9298140897932261146678) (lf 4094124061) (lf 4094124061)) (node (lf 6376054863) (lf 7748380186566983991310) (lf 6376054863) (lf 6376054863)) (lf 3547567)) (node (node (lf 99517413531813) (lf 8043537104443686584344) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 9150566962934502342742) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 8560036937906308562980) (lf 66527500509225) (lf 66527500509225)) (lf 3408193)) (node (node (lf 1360121175480778766) (lf 8043537107742221467678) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 5436465225) (lf 1157533966220705818) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576213) (lf 137452510462026) (lf 139104664576213) (lf 139104664576213)) (lf 3252619)))) (node (node (node (node (lf 1351813) (lf 3473789) (lf 1351813) (lf 1351813)) (node (lf 7583703057) (lf 8855274911780210950174) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 945846092506480676) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511223) (lf 9076843030437243453514) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927837190414786694) (lf 1080956277062393896) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16577454263) (lf 7527172396562072010796) (lf 16577454263) (lf 16577454263)) (node (lf 121510733439179) (lf 1157562557281550418) (lf 121510733439179) (lf 121510733439179)) (lf 8389566557)) (node (node (lf 981886983952629915) (lf 1117024657037197379) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341791) (lf 9371909862027747311674) (lf 4228341791) (lf 4228341791)) (node (lf 106390194915959185433296928) (lf 9224317870850037137422) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3277083)) (node (node (lf 819750800968704134) (lf 9150296715071022415900) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107668906183) (lf 725164211797442572) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389533773) (lf 8560235096289913225252) (lf 8389533773) (lf 8389533773)) (lf 3440975))) (node (node (node (lf 1188989885655154692) (lf 783705504496336912) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 102816619602099) (lf 9298140884738121613342) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443449557) (lf 1157559255793827878) (lf 16443449557) (lf 16443449557)) (lf 9372063017957968232630)) (node (node (lf 14295474329) (lf 927837185984978990) (lf 14295474329) (lf 14295474329)) (node (lf 12416639129) (lf 9150485876150976970798) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 7748326142271943819276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17114816759)) (node (node (lf 52228882915343) (lf 6862891436130552741904) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 9298086864632337252424) (lf 17114325167) (lf 17114325167)) (node (lf 876611) (lf 9076545766473557393434) (lf 876611) (lf 876611)) (lf 3162407)) (node (node (lf 128104984289445) (lf 9371765730346996776988) (lf 128104984289445) (lf 128104984289445)) (node (lf 119860593516738) (lf 1125988426924900364) (lf 119860593516738) (lf 119860593516738)) (node (lf 139654084739278) (lf 7748542329347709157414) (lf 139654084739278) (lf 139654084739278)) (lf 3408225))) (node (node (node (lf 95117487743109) (lf 756688304778575896) (lf 95117487743109) (lf 95117487743109)) (node (lf 11363716799950966136868) (lf 8043618178033072422952) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804653068487) (lf 13288874054) (lf 135804653068487) (lf 135804653068487)) (lf 9445854497302812360920)) (node (node (lf 14429659271) (lf 981886979388424227) (lf 14429659271) (lf 14429659271)) (node (lf 16845873339) (lf 9150422830154240180278) (lf 16845873339) (lf 16845873339)) (node (lf 14832853149) (lf 137448349712396) (lf 14832853149) (lf 14832853149)) (lf 3227907)) (node (node (lf 1319069) (lf 7896107262643771342864) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 8855419052257054507084) (lf 1515681) (lf 1515681)) (node (lf 15638257863) (lf 8560235090792355086362) (lf 15638257863) (lf 15638257863)) (lf 3309875)) (node (node (lf 11879686309) (lf 8043735265026314502172) (lf 11879686309) (lf 11879686309)) (node (lf 114912858267791) (lf 1157559254183215118) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 9224281861844227407922) (lf 16577880243) (lf 16577880243)) (lf 3244397))) (node (node (node (lf 43433863553039) (lf 783713201077731358) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796967) (lf 9298086847040151207976) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 1157559257941311558) (lf 16711885015) (lf 16711885015)) (lf 13946306041455445884986)) (node (node (lf 32437673631771) (lf 1144026468625399884) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 9372062982216054931510) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 7748434229762512535566) (lf 6375989279) (lf 6375989279)) (lf 3326217)) (node (node (lf 125906229502117) (lf 9371864807339775852568) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468216364308684866) (lf 9372026971011221946454) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 128108608430249) (lf 97867541135396) (lf 128108608430249) (lf 128108608430249)) (lf 3522881)) (node (node (lf 12819226791) (lf 8043555122140730982430) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 1157540563290570778) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 137453047332946) (lf 139104933028021) (lf 139104933028021)) (lf 3375481))))) (node (node (node (node (node (lf 1161964990027087876) (lf 3506553) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 1433743) (lf 8043591150937750011934) (lf 1433743) (lf 1433743)) (node (lf 14027448465) (lf 747687700647411745) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461493) (lf 137455329034356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9961593097067841052682) (lf 927828389891694622) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 101717107957927) (lf 9150566937645734903848) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564270233) (lf 1044946171204288545) (lf 14564270233) (lf 14564270233)) (lf 138005018534075)) (node (node (lf 50029859659787) (lf 1144027563506122819) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107373) (lf 9150485882748046737466) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 134149948997646) (lf 14967070879) (lf 14967070879)) (lf 3375377)) (node (node (lf 1026919682631049348) (lf 6346391615862070296604) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127008023109831) (lf 9372063002007264231514) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789159081) (lf 9224173767756588924964) (lf 132506789159081) (lf 132506789159081)) (lf 3293511))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 11879686313) (lf 7896107270340352737310) (lf 11879686313) (lf 11879686313)) (node (lf 1089988771796639938) (lf 1157562554194542628) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 1684415537855774774)) (node (node (lf 3288473615) (lf 918828887084392492) (lf 3288473615) (lf 3288473615)) (node (lf 3825655849) (lf 9371864818334892130348) (lf 3825655849) (lf 3825655849)) (node (lf 122610245066955) (lf 1157560360539963508) (lf 122610245066955) (lf 122610245066955)) (lf 9445872513900345000124)) (node (node (lf 10478020867438799962124) (lf 1144046255204073539) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228243487) (lf 9150666026733141884986) (lf 4228243487) (lf 4228243487)) (node (lf 1826977) (lf 7453223280784909303834) (lf 1826977) (lf 1826977)) (lf 3490077)) (node (node (lf 1384489) (lf 7379472334386467536924) (lf 1384489) (lf 1384489)) (node (lf 1044953874766045382) (lf 747674512614801420) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1639378441600843820) (lf 9224416962136467374116) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3277139))) (node (node (node (lf 5033271307) (lf 927820693310562320) (lf 5033271307) (lf 5033271307)) (node (lf 133053122248883) (lf 7379472340983537303592) (lf 133053122248883) (lf 133053122248883)) (node (lf 12617996333166656897094) (lf 17248436274) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 66528440393833)) (node (node (lf 14295474309) (lf 1116988373153112110) (lf 14295474309) (lf 14295474309)) (node (lf 12416524441) (lf 9150666020136072118318) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 7453232280287582666764) (lf 6241869901) (lf 6241869901)) (lf 1056895)) (node (node (lf 10671579279) (lf 7600770206279531741200) (lf 10671579279) (lf 10671579279)) (node (lf 96718788214909369626001440) (lf 9371909869724328706120) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1876163) (lf 9224173762259030786074) (lf 1876163) (lf 1876163)) (lf 3424553)) (node (node (lf 1044936279962468516) (lf 8043618171436002656284) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 120960239378634) (lf 747675612126429198) (lf 120960239378634) (lf 120960239378634)) (node (lf 1974385) (lf 9224471006431507546150) (lf 1974385) (lf 1974385)) (lf 3162467))) (node (node (node (lf 112711552966797) (lf 878288799225069596) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058227) (lf 7527172394363048755240) (lf 12685058227) (lf 12685058227)) (node (lf 5973401673) (lf 17248698450) (lf 5973401673) (lf 5973401673)) (lf 2056315)) (node (node (lf 14429905031) (lf 1080973869248479299) (lf 14429905031) (lf 14429905031)) (node (lf 16845856947) (lf 9371846809433940754486) (lf 16845856947) (lf 16845856947)) (node (lf 14832738461) (lf 7748326143371455447054) (lf 14832738461) (lf 14832738461)) (lf 3318163)) (node (node (lf 417827) (lf 9372062961325334003728) (lf 417827) (lf 417827)) (node (lf 9445588753034933305504) (lf 9298276018015710412876) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577781959) (lf 9076897047244492931098) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 103915460010125) (lf 9298140883638609985564) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1157515274522755098) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867093) (lf 134153707094086) (lf 68727597867093) (lf 68727597867093)) (lf 3457393)))) (node (node (node (node (lf 13020217476) (lf 3219847) (lf 13020217476) (lf 13020217476)) (node (lf 3288719401) (lf 9371765731446508404766) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 11007172644) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618513076) (lf 9076707920249398837318) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113809185431687) (lf 981871586225446942) (lf 113809185431687) (lf 113809185431687)) (node (lf 16577405111) (lf 9298239969427482083368) (lf 16577405111) (lf 16577405111)) (node (lf 67626206978075) (lf 1157559258209747018) (lf 67626206978075) (lf 67626206978075)) (lf 1135045111048782010)) (node (node (lf 10404369013426501148682) (lf 1135024762163740739) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685058205) (lf 9371864826031473524794) (lf 12685058205) (lf 12685058205)) (node (lf 17114587343) (lf 7748524301755060109326) (lf 17114587343) (lf 17114587343)) (lf 3522833)) (node (node (lf 1324083581899038754) (lf 6862900449926877265948) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 8486430125394151096454) (lf 9372081028500401651824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 127554355527716) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457353))) (node (node (node (lf 2751668229) (lf 3539327) (lf 2751668229) (lf 2751668229)) (node (lf 16174686377) (lf 9298077834343338311710) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230546) (lf 891803996489564198) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 136905775308983)) (node (node (lf 114910844559501) (lf 1080958476085649452) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825639449) (lf 9298276000423524368428) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 78074720927756) (lf 138003407855819) (lf 138003407855819)) (lf 69827243728991)) (node (node (lf 12684861595) (lf 1144052852273938467) (lf 12684861595) (lf 12684861595)) (node (lf 12819325103) (lf 9372080998813587701818) (lf 12819325103) (lf 12819325103)) (node (lf 1810593) (lf 9076536759274302636058) (lf 1810593) (lf 1810593)) (lf 3522847)) (node (node (lf 57727649128487) (lf 6862972507520915324956) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385855918146) (lf 891801246301208588) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 17114734799) (lf 108862791794726) (lf 17114734799) (lf 17114734799)) (lf 3473749))) (node (node (node (lf 1155085) (lf 981863889644314640) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 9150368779262130241576) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384967) (lf 1157536166854606898) (lf 14564384967) (lf 14564384967)) (lf 113643749955258445145505848)) (node (node (lf 116560313417880) (lf 963869282075574307) (lf 116560313417880) (lf 116560313417880)) (node (lf 67624059232283) (lf 9371765743541136310324) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369941) (lf 97865930522636) (lf 8389369941) (lf 8389369941)) (lf 2105599)) (node (node (lf 8191210140627843104910) (lf 9150341744470226436112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 9372026963314640552008) (lf 1564833) (lf 1564833)) (node (lf 133056343867586) (lf 127553684439066) (lf 133056343867586) (lf 133056343867586)) (lf 3440943)) (node (node (lf 12483674284) (lf 9371783744745506291740) (lf 12483674284) (lf 12483674284)) (node (lf 120960038027404) (lf 10805690382) (lf 120960038027404) (lf 120960038027404)) (node (lf 1153054011328954544) (lf 127555295051826) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3309923))) (node (node (node (lf 918828892453732493) (lf 918820090991108124) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622757) (lf 9150485872852442087464) (lf 12416622757) (lf 12416622757)) (node (lf 8120901717) (lf 16510099574) (lf 8120901717) (lf 8120901717)) (lf 68727732002907)) (node (node (lf 117659959230598) (lf 981896874993221667) (lf 117659959230598) (lf 117659959230598)) (node (lf 1548349) (lf 9371900852629469298742) (lf 1548349) (lf 1548349)) (node (lf 6376087631) (lf 7748371179367729233934) (lf 6376087631) (lf 6376087631)) (lf 3449251)) (node (node (lf 10773096719422698307588) (lf 8043483061248158040088) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 680003) (lf 9372026966613175435342) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 7305658340891777351716) (lf 66528037642313) (lf 66528037642313)) (lf 3391803)) (node (node (lf 1360121175547961382) (lf 9372062967922403770396) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 8191291231262545068174) (lf 10805788698) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407239156768852) (lf 127556905664586) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3178869)))) (node (node (node (node (lf 2483134469) (lf 3342715) (lf 2483134469) (lf 2483134469)) (node (lf 7583703085) (lf 7822257243650597011486) (lf 7583703085) (lf 7583703085)) (node (lf 1522263958689046594) (lf 1157533966891794468) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9298276040562678857908) (lf 8560235117180634153034) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 113811198828687) (lf 900812289283219496) (lf 113811198828687) (lf 113811198828687)) (node (lf 135801968418983) (lf 9372080988917983051816) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033349713947) (lf 1157562556744679498) (lf 50033349713947) (lf 50033349713947)) (lf 68727732084797)) (node (node (lf 120409073901723) (lf 1135026961187029027) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 8043744288718243676218) (lf 16980091037) (lf 16980091037)) (node (lf 778321) (lf 9224281842053018107918) (lf 778321) (lf 778321)) (lf 3522841)) (node (node (lf 96218610196615) (lf 7895918118056491204636) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 137449759055994) (lf 57729796874311) (lf 57729796874311)) (node (lf 876619) (lf 7748542328248197529636) (lf 876619) (lf 876619)) (lf 3293515))) (node (node (node (lf 4899282961) (lf 711647910458277904) (lf 4899282961) (lf 4899282961)) (node (lf 1378131176279400482) (lf 8043744273325080887326) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 134705007206611) (lf 945847192018108454) (lf 134705007206611) (lf 134705007206611)) (lf 135805189939383)) (node (node (lf 936845490254913676) (lf 819750794189783086) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8120639513) (lf 8043618181331607306286) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675210) (lf 6125012663782550487052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457138711704186634616894)) (node (node (lf 8117414157133615939724) (lf 7379382255796850196496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 7896134315027861192776) (lf 12819292319) (lf 12819292319)) (node (lf 2105553) (lf 7453232287984164061210) (lf 2105553) (lf 2105553)) (lf 3260709)) (node (node (lf 97318121824421) (lf 6863008536317934354460) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 1157552656979132428) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114652847) (lf 134151559610406) (lf 17114652847) (lf 17114652847)) (lf 3539287))) (node (node (node (lf 42334217707533) (lf 1134986279256612880) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363464596172608782372) (lf 9371765736944066543656) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804116164807) (lf 1157560356110778418) (lf 135804116164807) (lf 135804116164807)) (lf 136905775554745)) (node (node (lf 12282224793) (lf 1135007169977540662) (lf 12282224793) (lf 12282224793)) (node (lf 11585104751533025091634) (lf 8855419039062914973748) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853205) (lf 115458116829196) (lf 14832853205) (lf 14832853205)) (lf 3162371)) (node (node (lf 270361) (lf 8043618164838932889616) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 9371900864724097204300) (lf 1548449) (lf 1548449)) (node (lf 134155989721252) (lf 8560181047596826542106) (lf 134155989721252) (lf 134155989721252)) (lf 3195187)) (node (node (lf 1417261) (lf 8855355975473992138780) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720623686) (lf 945844441963970574) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16443662515) (lf 8560181060790966075442) (lf 16443662515) (lf 16443662515)) (lf 3309929))) (node (node (node (lf 43431850270731) (lf 1134992876326117404) (lf 43431850270731) (lf 43431850270731)) (node (lf 16443154597) (lf 9371864816135868874792) (lf 16443154597) (lf 16443154597)) (node (lf 8120901657) (lf 1157536168196784198) (lf 8120901657) (lf 8120901657)) (lf 69827243630651)) (node (node (lf 1515673) (lf 1135019264605519939) (lf 1515673) (lf 1515673)) (node (lf 8389107771) (lf 9150666024534118629430) (lf 8389107771) (lf 8389107771)) (node (lf 8523604055) (lf 9076545759876487626766) (lf 8523604055) (lf 8523604055)) (lf 3178761)) (node (node (lf 95119098552453) (lf 9371765728147973521432) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 9298140915524447191126) (lf 1630279) (lf 1630279)) (node (lf 1621357445551554600) (lf 9002758795676143108132) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3440961)) (node (node (lf 11879702695) (lf 9150341752166807830558) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 909815645750247450) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576181) (lf 127557442535506) (lf 139104664576181) (lf 139104664576181)) (lf 3277175)))) (node (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 11879702701) (lf 9150422816960100646942) (lf 11879702701) (lf 11879702701)) (node (lf 133605092925651) (lf 1157540563961659428) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528440148023) (lf 9076897073632771997770) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837191354318991) (lf 1116985074618228776) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577388711) (lf 8043699245025388494892) (lf 16577388711) (lf 16577388711)) (node (lf 138003542139091) (lf 1157559260223012968) (lf 138003542139091) (lf 138003542139091)) (lf 8389566525)) (node (node (lf 119859250954395) (lf 1117024662070427760) (lf 119859250954395) (lf 119859250954395)) (node (lf 8523341883) (lf 8855419042361449857082) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 6125057707475405668378) (lf 1827037) (lf 1827037)) (lf 3293467)) (node (node (lf 1035927981531660455) (lf 9297870667660967264284) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1044953874766045382) (lf 1157509776025010188) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8389533741) (lf 9002956954059747770404) (lf 8389533741) (lf 8389533741)) (lf 3457359))) (node (node (node (lf 1188989886728896516) (lf 819734301515366416) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 133603213615283) (lf 9371927861033094037534) (lf 133603213615283) (lf 133603213615283)) (node (lf 1098999269854716114) (lf 1157560355305472038) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9150697582724241866934)) (node (node (lf 12147957893) (lf 963865983540813870) (lf 12147957893) (lf 12147957893)) (node (lf 16711622839) (lf 9371864819434403758126) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 9224065668171392303116) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 17114783967)) (node (node (lf 52231030431771) (lf 7379400270195359711248) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 8043744296414825070664) (lf 17114325151) (lf 17114325151)) (node (lf 876579) (lf 9224119719063502241818) (lf 876579) (lf 876579)) (lf 3211559)) (node (node (lf 128105521160357) (lf 7379535384781250838556) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 1157562552583929868) (lf 1679437) (lf 1679437)) (node (lf 139654084739246) (lf 9002920926362240368678) (lf 139654084739246) (lf 139654084739246)) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 927825091357073432) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973740197) (lf 8855274917277769089064) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650887) (lf 13288611910) (lf 16577650887) (lf 16577650887)) (lf 9445854497302812360888)) (node (node (lf 14429905049) (lf 981891933633462330) (lf 14429905049) (lf 14429905049)) (node (lf 12819325107) (lf 9297996782744185028662) (lf 12819325107) (lf 12819325107)) (node (lf 14832804045) (lf 9002902897670079692812) (lf 14832804045) (lf 14832804045)) (lf 3252619)) (node (node (lf 1319065) (lf 9150485859658302554128) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 9298140910026889052236) (lf 2105529) (lf 2105529)) (node (lf 15638257831) (lf 9002956948562189631514) (lf 15638257831) (lf 15638257831)) (lf 3326259)) (node (node (lf 11879686285) (lf 8043744272225569259548) (lf 11879686285) (lf 11879686285)) (node (lf 13893198023) (lf 1107974028549603342) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 8560235103986494619698) (lf 16846315731) (lf 16846315731)) (lf 3260781))) (node (node (node (lf 25840603750411) (lf 837756396606275614) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633258023) (lf 8043744278822639026216) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384921) (lf 1157560357452955718) (lf 14564384921) (lf 14564384921)) (lf 13946297033705294348346)) (node (node (lf 50029859676187) (lf 963883575726948419) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 9372080996614564446262) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 108861181181966) (lf 8523603999) (lf 8523603999)) (lf 3326221)) (node (node (lf 810742502202318980) (lf 8855419023669752184856) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1468220762355195970) (lf 9298276023513268551766) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136904835899561) (lf 7453286336677250744356) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)) (node (node (lf 11745419407) (lf 6862972508620426952734) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 1157552657918656538) (lf 7583965201) (lf 7583965201)) (node (lf 136905641205973) (lf 134155988795496) (lf 136905641205973) (lf 136905641205973)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p28103 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c2637a87c49e0f1bbc4004f058a3a1c8c40d87bc8e93206c3a44ef586323bd2781c15d09ce019c09b47ad90361eb23e0c6f30f821472780c52107dd3bfe2aa81869dfb1dcc77dc8251045368e6d184971b353bd617882a5046a0d1c77a82569df3072401483a69def0d1c77ac76110361dd276bc0291dad1c6e3fa871a9de700a41d04ef183fa0752777c5e104953bb60ba81e89dd716243324ee9865a0752613cc25184e0d9a3b1c8030ec53b9e2ec854e9dcb174c2a74ee382ea0c3413c4ee18abe153a76fc30d044e0d9a76ec4e50d553b6e014800e9db309bc0dc81849daf15ac0d24ed584d20922769c26901953b462f0854e9d9f3a7c3d24ecd86063af2765c5610a9d1c0e3fa87029d930dcc1de4ec784d2091a762c6bd0ac2190a3b6c8250ed93b0e17381d487170dc41c54ec18d8e13ec35d4ebf8d8e1aea75ec6c909aa0d1c09587751d77206c3914eb98d9a17241a387e70fd21de2759c7f510213a960f180689d4315542a747b3904a1eca3cdc8250f351f6e40687da9cef3a040c74b898f921502566c6d50da21b3c5668ac90b3a2afa52fc4991d4d19ee29b836506c6018c059466f8da21b3c33786710cee19ec5c44a598daa1b4c5308a590ade297a597c5db1ced19be36886cf1d422c943378b2e9d4319d43348b22846f1b443678e97046d3a46758837c9d1f1ee43c346dd8dba001a375c74508361bac3d54e7b8e621cf25bdc6d50da62dea373c0070dcb1b9c3724e738dd61d12649c74507021b6e3758788846f059436a86d30da21b3c2968525046e17642b086890d1639dc2de86390c76122c16584b907a6110413d83df192608ec73f875718f21b6c1b587830701324e6288c4b17c30dbc752423783121b5436886cf0a5a14941b2835f06a20a8411b85430a8a16f42df86890d1607ac1658207029e31c47348eb30e3212e2380c80f0e011c6629b8525095e0fbc36fc4590833009c078423783120d441af82a102ca1b5436886cf188e1b7c2de85c30a92158c2ac81eb0d121a2c24582cb040e08dc1b5879504fe300c5f08ca1009239c464984af193606c40c7873f0db61b6438c87570f46001c086823908320044091824d085a034a738c36b07aa3a823cac1651ce6064a11bc48b02ca08dc63f84af04fe31dc71685971cb11b7e623818906a20d7c15081650daa1b4436783d31ce21a3434482cb0a92174c2ef85bf03d607341038e7b1cd2326c6018c7f17c2329c1b783df0092324c24b8597076a1e5436f86dd0eb2001c11c8e5d002209340c38c229cd3059413f8e691cc539ee75b8e9104fe398c73d8e8e9d230dac6018be1194e01246508ead06d605943c187870db61b9c36c87570e86001c72e818f00223a446114eb786d6059436a86d30b1616341ca81a706fa3ad60c78eb18f0e1ee43a14e7187a6311c0c4835106be0a842458e71095e0f7c11b8c7106d6059436a86d10d9e09fc74786db0eae08ec165868b0a9216fc0f581930e861b9c3c383811d5311146334e8f86d6059436a86d30e7e1e0c0c8838106fa069c222839515ee164c64c423782ca1b543698c7918fe09fc11b8e631d1e1d5c63d86db0ab2163439f81a7032108de0b286d10d9e0b2c34585d303aa31f40f5823703261b8c3a04e8f84fe059473187570db61cfc7474e7189160f4c623818906a20d7c15086d10d9e14dc296852509720dd42ef868b0596153c2b1855907de38b47388c7f17ea31dc0268e630eb21b7c3ca8ea89ce33ac46018bff04fe3ab40b28e710f053ac62458eb5192632840268eb09d6b0594731827f0eae1d6436d86df0e7e1e0c38d819107020df42208af71912013400f810f027203c257bc6d50da615cc2ba8af69d670f4c24584af07be31446258ea786de3a9a5bdc5730aea2dea758ceab0f263abe36d87831d5b0e641be4eab86da3aa62cb83b49d4f1114752c38108363a8e3c1880f0f453a862cb8e3a9d3f1fd43ca46d78dae001a74ec1e3030d398e0b28e629d37313c24b8bec9d33167c54c473b8dd61cea74bc5e11d2b0b9c3454e9386de1062720c0071c8205ca748c1a703053a3e0d881909d1b09fc745c4451cfd3a263dc87a89d0b3a142a04e878a821064742c7cd1d071f8c3d34e75803a061a3adc36b07320dfa11bc36f0da61b443ad87a7046e39d420c4e818a821cfc40787c89cff0dbc20d823b1cfb1ea43dc875c9cf7203c3ab4e7982ca09fc72cc5411cb208ea73bc6d30d9e116c31c4e758bd617b457d4e738e7e39c636d8757047539be00e80d29cdb150c36a86d30a6e14cc2ae83a10b2539ae00e800e9cd3064c733ce310ead399611b87570db61cfc0c84e6384fe08ea730c7cd0a81397e3aa8731901a1cc272ec2550471396e1b685971ca138ce71987949cb31f3472bc7e30eb5395600e81e8959718845654b718c42187c5b84e538da61b44135860e9c7738ec1da47978f721e5a60dcc1b035a3222609cc13035a31aa728ce3b0765393e011800e9c7738ec3ca4e4d876a0e0471e87929c971b4c36784570c7139261b685409c8f03040074e45803e003a721c26d0c1d3906398880d0dad38fe3e48e3d901e1e0a71dc6df1c731f2c2a04e3788b210aa71ac5a10b462e0a719c7f50f9538c6407873e9c5f1b5436782010b7d38b61b5836d18ed38ae0b281929c5315a431d4e2782ce08da20ac36f0829) (q (ReplayFast.packedGroup 6 0x240458a3100d625f2518c6cf0daa14dc1b28363016a023404785c292fb1b4436786d5171e0d8c1ac81e912cf168455848fd8012022c36a86d30d9e14dc299836506c60d7c47e80d3004a09dc0e08027003e0e8405a8f5312fa16745c648fd811623f44b346e38daa1b3c3714967804a002436a86d30da214dc299836506c6009c00f83a1016a259c2a88a9892cf14cc29b83a10da61b3c1af8eff12fa2d4c54a803712cd25f6299853707421b54367897d12aa2a4401b896492fb1b5436789638b3a2d3a47ec08b04ee182c061802511f925562b78c6a91fb1b5436985370a660d8c1af81c111fa39b41d448fd86be0d8c0e088f98b3a1d8636a86cf13022a4401c8b4e8dc716742d18aac81171b5436986cf11fa1b8c47c8acd0f9a022c2a8800f1cda14dc299836306be1d84035878f1de607023c7c5510daa1b4c3688f530b16032452b42598daa1b4c29b853306c60d7c0e083a10abe162a045c6cf159a23f40078aeb0daa1b3c5b286d116d6167c55387cd0116017c4b1815912aa08cc47c856d0da62da4362878f16ae11bc2f382590ca22b5440380bb0de625f44ecc71501e9022e56686e30d9e1b545b286d116d623f400787cd009e1b4c5b486c50a6e0d941b189d900d6055426a830302561c8c3b086ed14ee1dd410d80b5011a022c55f8a31064e0ad41a3478f91f215b436986cf16d21b445b586c5017a03244be8ad508ee09623b0c53706ca0d8c1af878f038109662f482fd04b219443b0881b0ffd2bae36986cf16d20adc155897d01b609724aac6cf0dc60d7c1ac827915aa1b4c4aa4ae78bae390a567c1ff03411c3e37a870e8f9b0d8c37186cf0da22dac36a8b6506b21f32566c6e30d9e1b445b586d516ca0d8c1ac80190f9b07a43e648f98dc61b4c3678b690daa2d945668a770ae2308447c835906c607a447e8019001e00940d58c3a959b1b8c1b1835f03951b8e36786d116d61b545b287cd03c61b8a54cc58b14af152430746e38dc61b4c3678b690daa2d942b88a770ade2cd42b685370a660d8c1af83a7039215ac71749778a6e14cc1b1835f1df123e636786d516ca1b443e68b6a91b3155413b8e748dc71b3c3688b6b0daa2d943718ad511b231ac3d386cf0dc62b542a986d30da22dac36a858d0a92156c47c835f06a209a4150825d12ee1a5461688fb8da21b3c13f88fb195525de36886cf18521a5462c88fb8d160bac11b48f998d61b542a986d30b1a1b3c47c86e315aa295c1348c5491f31b3c371827715a923660ba87cd8b3e2a9a3d3c5530daa1b4c2af81bb0b191b8e36986cf0da22dac1268c6b0aa623e447d86d516ca14dc1b2836306be0d442cd89771e76183c2a485d10baa16340dd80b70542258c12e8159043a150412686d10da6184421686cf0daa2d945b5859f154e0bf447d8b690f9a1b8c3d388d9046a2c3c0e68acd1e46105c63348d9885a315c46c8c5094af08cc1af83510abe156c61e8ca7054226f613f825c92ef1b4c367895596d21b445b585e918d9236630f841690031f1c2a047e7808e150471983b08de31bc43f3478f804202d22c9c5930a86164230bc7e90f1d184630b85450c211c261b1835f0391097636786d515f21b4457f8e990d9e1b5457c86d115fe167457586cf04ba25dc7a78ae7006a3d1c4aa425d90021b3c36a8af90da62bf47a78ae70ade11cc3688aff0d8a0d8c1ac8a5711b2030c05e8acf137a0bf415886510e121ffc0f486ed02d2097246cc8010d9e1b4c57e86d111b22bfa52bc6cf0daa2be43688e9915fd23662f488d88e13013c36786d515f21b4c57e8f4f15ce15bc23986d115fe1c242ce895500c62baa46cc0c3159d200636886cf15fe1b4c57e8aef0daa2be47a78ae70ade236429b852d06be167457583d1009e167c54c806300ca019c4aa89bd10020ad41588a57159e003c0128f269ea71b5436986d10aa218342a4858a9e9f1b3c36a8af90da22bfc7a7859d15d53d4600c8f4c9e9f1b3c36a8af90da22bfc46c85370a6614b42cf8a9907a20e840328f4d804e003a507c019001d1c2636886cf15fe0c0c26a86d515f20ffc10e81590da62bf436283650e11200636886cf15fe0c0c26a86d515f20ffc10e81590da62bf436283650bce11bc384c6510ffe200437686ef0e461c243df8129015a147407d813d00e63c6c5074f4b840206927a4c49b1909206640d88189e8f14dc1b283631e8d39b6736858c9e8f018c05b47178dea1c5a7a2c17503853d0e13b860e9e8339ac0f44f3f86b20d4411b82ec9e5b177c79642e98bc20ba41254f3d86da012c1d84f3b8aaa394e2eb8e529e7315842de4f378daa1b4436785bd0a921a2a79ac5631e413cce0a3811a949315c45244f31807e1cf437bc80d0ded3cbe74081929e5b1b443678689096608da36dc7450db60dfa795c4591e413ca60138f209e4f089c0ba81c09e4b1b2c23484ed0a393c8e23486cb05560c8430f83470c9e3c1c3bb4f2186e20e4a78fc40907413c76782812a9dff07240e382271dfd3c6e1a88525029d3c6618981d29e2f147435b8efb0f7509763b0825c9e2b0574184832d06cd3c4e2a981849e23065c0e04f0f97562eb41b345cf8daa173a55cc3b707dd28963ba83469403289403e807b14012896512807915713bf677e83469e1b05d40e546418442073a31ec63d0a921902785c5dd0491) (ReplayFast.packedGroup 6 0x3922511c59513db059473b49e996be2d742cf8a9e92b738fc1be46059402256a2fac5f50c0a153a4ecc2290165273e55a8acb15850e96207823101690e8e1d18531074926f618b86a89343100455c49818812136429d45c98d9a17224bec6d1058a17f433049658bba10aa499c01f013124a628e8a9702891ffe00e8f128f9b17541ba843b08511cbe15b84770a3a26f407a47298bb21a2a36dc6db03211c2e0ff81d4870b159c2ed8e4a81930e14064801d0a6e1b44367852d07a225f45b540c981921b443678933141d0e1638580c9804e1ca41c280c88e531b3c368838514ee2d52064c6d50da603242c943858e520e14395c5370a660e82394c6cf0daa14dc2998027074e15642de470d8f861c32392c21d07fe02b2385c6d10d9e24cc00747078ba215440a1c55b0a9d049e0ac807b09fa02b4383870b104a1fa4394872502860d04093472788b203aa391c157056e11dc07a8abf0ca11bd63e1872687270dc429b853307260e34376c55d075102e605c89e9139e04244d040b98172288c07f8b248dc70dc41f083bc85570dc42ea8e3681b31bd439740d780721b4c3678b2d0ae2299205cc10501fa28fa055c18b1875029e61d8ca104fe314a01cc0ab0a5a00e429b83d080731b3c36a853706c60d9405580b712ca029c4f6892900722a440198981017228c400740398d9e1b5429b836306ca02ac05b896501ae00e43688b8f0da62e3406c8ad90bd22ee40518bdd01560d6436786d512520d8c0f4812b803a391206cc36306b23bb206bc6e3011502fe26a80be814f1b3c36a853706c60d9405580b712ca029c37687230da22e3c18184d50a5a02fc02a83d10f9902fe0aa812a814f1b3c36a81550da62e3438880a7130211dc15b80f4814f02ac36786d50a6e0d941b180a7016e2592053c6cf0da61b545c680d916fa11a43de872b0da22e3c26a81550d8a029c1a182ab04ba035c52184f90a3a02a40a240a78ffe1b3c36a80a715b21b4c5c680d916fa11a449486c515aa02fc326861f04ba1dd606d800e81b31b3c36a80a715b21ffc3ba86d1171e0c0c0aa80ab0da62e34362853706ca0d8c06c80df148609741558323068e2b5406180b716e625942378219042a19445488aad0ada2a62053c72b0e221b3c36a815501561b4c5c6853706ca0d8c4ec8981154e14542348b7d01b2037c521825d0646051403980b312ca1b3c36a86d3171a2a9c2348b7d0a2a1c444ec898105621dd439586d1171e0c0c0aa86c501b2037c521825d06460d1c0538144954f1b3c36986d5171a0ac43688b8f0bd21b143ff86510ada1b3c36986d5171a24a41b1835f154e23f40e481cb004a39aa553c5370a660ea24ecc2b102aa11dc07a497782ae1354553477797fe191c60147618032078c0c147138baa1832377c8030e25134e3bb834681571b3c36a801901562b9a12cc6d50d9e158c2df40c98daa1b4c367836306be15642c585531e2216fa055c6cf0daa02ac4c086d1171e0d7c064830305fa0c044f68ad9155a017c4b2803500662d3c54889771e4e05d42c0802904b1032636786d30daa2e340558981056e11dc3688b8f0d8a1bbc26a84cf09a627b45b9808b0192018456c89650bd21bcc328856d006a00cc5a7897715211bce0ab88070de62762377c6cf0da61b545c680ab13020adc23b8157009e1b445c786c50a6e14cc1b2836306be009400f802701ea02d4388871312ca1bb437787230eee1efc55389ed025a3c6c5218aeb0a3a13f427c8b6f16fa039c12e8323068e0e841088b4f0ec22b2453b81c10b72154c2c54aeb8d9e1b5429b836306ca02d44b2853307fa0e845a740ab809e1b4436786d5171e1b4c5c686c50a6e0d941b18aeb01aa036c06e801f1462290c12e8b7d016a27b40a982ab064611a427c896509aa0c0c76680ab1e392bae00c86d50d9e2b9e494800e95ab1b4436786d5171e1b4c5c685e70bd22dcc0618ad88ed71bd43b54765904a1d92518c6d10d9e1b545c786d3171a02f45188b730bce1b3c36986d5171a036c06e825d0c7a2df430f8ca6959b3c140944abf900e1c563e1871495633aa46384aa7860604aa53bcc61073231aa47ec6d50d9e29dc2b788fc94ef1b543678a77169d2a661b1835f1e192a5e4b387ba937b1c4c40187be92cf209439447f3901e1fca4b1c2d31cb125560b1816718151b8637080068f1f059473240398072255429985370742022c6308c6b07321e3a4aac5330a6e0e8436a86d30da215442c9858b04b215247a1478f8daa1b44367896316a900e63c7808b0da61b441af835106e200e42a88955152e259c30785d118e22a643d382a1137a30b24b3c08b0f1e0dc455346e38daa1b4436786e312ce2e3a553c2771533283c1b1835903d21b8c4be4a97988e255636986d115cd00e61b8878f011600e44aa8983817e003a4aac6d30da2391c30848fd8aea2a4247cc555030900e61b8836306be00e473581ca807314dc29983a90da21b3c3b0859d16aa260c01c8a968f1f1e3c47e8a3112aa022c1b1835f11f200940e448f98a6e14cc1d488f894ef15c45394a318da61b4405e80bb0c211e3e47e85370a661e3c01383a092ab009c36886cf0da62e4436a8b8f0a6e14cc1d0878f12aa2d5247ec8fd00121b5436986d10a6e14cc1b1835f146209dc2aa860f030a009c01285490392295e1d0858a9463))) (q (q (ReplayFast.packedGroup 6 0x29b6543856f14d92b9e3848a8295c30b941254aad8362292a553cc31088a30e2541c6d315022dda537cea71871038634a80c8815702ac2a4855901c2031476a854306c60d7c0e6823d03920602375c5490da21b3c74a40e1815629fc039854b0daa1b3c29b852d0a4a07440ea8ec30b86078c17283ef09760f441dd40c58a923b1a055c5330a4a11842a485430da61b44296836306be02ac0f585590b72070c06281d305ce0b9425d8ec90dd609ec11e8ad90c1e03845568c3118f6320460b8c7d15ea06b43238a8681c329fc5378a8118f630ec0708c8894df149429684bb163a2b9c59f46eb8a4a14b425d836306be15640e1853308c22b6453b86eb155a3182375c6d30d9e2b845c68b4681c30f545a740c586c60d7c53f8073015615640e185b903d614cc29284610a96152436986d10a5a073479b8aeb04f62b6412480c5091612dc1dc867b01c21bac5378c3118f6320460b88fd035a186c52c8a7b8cda2a4a537c36306be070c3698379088a327464c8c39183e2a540d6856f14f51bae1b1835f03862a0463d8c3b19320dac0b286ea81c30d8c1af81c30da603845418445186231ec5378c1695070d8c1af81c30da6326461c8c1f14df23f40d68a6e81c31b5436986d10d9e2cdc5a38b41168a2d0c5358b0112ba0fdc2b882b504360c7c17b81591d7103162a58ec91506047c09080e1018a003a541c36306be070c3698a83154e2ab46188c7b1902305c47e8af5035a186c5434aa7957e2a046524a8386c60d7c0e18a7f15062ab46188c7b1902305c57a8aa6955b2ab45bdc44519392a0e55f8b3719020f5464b40ab83a2075476182e5015608f453f80730a4a14b425d854b0daa1b3c29b836306b2170c1f783bb1e062e3c5c84a818da62a045bd8a829723152c00780db01952af65158abd00f2257a055cec303aa0b942ac85330a4a11844e786d50d9e170c1e980aa971f01940f440ab952e0d8c1af81c30156294c539cc7b194a2ffc52f8c98815729dc36986cf171a23f40558a72971b18743108b4294ff159453f4b8782ce08ea5bec80f0f062de61b5837c96ef2a045a1857114d52dd61b58c6094ff158c53f4af595ea3d245fe4af5893212545fc4a8b8da61b3c01c8b870ae22a2a548ca9114ca1b4412e8a910cda2bd259ec6d50da200e45c1866d163d2b9e6028c9d092e325a53fc5490da21b3c53f868b05d608dc5e485610d9e1524368868b05ce0bac11b8beb0ab230fc1a8835f054230a40b38c310a961b543678c3b0e122a5c10385c315fe294c1e983e50c4230d400f804d15cd2b8e55f848b083529f653e8573167929fe5718a7f17a12dce33f8eb30f952dbe3b8859515692dae338854096d316542a04a7f8ac229fa5b2c05d03d12d4e36a86d30da22e0c5428ad7170217a464f4b4f86d6324c7154b1d8da21b3c5a38b3f0cd62d1258dc36b1d2238aa55fc6d10d9e2afc5328b1d0cd62c6a53fc207169e075417285250a66118436a86cf0ab2170c54b83d307ca38b453f8c81186231e45fa8c7702ca126402685991c7529fe292852d09762d4c5588a7e954f06b45364a7f8e121b4c5538c3b18722fac540849916ea15c453f4aad8da62ab42228c9917fa23f424d861b16972a145a58573150d2d5e61c8a5f17d52d4e6558c9d180a325c24b8ea6969f152c2a48b4f08561b54367852d0a4a081c2e181d507ca0b9425e4b4f8a96007c00784410daa1b3c2ac820715b2170c0ea83d307ca0b947168b4f190230c463b8bf502ca1664026849b1c752d3e2968525097a1c245a78aa717d630d42cc804d09363932553c16507021e0c40787930f922d4c47e8aa70cea1502553cb5311fa05942a086d10b3219a45538a8896ab16642a04b5397fe32242cc804d09360ed25a7c0111886301464b8165009a19da55fc6d10d9e2afc58b40c3818603b2537c61b14dd258e6258c7906de32044b18bf495cb31e41b78c8117ea12645724b4982ce3962542c6d50da62d245c085751509293636a86d314992d361698bfe966b15c45834b2782ce258a372c541000e1b943e74b2584fe2c3e169879495c70d445e88359040e0754176854b06ca14dc1b1801f028e003c5718098961b07ac3ca4a818daa2a02584c29501e12c166298c7b1942029c7458c9895ff23f45644a9591fa1b543698a8f0cda2964593857516092a3e36a86d30da22a3a540ca8116f62d0247ec6d30d9e00e447e8a950ae62d4a57ecc7d1e76305a563c80f0f46106a55dc5710ae62af2526cac7149a15d455d4af98a961524577c4b108552bae2a4824a95cf003c008867786d60e040038783101e1b62338c6710cee0322572ce8508352b8e00c80b694a71b543698a5315ee2b8c2b88ae48dd71bac0c94adf9876029c3ca8c5294a71b543698a5314aa15bc5284ad98ac6156454b4ad58aca15643844ac59d020642559c66d15e129e653c8a7b0ade29a254ac6d30d9e23f454a49cf8da61b3c4e78ac50c3a186c5594ac58d9e1b4c4e7825d0c3e2b12565c01f028e0282564c35f06a20a84053825c950715bc5414abf96ee19b45bc4ab984fe3cba55ac7d10a812ab62a58549088211142158c84954f06c46444a99801e031408c4a8f97162a3c2ba8b4c952f14dc29983a695231b4412e8adb0cd62b7a532c6790ce60322521c147024128fe368808b161a19ac5844a318f96) (ReplayFast.packedGroup 6 0x63c1cb83d519120ef4245867f03561a546108e53193d0e5e1b586d30d9e2dc41c043938156059402e85630ab216e40f5854b0a920e4c1728a8d0496092413d8193152e1d1406287710fa20e5c54180e501ce2a621cbc8fd1c5a02ac796816514fe186c1cb8c8116aa31da1cbc6d30da20f541bc8c97160e19b45a843938726110453f807300ba16e40558ad9018a158c1b28f1b02ca15640f5854b0a92150c36986d1072e0ef420e860d0bde09ec0c987430e8a1ee43b887870ff61d6c63e85f18c8e18922f7c6d30a6e29fc039836506c602d447e85630ab2294c30e8a7707110e5e0558f2d14fe0594716839704f6064c3a287710fa217bc1ea8b55190117be5b48c96872f02ac2a585490a5a3cb429284bd085210b471688fd14fe1b4c1238a53049a18741cb83d519022fd424d8b4a872f02ac79681650a86325c2ca85410f921f1c407880d0e7e1fbc0c785f11836394c647439394fe01cc02e85b901563cb456c88fd018a13ec2b183651e3605940f584110a961524369852d0a4a2a0c21584270c42186c25e842d14a6064c1d583b90e8a1dc43f8839303a619ec1c4837907ea119c1eb84470f3e1fa43da439394fe01cc2a485430da61b441b2853706c608f430780b507120de46408c7d0d2a17ba1c4ca2b00f6257a062c6d5018a0e242ba857116710e2636a86d316da15cc59d4387872e2a0a02ec56300b909f6220827b0c79017602e827d0ac230fa13ec55900ba1b5436785610b86328463f836b07a602ac79680c1995605941cc8a4b06f9017602e827d070e18641af8351054202ac22c802703aa29fc039836505ca3c6c0608392870f02ac22c89ce818302ac2a58549070e0e24060842684fb156435d805d0a6e14cc61d83a704f91aee02e861906be0d4435d82a1139e11042ac8a7c951b12c41de4a7d8daa1b3c54b85c304fa0f4c63d80a7169d1aee2ac80ab1e5a059402e86bb04f6064c56c874504fa1dc463d8ca50fa20dac5b446bb8daa1b3c2e1836514fe01cc0ea82e51e36059435d8ad904f901762ac805c94e3186c5764a6d83c60f4202ec56303aa29fc03986d50d9e14dc29285c307a60fbc02e8c2d0c320d441af82a1059602ac7968f3f09622be42208a9715fe29b463d8c5306d60e043c1880f0eae398a536c6d50da61b44529818b04fe18745498a8d14da19ac62c405d80ba30b23fbc36b070218943c286eb8fc61fda02ec36514fe01cc0ea82e51e3602ac37586d50d9e170c165854b0a92150c36986d102ca017463d8ca506d61aec11e860f193e29c4220842b091629e65b485950d2a2dca409c7e3102529c63758ca518f60dac52dc16507a629661c08a4b8f0627de40788238f922da235dcc7b06d61bac65280ab07a6152c2a4824716d21f24407878307021104061842680bb0d9453f807303aa0b9478d81d10da614dc1b1805d15b223f430d80b514ee2af2060c00f018203aa1cbc62114a5017653f816500e6152c2a485430da61b441cb8ad90d7609ec11e80e70c1e003c02e8b7514ee2af43238c7d03621b6a02ec3650a6e0d8c02e80b28d7723f453f80730da60d9429b836314a6062c30e89f700f202d44a7439795b22a0a166c4b5046d02ae2b185650ac202aa13ec6d31495031636a86d314f102ae2ac80ab06a20d7c15085490da21b3c36280c5150a2a1c1cb81d50d1616e45538a970e122bfc5298a950c4213dc1928b9518fe315c35d827d104620943b98a5b06f22964166866d068e086c5384a598da62cd452c4a5b952a1b4c3688a7d0cda296c2b88b12954f32045bd8caa872f031454380ab072e0bac79f4a87954e30fa1cbc559018a2a141cb80ab06a20d7c1508a970e122bfc529862118fe30fc655836b15030594537c1b1149f063c526c5951d0103162ac85330a4a11840628c3b152e2b9a062c5330a4a1184055835106be0a841cb80c50b7215645278f370da2059454b870915fe2a0c5268ca5014e2aca47dc8fb18b1293e299852508c202ac2a486d10d9e0d8c1af8a4f0d120bac2458f3f186230ec61c836b08361e8c407878306fe0e540e48a80818b156436a86cf139e170c63f8c3f19420f4c06243978ab202ac1a8835f05421b54367835903d6170c0ea83d314de0bb45278a970e122bfc5428a53072e188461f4a8598f632842228c98872f13dc19480fb0d8a294c0c58621172a31fc64d86bb1956208c41688250f861eec3968141072e123408b839913e512363698a84872f1b4c368866b091a29c454983971e4929be05585490da21b3c34482eb09163cfc6188a6f187d293e16585330a4a11840558a970e122a0c526816718a529361a8835f054214cc29284610da22bfc5418ca5014e2c143358af0815715840554a4b949a2aec527856f149503160b2836b0daa1b4c5608ac3070215c475a40ab81561bac6558c3f02ca31fc1b586d30da215646508ad90e1223f454381eb018a09ec71587450ee21f445758a950a8219c43348a590ae22caa575cca10dd632ac64d85490a861b4c368852d0a4a0b9411e84bb180606c4307849914da2d4a062c6eb1956326c2a486d30a5a1494062824b18460b940d684bb18061264542ca6d15092a1e2ac8ca10dd632ac64d8a7f00e6152c36a86d30d9e0d9429b852d0a4a07440ea85c305ca0fbc25d8f1b18060eec24c867b150a29b42b885731579)) (q (ReplayFast.packedGroup 6 0x5940f580c101c331fc6408c4b04fe064c3a2873f0ee2203c3e8875701c212c454882cb0f2903860b2839316d6398a060c5370d9e017436a85bd0a4a16fc10383ef018a0b341be837301c2151412e844115de030212ec36b00ba1b3c36a85bf03d616f41e98b4f070217bc47d40c186d614dc367805d0daa16f429285bf040e0fbc06282cd07a609740608ca0872f0dac756425d8a6e1b3c02e86d50b7a14942df820707de0314166837d15621232070c5370d9e017436a85bd0a4a16fc10383ef06e6031416685910962153c2ea8e2f06a20d7c1be82a103d60f4c0708c5919563294654827f0c8e2c6c57b860a81c31b5402e836b02ca1b3c2df81eb1c5e0e5c0708a6f194103861a8835f05421b4c36880e104ba186c579866b15f5182e369836306be072452a40e184fe18840708c54859b1b4436782eb059a1a322c8c59106fa32ac553848c8b231b5402e86cf0b7e0dac0b281eb072e29bc542439786d6017436786d514b616f21bec05d0d9e1b542df820702ca14dc2de852507de0dcc0f583d31c5e1b4c2dc837d077a16342a78eb7034e178c64083878726293a1bec5370d9e017436a85bd0a4a16fc10383ef018a0b940e985b902ca07ac1e98e2f0da61b441be85d70bc60e4c1cb8c7f18f6320463e8647070e09ec0c987450ee21f443fd85410c4619c43348b2a870f31ec63f85330a4a11841b1835f04862a5c7a28386872f16e463a86cf00ba1b542de85bf040e14dc29283ef018a0b940e983d303d60df42f18ab10a4a017436786d50b7a0f4c2df81eb0a6e081c1f780c505ca074c1be85e30726059452c437d83ae05941b9805d0a9e092c124827b049a05f41be8c7b182e06b40c98e7b02d90df6125827b06e62d3c58d844115de0e64542436580ba0d92062c0c500ba1b5471786d3077a1cac2c54365877a153a062c37d0d9e017471786d30da20d9459780c5185230e40b383970bb218ec31c86890d1609ec220848b059639fa1cbc05d165e30a461c8beb18761b4c29b85330a5a14941ac835105da310c25d82d309322cf4590856f073e2c0a062c37d00ba0d9459786d30d9e14b42928165046e3cfc25d80c5190219bc572827d12c5031611b805d0d9e1b542df837d06ca16f40f583d30da60314220863d04f62c6c1cc8ca518a62c3c5ff40c58d9e017436a85bd07a616fc0f58365165e08dc0b2839307021e0c3c3880f0f721e8c3a1818f0362326465280c517fd0d9602e8e2f185a0df402e86cf0daa16fc0f5823706ca31fc6408c4b164a2fd21b2c05d1c5e1b3c36a85bd07a616fc0f5837d046e0dac1cb80c100ba38bc36786d50b7e07ac1be8237072e14dc1038f3f03a60d441af82a106ca3c6c299852d06c60d6424684410c1604dc0f185908c173cfc11b86d30da2182c12e861b15ba283457d89bb0cda03f4602460b9e7e1b4c367827f0c42187c5f689ef165a03f452245ef82ca292a2c8c1c3073e0e1a1cbcca5072e314a246c36b02ca017436786d50b7e07ac2de83d3169e0e0413f878313ee31621c4c7710e090df61c485e30a6e1b3c02e86d50b7a14942df820707de0dcc2a7837d1c5e0ef62a9836306be07041de437d80ba38bc61685370d9e017436a85bd0a4a16fc10383ef06e60e242f1854f0b220df430582690aad0df65ba805d0d9e1b542df82070a6e16f429283ef06e638bc0f583890bc612341dd848b0b7209241be8c7b0cf632021bec16500ba1b3c36a85bf03d60e242f1824704f6064c3a187b90f0e16f45ba83d314ee0df22c8c05d0d9e1b542df82070a6e16f429283ef06e60e242f1854f084e11045ba85ef0b2119ee0b281eb059616542a087c90f96203c3fa873f1022063c33f81ad0d2a2bf22f7c26904da155a2c8c05d0d9e1b542df81650b7a16e40f583d3048e09ec0c98b4f0e8a2dbc640448d8bc614dc29283ef06e60f4c4d0842b185a1104246824704f62d3c630448d96ea09a453b848d06f63182246c1650f0e1ee43a18c13031d0e2602e86d30d9e0e242ee82990c750e2629b805d0daa38bc369853306c60d7c1c483bd0382154c52b43bd80ba1b5436985370a660e842c8438980ba38bc36786d50b7a0f4c2df85b90a4a14b425d8389193632ac6018499194230fc29b853306c60d7c0e483a7036212321c4c5330a4a11842f78389077a30c21c4c27b0a4a14b425d839303d60d8c1af8165032629cc3a187450f721dc43c387a90fa20e2455381c90da61b4454b854111fa19a433a861b170917be29b853306c60d7c0e483a714e60e1e1c388fc8b731b443678e96877b2d5c621439386d60dbc63c4389870231e46408bf5018b126420d405d95aa159402e40ab888203c202ecc2d00ba1584062856318fe156465081eb06d602ac7968a81195503160558f2d14fe0d4402e85630ac215642dc81eb0a961b4c1af83930542031463d8ca518a62b24053838907aa32245468397969a2b7a1c4ca71169d031653f807306a201742b0835f07260a840558f2d0ac615642dc854b0da61b441b2835915b22bfc0628a530c3a09fc62c8c4b07aa313c1dc8a8d05da3c6c0e98a950cf60e242b98a7b14c10e4e0558f2d02ca01742b185590b7207ac2a4839318f632941b58397049609ec5268192872f02ac7968ca506d629fc0b281eb0a96150c1658b690b2a1f243e5880f0fea1e0c39f88110326) (ReplayFast.packedGroup 6 0x29be13f8191034e29bc0c24abf888a0dfa55ecefd0d711f4620687d09577110420b4ab3854203a2558c44107012a9e2ae838e953300a40118cf4893f11643e4839108060e4453d839d093d2a5e348868906161aaa54ac3110d552a4615f8660950f11041bf4a8583620642541c43908512a06245844114f5127e24f84a90a7529fe3ed880094fb1cc44d04a7b8bbe10aa53bc3d51d1e0e02539c28d034529c601489d894df09347134a3187623a7c5184a619d1e0dfa52dc5d314b315442a749a18356268252bc72d068d1cbe375872e94ab09fc7154a538916106a527c2551c4d293631285750321292e2a38a0e9007200c2a04a459d46105a515c75d1c4d28360a3893293ef103405a49ef84e6061a4ecc371141d273e126817e937b101411785ce8db71ab436d49bb8366268600a816e92cb11041e98f2092c7125c1c7839107a611041da8ecf0fb9257e18a86aa92b707ac47ec5c70b8123ee12a8e271cbe05ca40dc7f30c49203e3e0882c901b04b403848039d12105a3fac5d31d411fbe1b88f4c8fd30f041d847e3849a05ca3eec49708351f561ea83808e5f189c20d86ad09161a42093c3f9024d055e0ab872e8fa7055475e47c382ca3a32391c6cb0e451ee61608ede8f431b4c77546518d961942327c6cb0c9d04a60aa81288d6f1b1c35b46b98d8e1ae2359c6c70d651ad636386b48c9b1b2c326416f82c605ba1bdc36b06f50dfe1b5837e82d7058c0b5417382c605ca0b8c16302e105b60b1816c815b056405640f582ae03d2350c6c90d410ec61b683b087670db41d943af86da0eba1dac36d07691dc63e187a08e5b1f0c39640078ee2001a3afc7710ebd1c863b887208dff1dc437f46fd8ee21bf238fc7b90e3d1bee3dc86fa8ea31fa43a8478d90061e323b3c8030ecd1dbe40d876e8e3b1f8c38e47cf8fea1f723e2c80f0fa91be640786f88f7f20343f747bd901a1f4a2a0c7cf0a8114763e2851c8f771efc28e477b8f7a14723bcc7bb0a390d1e3bd83468dd31de41a340078dd2001a36cc6d9000d209636a805d0d9e16f220bc36f082d106e1b7841a8283054c0a0482382ce397211cc167047106460b28190831b05940c6418f82ca063a1c0c36b070105160a981449023140c4d047f18da226f23e8c16113b11f2e1ba89648e4b056439247c9804e3caa3e3c4811e3d1ea61608f268f3f006c75247878da23b723c1c2c11dc51dfe00e8ed8816f058405b40b182c202c205ac161016902ce0b080b2826f057409b43b986e60ee2213c375084d10961ba842487230dc41c8438d86e20e321c7c371071d10a61ba842887770dcc1dd46ab8da21aaa332c6d30cc9198e36986628cc31b4c330465f8da6197a32ec6d30cb9053e0ad814e8d871b3c36146a98da21aa2353c6d10d4d1a9636886a48d471b4435143a582c20e9212cc25901811df61898f028ee71594717474790061d1a3a5c3470a3a3c243be4745825a047a39fc773068d1cae1a3877f0ef91ca60a3809a8e0b158c1f580231e411b6e2e385be8d77012c738467b83d60752305c36b0c1519c62ea854e8cdf20943a546699c7a1cca305c1650db517be0f481d08477059c13d823a8bdb0b2c0eb81d28b230b940ea458b82ce39fa215c375085514ce0128b08891b07fc01081a4877b0dcc2a7439383fe00842a7824103490e1e17581d486fb38c47154365803e0044007427d85d61b44367872884bb0dd42a740c5836227b2060c05d1c5e1b3c36a85bf040e14dc2de852507de030407080c50da614cc12e854514ad09761b9836481c3017459740c58a6e1b3c02e86d50b7a14942df820707de0314060827d1c5e038461d825d188509f636886cf096a1764344425d8d9e017436a85bd1c5e0f4c1c9825d185230c40b38eaf04f90b3671e875681c3031402e85370d9e1b542de85250b7e081c1f781eb02ca0b340708c7b190206c41c3427d8726208a12ec0c1018a064e17285dd0532092a070c5370d9e017436a85bd0a4a16fc10383ef018a0b3463a805d01821b3c36a85bd07a616fc0f5839301c2203c3e4816516d1038636986cf0f061cfc1c0827d1c55030629b86cf00ba1b542de85250b7e081c1f7837307a638bc0608c31032609740708c2902ce0ef42a785df18860dac02e86d50da6162c5b4839512b5097602e8e2f018230c436786d506d603142de83d30da230e454383810f06203c3d187c904ba106c245837d05d61a321becc2902ce2da4621425d8d9e017436a85bd07a638bc0608c3106d62a1c1c08783101e1e8c61c85330a4a118406285b905ca2b8c621419380ba1b3c36a85bf040e38bc0608c31018a14dc2de852507de0f4c3688c3b01c230a40b3819309620e5c12e8c430bbe1a2212ec36b1495064e61f816718620dac36886cf0a6614942308c39150e0e043c1880f0eae1e8c20d84170916064c11c82cb14ca1a346214193885a1b4c368824d0c2230f432385ed16fd038602e86cf0daa16fc1038e2f0182031429b85bd0a4a0fbc1b983d30b720b9462180e10bc612c4125842b01ca0482070cc3106d614cc292846118722a1c1c08abf0f06122c56340c1818a14dc367805d0daa16f429285bf040e0fbc0f583d31c5e0d7c1a8816506fa0a8416680c101c201741de8eb6818314dc367805d0daa16f429285bf040e0fbc06282cd1c5e0d441af837d0542)))) (q (q (ReplayFast.packedGroup 6 0x14944ec83b1097a0d6409b8537079a1b54367805d0b7e0d8c1af835103d211a434d8c27180a2efc0ec82071352053c07f89fa8d370d641b181e901161b4424d866b17ce2a940ec8b9e88d31b5436889e887632b341ac83630e1207a44ec85370a5a0f34367805d0daa16f41e986d30da20d7c1a8869b08d2309c5df8597002e011c0ec83b1154a2a8c4b1879088d317943c9856d0d2a276429b852d079a022c1ac836303d21b54367805d0b7e1b4c36886c506be2d8c5528b67042e081c05981d312c20b940ac83ff04f2172456987ed0fca0ac417c872b1e0e28bc358864f08d22d6a3c9c35906c607a43f3879313b214dc29683cd0d2a27823f3c9d90a6e14b41e686d10d2a2a9234dc70906da1b54367805d0b7a0f4c4aa869b0b3229246108bb702c61f9a524c55118d925561ac83630e1207a44ec85370a5a0f3436a86d306be0d442b68955184e2efc0ec877315422a8c0e18a4893c315b41b1835f16aa27824aac59906b20d8c0f486d50d9e01742df8b0b040e25540258b9a96170d641b181e9008e2556367805d0daa16f41e981d305ca255451847098daa1b3c02e85bd07a6155456687091772165c0238773163230f2384cb0b0e12276429b852d079a2b344f086cf00ba1b542de83d30ee61a546218bbf0b2e2cba58cc16514612c2e566855313b214dc29683cd0d9e017436a85bd07a61b445db8ca50b2e1a5456bc04711ea28c2384c7730e112b361b1835f06b20d441e08f0e8e13154c3844ac782f6003a557c29501d12a3e36986d116ce167c5514a7f892e3a4a53ac04d0769290678387ba945b39844f5ce571c4d278636a86d30da22d8c53a857116cd27665a380c093af151c007497f8a8e3d324b1c5e90e6205ca492c2cb091619fa48fc1eb03a11e4e61081d9176d1c4e00c812d01a500e601c859d01911abe01281a08d3732942a88ca88b4b0b9409044c789620eea239c43b084d108601380c087f7165c51843af8d3e1d2a11bc3d50f263cf2070c0c101c231d41d78371072a0d8c1ac8773004e08dc17589d91e82074a11bc05d046e2fac61c8c35009a165c4b143af86e2055602e81418bbe153a070c6d50da61b4436285370a5a14943338a7f00721654263866d0cd61a6434d869501c2050423983c711e62d744788b0b096e12f42a08115022e03ec3cb89d7145a13fc1fd81550e26323a0aac15515820ebc02383f515990fee36a85370a5a0f1c2928b5d096e00e402e86d30d9e10845a586390b4a2d620a0c6d50da614dc29683c716c10386263869514fe00e433586670daa1b4c0708b810a5a149425b86d30daa247c02e854f0baa31b2070c4c70b4629fc01c866b0cce1b54296852501c203ec25e8b3d155204a60e6825881c329fc2638695007203843578c7100ba1b4c3678c6d0ba218e422f80c081c3131c5f88b9308e60fec34c86c50ef6038475d866714fe00e4263866b0d321a6c0a086950a5a149425b803900ba1b5436986d10d9e318c63683c10baa18340948b4b0c7227842d2c61b18e1050636a89e302520f0463140e1898e1a6423986c507f61de44b387c10d2a29fc01c866b0cce1b54296852501c2169425b8b3d022231c451c86b1028116962638a7f007219ac36a85a50222045451c832b02811696263869514fe00e4335866d0cce1b5436986d1167a31c430d8b1908462d2c3068c6c81c3201c333852d0a4a186432682b70562169407084b68b4b1b544bf80bb15ad131e2ca8a7f0072199c36a86d30da21b14296852512462e2c4908473124a12dc5c18a6509e22bd44008b2901f61f6c2d285a707f6131c55789eb02222a3c5204aaf82aa0bfc02c8acc951f054c195814101b21472492c6d10da61b5453f8b8b124a0174070854f0baa31c43238c6c94ff318c2b98a7f0d2a16742cc80c106e20db402e82590ee6081c0f588250a9e0f4c55785d7158e2f24614804b166929fe631856f0da61b4429b852d151e29fc2d083c716cd2abe4f68c3c94ff1b4c368892b0b320db42b68aaf0b5729fc2d54aaf87821b443698aaf175a0d8c1af81e316ab1dcc0e14b5380323b6a5a7c27f169d2a4e0d6818e951f0e5436986d1151e15cc2b78a9284fb03041c2852d0a4a12dc13e84b8969b0f4c5a74b4b8a5a149420e84b6965b2cb411c4b2b9ce61f62560c36d1ca12a2e3af8822951309ec126824694c7069c56040d794c6035c5328a8a94c71b5436986d1151229943358b29165615c45314a898da22cf45a58571151219b452e4b4b8da61b445c2866d16411dde3bb8c00948b29141c04a5394a63b225a3c05d0daa1b3c1ef85bc968b3a3c5bc4b4390261a025a0c0490dcd2cfe40c877a9677059c2a04b39892a106a59ac16714612cbe0b2836d0fcd2cb673e8e92964b1ccc58ece3103212c6e3e285788f272df43c94ae9857e198a517c32b064a28bc0728ae89627135c25e4b0f83aa0ee404b8b069613178476a4b078676053a582cbcf17a214ea580c5df096610a257fc01d03052bf6050809b15f3088c05b4af78c8a1892579c44507010b361668e2695e309fc0c84aef8ab2153a576c4b314f52bae20285ce95cf14440a74ae586ea003a571c30d043e0d9a56fc563071d2a56348868b09b62a5256ecbb517660d9a56ccbfd17f60d9a56ac27f1c4d2b2620585ce958f0db44f64ac38782333a560c24d0309) (q (ReplayFast.packedGroup 6 0x2d8e2e28225844a173a5b0c373001d0e3e1dc8ec9071e3c841d8c50107612d562868b0690f701f403d887a8ec308140e9801b03c61d845a58b55030d2d7e17585bb0d192cfe59f86a096bb1254749432f8012074c0e88183030e2d44182832e96ab0c145aa4b5b8ac617025acc2eb023d2d5e0e981d1065f0cbc5aac22106bd2d460c382c103052d2e0f1801b0ec20b040c34b3d803e0272563c16702ca36aa0cbcacd03c2065c1e789ee937b00a44de4197959a065c59e85430346151c5634b478d2a22c443b805310a92cf656681e10aa60d4c1aa81d3060a072459ac01d02fd065e566855306a60d5400481e115c6074c182817f032e0722597c0291e4127de0f081d29243248403448f18616074a1e7c01d15990f2e1e7852b079522b645688f1114a167c47a492193ee01c2456c8ad0b42167445848ad915a168c49043098612074a595c63b0c8611f43324b298ece134a566cacd02ce058c0b282011ad52b360b1816702ca35ac012816302ce05946b58acd0aca069258cc2c701d12c2e32387d70af12b360b3816302ca35ac4fe802505360a341008acc95f7157c52d4af5895e29ea571c1d5060e074256bc20103a12b4e16d812f825e0462566c565154606821d8c47b07612b1616e81d2955f15ac0148aae9573074419682bb15412abe0d082bb03aa0cb4551caa303a92aae100856513520cc40e88025034a06841468aa0955307f40e74aa583ca074a551c1d11543089c183835e953f15940d04a8f85760d7a53ec1b90efe150c0d04a6583ba074204cc0210131292e0ad815f155d29260ad815d05ca046251fc16102b602624fec16713fa3114517c01d02ba057c76949fd82c6303a04cc1ff013116e62b385b893f714bc29c83d09087014c42149f98356063c4f4ca7d0e7927860d5818e93b3178c21347d79d1e1f5a4dec56b071d26a610081d4934f11e44c3c50906c526062b086bd0c71258e2df85c5137a06824b0c009002238f437c8e3106fe01040c8844101e609ec07749558bc209224a8c59909360ed249fc22916c920961b68e3a8fdf38c471e837f0c3e06423f3c26b04891f962f082468f7302dc11181d08f4f11f433147a18ab2296a3c9c45b0bb6109a3bbc2c90f411dce15885e90c991b5628583390c6a1b0a369c1d503a20c1c11481e88da30c5435446cf8d9e015402c89508d9f269c02b893e8d3708c405b4687836215e459581908af7173c354857b0ce3296c35545f78032032a2dcc02708be3c822c6c553030114ee2fb854e8a6f12bc1dd452d8bb23b2a292c1d1065e074a24fc4d909be10a2234c07100d6108611480b4807300e457143cd8072127a1d8c03913010e1601c87b886cf00e478a4363807214ea1afc03906cd0d661b98f4c86a30b2c0ea415586e639aa06bc7191479032607f89cc8183010c37340a7803601c202ec1a7030900e64ec8039014e31d201cc05d01820dc40aa803880bb14dc29683c680731a6c00c869b06c60d6472a83cd007203041b88c6301ae01741a8838503b2153c0e982eb0d0e03241d8835f17ce125c60f43b18daa1b4c1d8435f80ba035c06083710a9e174c2dc81d305d63cfc2ec8c6306be125c5f587a70eed0e1601c86d315460e141afcc630b2e03041b8836d01ae01742dc854f03a631442ec82cb06be326a1c2c6d3154600e4631859701820dc41b680d700ba16e42a781d30bb20b2c17586870192125c74d8c0306bf18745a4435186c60d7c1ac835115ba03041b88c6301ae01742a781d305d61a1c1c28b9e879b2b346314385892e03221bec4ff06563c5a0aac0d702a909f677d86b884b312cc08d4129930e27f408289f881170bac0e940398072022a064c6d50da2032454f8aab0b3a2aa2064c1d70daa1b4471a8468814f029c36986d500ba035c2c6836306be03243b981c081c3059456240c981820dc42108e6a814f0304094838501ae0dc402e80a7019219c465340c9814e04a4631859901820dc4631836d01ae01743b9825903d6153c2f185d5187a31540b28ab8818b06c40c740a78d2a04a40538c630b32035c07080c1070a0dc4631836d00ba1b54367835f06a21dcc12c81eb0a9e16f42f182a10192031461f40c981921b4c368864715f62d44310838316fd029e0608129070a318c2cc837106da035c02e877304b230ec0f5854f02ca178c5c480a706f904a609480c106e2108450741298a5a199c29284b70f2614dc29683cd18c62b34234812904f91e4e29686670a4a12dc631859906c60d7c1ac8351092a299457a8add0f26011c1e082e518a2059c51883d310491e4e63185370a5a0d8c1af835906a20f3456e83c1147d1e4622f82a08e332c8c07e89e68e13175c2a740d781ae276463146c588b210aa06bc4211496035a358c70101111a6e3f780c087632a3c5b0427d8da2022c5af866d147d035e36785450da2035c34582eb0a5a1b3c36885450d12276429284b90daa01742df85bd06be0d443b982070b7209f40a782a10e31035e566852d0a4a27641d884bd0a6e0f342cb80d70d621a6c23446b1959a0ec4358469b93b214dc29683cd159a022c1d886cf00ba1b542de83d30da2126c3358ad7173d035e34d8553159a14b429289d9076212f436a86cf00ba16fc0bc81cd0d62035c63546b18ee61b3c02e86d50b7a0f4c6028c43009a2c6234dcacd0a5a) (ReplayFast.packedGroup 6 0xedc04a8629085a2fd420a804301021a045d58a491796032c126811905962cb2040c065091609640ae8161076e2fd400486810101105621683d3082a056c0af8441088a03b45dd827b053e0a645d28ba91d261e8c3d58e3117cf1d7c582408182b605740af8bab149204645fb82cb010118a63148681812a01941e9825902b6057c2458ac700121a02314c065076e05840ae8bf50c512f060ad815f001203aa20ac3811d461052563c3731c891a065f38be08c53019404a83d304b2122c0ad815f0c5209ec076844117c118a65d5815d02b604641658a4917ee057c0018e7f088203ac00480cc812b096404a8681158e2eac5248bf70c5200a40ad815d02be122c08c82cb1782033c2168e930f561d7c5db8b8697832eac0ae815b02320b2c5248bf702be093411c875d1d122f9c20d4ac782c2056c04c468180ca0edc3404095812a01941db8ac70d022eac5248790812b01941db8681185e01940b0815b02ba18a45d7804517e629246248119059624cc0ad815f03d602545db87948f230d740ad834f02be009c074879101d52eae5d5804300922e725d5cb99008a2f02032cb5300c901be35e8f3880cb01940378c68960b38ac5c38a2383d60d42037c06f1446010c5d54a238a6a149c29c852f160901fe165823880df14d429385390a5e2c1403f804902c205743cf80650a720d842e7806f000a303c5f78c2b096a06b45118c7280df159410085c080cb019412c84110a6a149c0ad815f0b1609ec032806f0a5e149c12c841106e6056c0ae815f0006122c5f5855f004a0a5452d80eb0976110408c82cb1cfe31125f5c55106e60d741a782a10bae2bba5f3c44101d5162e07480ed004e1182040c0e901d609ec220858a80df01bc4fd83b880df05840ae879f17d62f9a032c3b906e60964208853502ba14bc0af87070ab602042a789fb087e154c5f3806f00ca03325f3c52f06ae09642088535087e149c1ae815d0a72057c582804917de29245d84081891609642ee852f0a4e10442ec84bb0102104429a852f02c2057421f835706ba057c3cf8bb184f2033a040c5b90102251e0ad815f004a0a7c0744629975e010c5e9408182c2056c0408baf00862f9c5e9408182c2056c0408ba500862f9c5e2408182b605745a98bb10ab618a40f58bfb0c66171203fc16102b601fc0408075128d2fee0f5815b02be03b431885c48c5317745fb815b02be18a43ca8bf984f603b25fbcba900862f2a314c5450ab61104314841b0f4638f4718837f031e2fc61ca81a70b1d2d4e0b0815b17cd096612c8beb16a52fb67588b7897d705840ad820707ca027a5eac16102b6008c1f0809a97630b2c08c4a7182ba057c5384b5384b214d429385390a5e2c14632804909622fba545ce7b02dd01be0b0815b02ba01a40378009076e026a538c24d01951a060b0815d17e909665f5815b02ba1a045458047009a012c5e08b9917ae09645f18119149216641658bcb14e22fc45e24a8b8d020dc45f58c8317aa010c0248bb117ee2a2c5a98c329517056c0ae8a49189a04641658bed15152fd600c806a97db056c0ae82590b2a3252340cbeb0a4e056c0ae853907de2fd46418bd506ea010c0248bb117ee096464a811914920b2c626868118661654545c15b02be001473c8b4917da3242340c2cb02c205743cf8c190a720d841a7848b0aca08042e285c10d5a2dcc2e785950d021c1c40b8a8b19192fd60b0815b02ba14e41b0834f0916011c026804b17822e645eb82590f3e0dd45f18bc3023229242cc82cb17962fc45e28565040217142e086ad16e6173c3408707102e2a2c5ed4bf182b6057c0028e7916922f7c5f6c27b08b603b25f5c16102b6081c4994be7803e026a393c15b02be1c9a5eec00d0ac2176c2a745ab8d2a16aa377c0191755134e07a86ef09a52f4618186a09793194c2c74bbf8bae091a5dcc42d019d2ede13d80e896f7101c5bd4bb585820ae40d149ef83c227ba5d9c49908352eb610e83ff0b912e7e03c832702892e6e15d8221032a07225cac36d1bc12e4e2f18b9304962e46198814f08aa2e425c9c5e3066e03940a78b918a0e10aa5c7c4991d252e361b98a0e9707120423c8390959b3bdc12d4ac787c20ee24dec56b005226f4790847b075129f610f835e94e70f941dc465d88fa19723bfc6f7007d0a6e012829b0349066e0968118832f2b1c0128ac7159a066c4fe8b830efe2b1c566819b032e27f45c1854314e5258e0f181d290f70ea41c84197958e21ec0fe81f7159a27f40dc8195032e0d7a45dc0250345221e19f8513029d21ee0cd81d4908b136c35443cf880e02da0cdcac7159a27f40cd81f703fa07341e7835f032e0c140ca8b34879f2b3456381b9079e09bc0bf419b958e00945668ac714fa066c0e8483b8aca258a0cdcac7159a27f40f081dd06be0cb40cd80250339066e5668ac702ee2e342a5819b001d20d641d888710f620d241dc8bb1076020c42248bb80f221ec45d4b8d958e27f456681e103ba0d7c1968b8b804a06925c2c137019d2e0e0e981d503c207745c0c1fd06bd1d860f1876096ff0afc1af4b7d8ab63b9a3b0c76103a12da62728b6896f7088c04880b296ef102c79c4b758cda19e448b4b738a0a1a143614b71867a0ccc0ea4b6f866a3ba25b6c68d16d71a442e986aa96d31b4447886a896cf0ce43614b658b7a))) (q (q (ReplayFast.packedGroup 6 0x153c52d85df087d07ce0ae815f177106660ae83570a5e057c14289e70d5606642fe85fb019d0666297835702ba0a144f386a90d56174c0ad8999063a05844a0887512e614e41b089e50926173c4f1863503e60bcc17889ab136a181c2a782d106ba0d840ba81c3033207520f9c15d02c2250410e8477056e1b2c2f2815b13320544395873f101219bc328856f0ae227544d2869703e601e403d89b10b76276a0f9c15b02ba266443a815114ae07cc4dc866b13611a5e0ae815b133214d429c84fd09f2276c4ef867387060e9a335c35d06c216dc0ca87f5038518d60ae828513ce14bc1ab8b6b0d51133e2e986908927057429783570d521aac2e988750d2211be293834f0e0e2ff2142c15b02ba266418e8161128225cc34982f7050a279415b847708de1a34249856d099e084410e89b10b62278a267c6930d1a0adc364815d02c225040ad899902a21cac39f87ed0cde302c75c89e30b5e16c44ed89b100f607ca249c2b70d9205740b0894102a214e41b085cf13c608741a3871508ee0adc07a446f8d9205740b0894102b6266406b852702a214e41b0834f08de1b0c05c84ff092615b42e789e3043a2af2249c15b02ba266427f86c902c225040a8849313c608741ff872b0e96202434e86508927056c0ae899909fe1b240b0894102a21ae4414882d105e3c1c395865104221a744d887c10b660fe44ed446f8d9205740b0894101ae056c0a8861908de15b432787fd10123bec3958211043a26c44f185b10d6a02e2237c61901ae1b240ae8161128214d40ad81510a7214bc1b085cf1946278c10e85710b3e1cac4d289ab105e202435a864d08de1dcc05c85e513ba26d43c1843f0bba092c31a87ca850b0bdc364815b02ba266418e8161128225cc06b853506ba054429c8361050a02e424985cf0cc619944f186190bca087435a8827105e206439586a1055e133c4da860313b9124e0ae8161128200d401989d50b122692168c03313490a1634985350a4e0d741a782850d8619842e9868e850b056c0af82d081af149c0ad834f02be199c06b86c3050a0b46316862b01d90a1606b852f06ae199c354815b02ba0a141688109020a19cc4cf42d18cce149c1a786c30c3205840ae880505a2124c33580ff127a0ffc1fc89c90b5e2702249c34508ee0adc29783570cce1aa406486c90926123c0b0815102ba14e41b08a410f8215b440385cf0c9a1a5c3a5871701fe24f410e89c88e2f05840ad8943043a2872168c52f06ae199c35480c9068a149c1a786c30c321c5c168480582b6057450f80ff139503260ad815d01911c5e0b0815d0cd603fc193893d135e0ffc2d889c88cd705840ad894307fe0fe450e85af14290d160ad815d02be25b407f897085a30d0c1a28493091e054423b87c1100e19aa142c6670a4e0d3c06b86c30c3214bc1ab86a90a720d840af82850b9e25bc1688b2312f22c8415b8477100a1c5c07a42d182c2056c0a882cf05a225cc07e8a3b147a25244d68a3892df05840a8815d02be271c4f389e5128225bc4f182cf05a226b636482b708ee08743958805901219ae34a864c850b199c293834f01ae1b0c30c852f06ae1aa40ad815d0ada19ac16982cf05a2301414289e501fa28ea142c9730c3205840a8815d0d960adc23b864f0ffa201440487650de21cac6098a41182e03f427e84f91282276c4ef8285042216ec31a89ac982f05840ad8949175a084451c85b11405304e0b0815b181603f44a48bad07f228e42d78a32981705840ae8941175a0fe44f185af13b5301629783570cce1aa40ad815d162e1a644f34b1781fa135451e497382b605740af897301fa25ba520c6cb056e11dc520864e8cd705840ad815102ba057c50d89571646271c4bc8b210d92135415b84770c9e201440386f1175a2c7c2d78b1109fa0fe43e040d78a5e0d5c33386a902c2056c0ae853906c2057c05c80d70cd6255c4bc8b17043a086458f8a5d0b9e161c01a8b02962f05744e3852f06ae199c3548b2309aa0c0c0ad8a1b09fe0cac0af897902c2255c36381510a720d8458b872b105e202475f8619180a2c7c2e7856d18162c842c18b0307fa11d43a54c0b8a5e0d5c33386a91646057c4bc84770d2a1942602c1510e561fb40af897902c2255c29a835d07fe2eb43a5856d08ee198c5904b1782b6286c27f832b02be25e40b089570d8e14d41ae815105660aa415b82af14ba2b6c5908ad10b0a2c7c1ff8c050cc62fec30c862f162a3afc58b8465101d30162b685890b922c0c3f584750f81161629c83610b0a173a52bc2a914ae051206bc15b02ba19e433680d68cd7056c0ae866b019303245104c03843e07a2600c2d903a521ee1b78df68bcf100c43d446f88de179c3264bff89ba04da5fec7a10d852fee16286030cc902de11480b697ef121421f4bf58092001a5f5c20703a92f2e79a83b115bd2eee0b2800688070e442018f2097530eec596c4011d912a3e172801d04d2090c12485450b22074c0c2821f066a07845474a8d85ca074a4d3c5130d851bb613585d70c29080e1b98a8c83f3080c0fc835e8d03183416286148c53092415c824a882b14842918f210dda0e3212cc4010bbe127c2ef8a7b134e10a204ac435089a1092040c36f1d0d0196032852f0a4e096420884b9096e05740ad82eb0231019612c816102b605740af848b00ca) (ReplayFast.packedGroup 6 0x16240c642d782b605844a1815d131e14e4297804f00aa0f4450941f38a720d840f942b382b605844a1853906c20ffc1fe8a1d142207ce2c185ce827f04040ad815d020e263c265816112860d140a8853906c21f043bd881f1d761eb409f8a1d0b9e160c01a8a10827f04040ad815d020e263c265834501ae0d5c29c852f027e179435580c90b3a284c4bb804f07a102fe0ad815d131e0c0c4fd804f017d063601989f0827f056c0ae898f06ae14bc5e88a210d5617ec2188a16820f05840ae810101fe24f40c689c907fe08740ad813f01721b1c08384f3068a035c29a835d02a20d5c29786b9105620b437885c90ada0a1435480c909921f0423b880503e61992142c3570a5e2db20f9c5e5104e2064416815102ba132435087c105fa11c44d98603138506360ad815d027e02e4363810702c2040407f893d10d613cc1a280d70a720d842e7856d02ae1ae40648829105a20bc2648f07031a20142c28033134506360b0815d127a054415b84770ca21f0434f83f90e56270410885b3135d04fe083816102ba040407f893d10d613cc06b853506ba056c0a8853906c204fc4e485cf0b6216b42d78157135e270404f82850192084403c83f917c61b2435e87a117be19845ed88050c92192c1d7413f82ba040407f886b02b6057c0c6813f03e6201209fc16102ba03fc49e89af00f20ffc36684f3068a054423b813f05661de209fc15d10d614d40b0815b0a7213244e68157050a158c2da809f17b215bc09f42b392ce2e7a0c6c107031a04020f9c1f3063a03b20c6c16102ba03fc49e83ff0d9a21ac279834502a216dc2dd89c100f60a140c68805063a27142358928831b11dc0c6428582ba21ac1ab852f099213144e689c3033317d4355418d82c2057449e83ff043a1b3429a81510a721f043bc87eb0f3617241ec856d0ade0ddc09fc3a7137d041e0b0815d020203fc49e886b10d2041c1a280d713fa056c1958327064602e44d789b7006600ac37389a30e860b5c0ca818d18821af4249410182b605740808a1b027e2c7c0cc832b064e02e42d88ab68333057408089c702b6286c46f853906c204fc58f85cf02ae1c6418184d502be25e40cc8b2108ee0adc142816112ae035c0a882b3017213fc35c882d105e1f0439583f904222c442d98ab6856705844ab815b143605442d885af156e2c4410884fd07f21d2a0abc3570a5e1aa43d086aa827f057c080897903322c8423b82b7050a237c0ae89c702c2255c0ad8a1b06ba05441ab852f06c204fc38c86a90d56174c159815705f60bfc5688a9b0c0e00cc52e81750f523b840e542b391be057c4bc816112ae056c50d815d06560c9c19180b9156e2b6c2378033173629720abc21d09a504fe10e8477056e0c0c0ab813f09a5055e26a83ff02ad0666142810111be057c4bc815d138e05844ab815b1436035c29a835d02a20d5c29782f303320acc15482af14ba2b6c568858503e62c7c05c83ff09fe0d0c35586610eee1c6430c8b0309aa11d41be434382be25e40ae89c702b6286c0a885e50c0617f458a871909a211c459f42858202237c0ad8a1b01ae05741ab85390a5e0d8436686c70d922e5c58f80b90e32173c2d68670833304040af897902c2255c0cc803314b90666080834305e6066406b82848687237c0ad8a1b02ba0cac19180b903e62b6a179c15d0202271c0ad8a1b06ae14bc17d830315a213ec38c428582be25e40ae89c702c2255c0ad8a1b0a6a05441a38a250e2a206401a8b030eee0a1458a847101e90a162f285fb0e321354350419982c2255c10c821d14ba161458f410181ae05840ad815102ba25cc0cc80fd05ea22444a481010a2a146c28c847108d611d423b8a35146e28a451d8285063a02e417983430e56086410e89f505a228e21a1c53502b60acc15789f5140e180c3bb42f38a6a0d740ad882f10421adc30c86610bca17ec179431d8a6a149c1ae834f0c56198c5fe8660850b056c448815d06320c7c50581f3017104060ad819901fa05844a48973020200cc4fa410182b6066407e8161129222444b980d702a205741ab852f050a04041a182a9056e0abc5058a3b140e161451c83ff03e602e418e86190c5e28dc27b86b7105a1f0458b84fb8bfa1aaa18ec15b01fa05844a482f50a6a0d744be866315222c5c51e856d0bca1a8440e86f1175907ce29a852706ba0d3c316866317fa2a42080c19901fa056c448810101ae05740f9831b06320c7c5018a0b017206542d88a3905ae28f42dd831d0927149c1ae834f0d860a842f0868e863b27f435e859b0b3a3b245608c9485af0d5c29786a90d5611bc33541f3833203f4142816102b6252406b815102ba0d5c29781f3042208745018a3905a216cc2d88a29146602e45b683fd09f61aa435c8b17101d07ce0cc80fd050a05840ad894905ea25cc06b853502a21cac4108035145207cc50382d714761ddc2f285fd162e0bce3508a3c85af066407e815b03e6281c4b981611292054414282f5006a28a41688a390e7e1db439587b110420d5c29782d70d5617943048a3509a210c216bc19905ea03f406b815b02ba2c5c51e86a10bd2167c2f28a0702521e0c11982d685a314e41b085870b9d0a160ad86cd0d9628e42c28a3a83e706640ad80fd12e605844a480351452093444880d70a6a14e429781f3146a31cc1d485810afa)) (q (ReplayFast.packedGroup 6 0x1af45b1806e8ef7081c0e845f98bf21a2a3bbc1df03a51dce2818b128edb04b4066474b8a56137c234430d85b20c340e947379d920ee428084d909751cd613c830f01991c9e16286648e3305740b08068821b048c08646a1861e0c343508355061e0c3405a80688e2f0c3418281d28e2b10341e347118f9e1cd2387c6950cfd1bd6130835e8de319a45bc464f8a8a150c32746ed9cfa105a35cc335007104d609a80708d6f1e241bf4133803204cc0f280688d6b14c4359c3c708d11a86038840d00d1134e1e184d2889315142a184491706109a34fcec91752261a146c025051a2c640d1469d8d7a1a2234dc15f02ba032a34bc223016919ce22583628ce305c44f587368b97172c20485928cd70fbc2818509038d1946100846e8c9f1af431d43b3892e0eca325c609087d19260cb8645852a091a265c6bd099518d610081a08c5b058c55a873b035626842c489ec879b11141e6444f804e0e7422783908c13135c26f83ba8c07095456a45fb889a10d421345f587be3b241dc8027179517ce00c80d08b930f6c1e183b88b6b3a3c74485af87020f4c52945ad85ce0aca2d5c7390e86166e0d589a1031e16260eb891e84b312bc29b82591d91161e26b83628b0b19141a345818e621d54411457d86fa13545bf83468af70b94124453b804e0e42292c2eb0d21146e23a8ab48a3309ec220837c8a2f16542cb8d168a2b39cc5a484fd944638aa03fc07f03a513ee0e984f38a4a0bb2278c0f701a1132e2a284cb077513be13d84ed8d5a190a26ac1e51589134e1e2836289a312ec01544cb878a2a5a264c7ab171d13160ef84c183f6074225fc16714590f361b78802863315741e6413f863204fa249c16717e911d61b58bba88e302dc3dc446f955e3b5a235c1f714c904a623b81288863008456743ff8aaa1bb20e3c5e3085507160e3835b03890ff600c880c875f056c55543a7809a25421bec5d91d890d1e2ec8980868b175c3f343438bc63b521a0c0270e4d0cfe2b58b2e86470cfc4d3431d86d62e52181c40f0d350bce1998b7285af139436842d18bc6092a159c5e304910abe27487f0852f1fbc2bc42858916110421541b7834606940dc81b7170109d620380b2843b0c5427086a883e7155413a818083330b640fc418d8982147c25f41578bba0a64123415189b61a9a09fc2f1054a1ba2094c2b70c9d047621887ad0e21042636181078ba23b2a082ce67032104063df85f281af0f9476440c98bae09b412440bf8a7214bc1b983c6817316542d5409f888a2d3a015c15b02ba04745f7853506ba05840ad815102ba0d5c297815f01ae040405f8109020a25a449c80c913361b3410e83ff020e00ac05c8285063e1aa435c899f104e20ac77d84c905ee206437887790d42172423b85e50ada19944ce402b820e057408080bf021205840ad8105127203244cd83ff0d9a219c085815106ae14bc09f802b013e2eb43f581570f81027e08080bf0212041409f810702ba05840ad89390192266c1ff821d0d9a057c4b480d70a6a0d740a883570a5e0d842b6809f0c321af4354899f09920bdc2cf877b0f761f0409488191e0e1a842f28665133a0adc2b88773068e26144c5831902ea1e0c4c682970385027e2b6815d02b614d41ae8663133a15bc04f899082af1324262899f0332265204fc5350a720ea2015c15d02c2056c49c815f12d221944fe853506ba15642b185650ac216dc2da86631312027c4c9899d00fa2f7c5e98bd9178a15bc2b887ef00561b6209fc15d02b6219c0af896908d611dc4cb831d1339041e0ae8101017e0414084815b09de264c27880b910ce0d5c29785b5020e0bdc178899f13161aac303853a820f02fc0808109020a056c0ae84f1017213bc4c985bb13120c6c0af896910ce13b44cb831d133a0adc0b089390192266c1ff821d0a6a054429c8eb90ada15bc33989908193040405f8109020a056c0ae81611272057c4b480c9006a2642064c15b02ba058449c815f12d20b440198984817f040406b816102b605440ae83570a7214bc1b08345020e22044c7894303e604fc40282b7017e145c1ff83f907fa287450a8a110b5e16cc2bd80b913fe0324194821106062af205fc101068a056c0838161128602fc01a8a1100660b444f840bf82020d1409f880508ee05440ad815d020e263c26581f3017e02e427887c10fd6207c41681611286035c1ab852f143a2eb414286b90d661aa41a086470d42032205fc1f302020d1409f880508ee056c0ae8107131e132c0a881570a3a1c3c0b08943031a285405f85b113fe084403e82d7015902fe0ad8107031a28540f98101068a04fc402847702ba263c265815102ae1de43cd810302c2250c43f89fd0a6a14e405f8035142200ac1d3837707ae165c372418d82020d140ad810702c2250c29a85390b5e02fc01a83a91421055e080815b020e13bc50a85bb03a902fe2b6810702b628740808161128622040ab8bad01921fac37a859d017e284a09fc1f302b6041c440810102ba0acc0c6813f09da13c450c831d017107ce0ad8107110205741ab85390a5e0d8436686c70d92287405c8a210b9e11bc355418d82b6041c0ae898f110204041a2853506ba11c42358475142e2864508831d017207cc38b82d7031a198c3328bfb0c5e17ec5028a0901920bf415783250fa506360ad81611286) (ReplayFast.packedGroup 6 0x76e05681cf109a085445581cd0432226c0cb817501be073c426821511560784056805713fa08141af41cf80ae0e944898217043622ac44d81cf03c602c20e7c0ad039a065c4fe81cf032a07f41c28242839f02b40e68057032e07043d480df8576090a056c8c1015a084c1088913074a2132056c8c1045e015c0cb89fd02ca02b44268231111e01e40f6874f0ece037c16c82df06be056446a82bb057a226c019886082b30a8c09fc16702ca0a0206fc8c102ca08bc056884d0462223c03c81ed0e9a1dbc337815900ae07bc4fe816711ba076c439813f055e245c36482f70e7e0a8c06f835e827f0c4c0e740df82ce23041178231111e0594056884d00f207b43a6876f11ba076c43987510cde05640f780df11aa237415789170d920bdc09f873f11a20aa405d886081bf237446080ad109a08c44478079032e16940f7816506720a4448d8ce319f203f406f8b7484632304056884d04620752156c19702ce059415182890ee108c61178057032e27f40b3816505ca0b6416f835f029e0a8c144851111aa2404140807d0ed21d440f6422f832e0ca418d83271236237444782e5110d07be7618196815b065c761805703a202b405a41db81fa0bd416a40ad8a56103420788ef12261674368891680af065c105835503f6015c4268231045208b44e5889b015a223c4e788870a22170a056c197139622ac460816302ca054c19381ef0e9a02b43a4804f03b61ec418082ff122e037e1578872815b244c36688ab02c61d343378749015a21cc17f873f03b60ab415a80590b3e234448a88ef122e17f43c340ad826e139c27488ac80af07ec46083550416065c0b280df1136089c11788ab1396244c056888f00f20c9c0f687530e1a1c94027805300ae21cc477872d89ce04da275c2ad0e7d037e0d381fb1182082c0cb816302ca0f642758ce903ba22ac4e580ad111e2f1c06f44eb83f623040cb8079111e164405643d9804a0a540ce40df81be00cc4158860815b07ec460834d032e2e4c443814f123613ac288850d07b2240448580ad10e5037e0ac816500f20c9c0f680330ea619bc430872d0e7e051415384f911aa037c485482b85f20bfc46880bb10e51dc614088d487f309a40bf43d98a3e0d542628136815b0fe4105816302ca01f419481ef0ea61d443868771105602b41ec8ec100a6111445581dd19dd27564e38d72939f0d341118229029e272e17281ce939302d426284708a2714840b28513075e143448d890b1392272a4e6c5dd1d95272e67b80a31995272641881970c32186c310891511aa2a4457485590e11271e222889088d31754214408f80d6101c04784688247048c08c49c58a92270e1dd84290856137c4e0c4790d3d26fe26b843b09751c262a887088a4b149440348f984ee23e24dccba909ce0f424dbc12d1241207e1b7881e936b0dac3734319804e0c624d9c3731dcd26c600e89ee82830dd40a049af8aca3d2a227c55d089d26b60128a4a93570b0c13c49a786e2393a3c7c1870f1e060a4d2c201153d268e0fd835e933f1b5441d499d87be2b7a4cdc06f0b8a102c11249998f7a15da4cbc3df1e69254600d895088630084218446f805211ba4cac37315f5264e2a9854e8f7308e43dc867e871f008c1c749918ab23b42181c3030139263e07980ec90cb39cc537405d888a0172085c10b08351bb6222827f10ca1f4a02ec6ed082e1e8c3d58e310ebe2b54126823500b91bb622286ed1cc5263623c863e8e1f165438745899ce616223ddc5650f7514962928386931705940b18d1e9313012c0218cd0930f0b6c0e94985834e2f224c0c49714e925f60eb88819102074a3c7c24d034e1e3a27ec4fd1cc525e602680491a2511762b3845c89a30d3c297835705da13424bbc4971b8125ce592816e8e231c440b7497183ae07ac410496f8322075c5454589835a162211dc441047525b6329863a92d3011c65b496787d634524abc1e311b114560b285148c1f194c0c38613043b0874307405d80ba06424a8c76103c61c62237ca3f03fe11ba4a4c6150c1a0b143d3480582ca20124a1caf70c2525060eb81ce8da70f9410386d3013924f622f87049273057c297835702ba0d7429a843f17610fa60f1888112c50f761f483dd06c5205e40b8b8688bb11741f38f20925312d41dd45258b7612d4292491f8e86064246fc3150d1522460b281631add22060e882cb16190e3e1f08bd5071d0ece02683b290ff0afc332487584562baa435c2e303a921a62a28a96875b0eb420d47af8c2e1eba433cdf10aa237ba432ce7317cd20b61e98ab090531af4348482780863382410c1ad15162a4a3d6c5550a8a12d404582eb077607843d6481f82ce12641698a78903b08ac0f448198e861d7458247018456173a043c701010d205e087871f0eb9203e3ae8238901b12bc764423b847603b2404c1c902fd145628a8ab48cb319643e54807896a3b22402c0490dc9200e2ca8b268ffb0dac5a047f187ca2fac1038ec90d0a17123f7c1ad0e721d0c2c4c16f0b122a4a3f6c75f034e273c11c47eb86d62fd23f3c6bd0b7d1f4e3c487ab0b5d1f2e22883468f83150c5b24431947e150c0ff848d08622ae438547bf85962faa0e5c1a1034a0aec0e544ed888213b2388c7110b511eee13d8f4a8f731d7c40b47b185ce074a3d6c7870d1d1e6e2a887838a86))))) (q (q (q (ReplayFast.packedGroup 6 0x84246854903a20e143224167832e024c16f82d913fa059c072c1f706be0a1c012828d01ca08420b3c19701260b7c16c89fd052a009407483d9058e06d2078c1670126065c16f82d913fa07444d180f1032e06dc0dcc28901bd059e04980570a06141429181cd0b8608ac0b341b78126015c2818505032e0b7c16c81b7039a065c4fe85c304561bd20dbc19704c2024c0cb82df05b227f4260835e81e3015c28285030a46024c0db835b01e207340b340f181e206dc02b8503032e024c17382e5031a0ee412f819d048e03c44fe819701260b9c1728057031a0dcc2a2832f1cd506de049819705ce0b9402b818d0a060ee4078819d05be0b644fe835f03ba2d5c1348262833b065c16f82d913fa08f40ce82bb036b2a845ab419d8a46147c53683d1003605fa052c19705be0b644fe846b06be0a1c0cb82df05b227f4235835f04be08440cb82df05b227f40db8009014a151411f832f030a07340dc8aa2814b27f40cb82d905be091c12f80a481e3065c02b85070a0214cc078412f858a091a078c16502c635cc0cb809305ce0b9402b818d00ae140428385030a46065c04982df05b227f40b181650bea2244097823d01e203b400f82c3139233a41af81fb106904be0cb816502c6024c1738d7b05ca262c6048c0700ae140428385050a460b7c16c82cb13fa14fc0ab8d79088a297c20d888b1222233c3d187a506561fcc759867f025e03c413d82890c4a0d7c158820b03b504be0b18165003e33a44e4807b1091024e02b819713fa058c0b281d503ea099c14181fb040a085c1af825b053235e404985030a02067415982491ae6074c2a483151e52271c148409380ae075404981f504ce05940b18283032e08140fd89fd042e0d7c12d82991af204bc0da8d73061a0aca0dac98b0cce065c208818d0e2e06d41e983df14be2242148c5050a022434488866d11b50a0e0ea81f502c60594133819713fa35ec7778955066a0ae4140c0390f61099e0cb81cf83aa07f40e74265862a3002118c19704be0a1c10a41f5832e08c4121833503a607740fa423184d2065a0cec30d032d039614482c301d1024e0ea80570126039204bca6d0771024e04b8093032e27f411881f9028e141c0da828905860b440ce8eef0e6e03ba12dc30d048508c604b81970a0e051c18681b5856625540da81f1897613641dc40e583aa0cec02b8507032e27f40b18165160e07c40fd81d303ea085c1af8039062a0acc121857b12aa3c2c6b980e50bae35ec1918d791aee1a54486892f0c3611144958d6f0cbe113c5484217832e083e1448261048507d60cb89fd13ee0d7c12f8289048507c60cb81cf93fa0a5401281f70496090c2a48bb5039d017e114805f03d106d6159895503190676168824b0bc206320b3c5c50b8615642e741598d2a36ea052c46b06bd015e0528057106204aa09dc1cd1669029602b8207032e029414c88c1032e02940ac823d11a20b7c16c813b00ae01cc4fe816302ca35e40e8816706be08a449980e5038e242c38289d482cf058c0b3816505460afc15d89151136083c0f8874f0e8e1d8c0da864704b505665f58056827f0bc4275413b832e0a54052c0a5027d037e2f18246814b04ec0528057032e27f418681f8815b0b7c0ea40a5814a015c05682c1032e27f40ea82df154502b646a88c1064201cc0cb816302ce059444d820f054e07b43a787470ece06d4141802104c2065c13686190ada058c0b2865f1aee191c48a402180420672052c19704d2235405280df0e9e02b206fc8d5014a1d9c0ac88d5042a059c46882a50ec6065c16f821713fa058c1af81dd01bd04fe46a80a511a20a9409f87690ea202b206fc0df115502b602b807302ca081c0fa88c0814b015c19082071181015e0cb80a50462015c132821680af02940cb82690462085402b89fd032e0b7c1af80a5046202b40e6825f1cea095c0cb42638302095e2a282468463015c056833513fa065c052821b045f0a241af421b85b227da10bc2d9048508561218196814b02b40b18165014a080467442118a92091a0edc16302ce0bf42f48acc81bf0be412b40a581be02920e7c26706bd04ee130819681bf080405640a581be02b402b819713fa04ec44781cf11aa02941af81db05ca2d5458388871216144448d8901064a18841568ec10ed620ba0edc8d5032e058c0b2824b048617742f082c51af20c8c48a861d123502960cb82d9039e074c0cb82d911ba0d4c46a816302ca302460380df014a02b44fe80391dea23420e7c0df00ae065c4fe81db06be0b6478c81cf03a5076e1448196839f079408f80ad00ae065c58382990a46144c059884c8277037c02b819713fa058c0b281390b4a262c09d81cf05120d7c16c88dd01fa21cc187831712aa092448b8d7b0bae1a546bb41cf832e04e42d2898b02c605946048c0701be0294056805713fa23540e782d905ce07341af88ab054605643b2873f05f20c0417f88d1122e21cc13184e90d4d073e46a816302ca3024603819713fa059c46e82431dde03f46bd8873059e0c3c1af82a316520a0206fc0ad032e058c0b282df06760cd40fe833d11ba1694447898b123603f44398eef055e2dd46bd40a5815a08140e7884d0432226c0568215115607340ed80df00ae065c4fe816302ca0e141af81e50486065467480a51981037e0cb82c101bd) (q (ReplayFast.packedGroup 6 0x9dc34d41ed82c2056c0f641ef805226720f6ca0103da254c041894483db05840ad860483b703e421e80cc839f0b240dcc227039106de1cc85790fae0dfa0dac48501d9067633187a70906109a0ccc47f090a109a0cbc47d0e4d059e19b80ee82cb053c00f80ee82c72214007406180c21cb20acc0c1123d04ee21b8468826b1c641b184d3026904de1b786e681cb0ae43d886b91d8502be3f98e311c7a111413f8a4d157d02b61458261048d029e06580d109c604da02cc0df056606140c3828905262a8202bc205134500860108057092e12646fa40579bfa126c6f640219aaa353424a8d4a8007015c01080030916065c17385e10d2227f402c80a7048a0ce40e98a7d03a9029e01081ef00b20084001848b032e0b9c2f0869113fa0cf4140407185ce2c2202cc021032e0b9c2f0862880af065c01085e10006122c17382650d1d0086001819713fa058c02b805900e2008404980ad01be0b4416f80af014e065c05681630006015c02c802101260b4416f82d901be01c44fe81f70de902be2b28070815b065c14a80708127024c6988d29092a349a049cda3093612646cb402180e21594010819700e2024c001848b1d9201640568ae70a6502b61b9870b08620e4a010c19700e2024c0108549015a09045c5800309163b242848059032e01c404980210a9202b4120848d029e0b644fe80e4815b065c0e7807081270b7c778402193fa065c001848b0776024c764850900e20164324813b058a0ae4161824b015e02b40108e29029e162a09dc071032e04ec4fe835f03ee2a8c1ec413b85b21c5c12440af88fe065c001848b1d9214240388059048e092c16f8021029e0292010c1ff03320082056c6c30ad20804053c19f070a0742052c02501d1024e2f1809280e3016402b80030916065c4fe816302ca262c6bd849b093235c40388d72812703c424f89c080b3000c245819713fa169404980a500b20cdc05380391519029e2c88196814b065c1308093832e0b94001848b023e16944fe8243066e16440e9821f062608ba02bc19713fa2a3c02b819704be029c04982bb1669024e02b80a50126065c12f8003091627f40b280df02b20eec5d483d104ae1d82053c05706a6029404981e3026e065c12f80030916059405383bb02b2037c15e801d0195029e0f18a6d165a0f2a052c0a50461024e0cb805704be000c2458167077618242738e6e80af065c4fe8057014e024c16c82df06be11ac35480030916065c0b284e509c20eec057409380ae024c05640af81e20562056c9f70d49029e0cb89fd151d015e0cb89fd151e015a02cc1970006122c2d282e513fa090c2c881d3067600e202bc057032e27f40e981d513ee0774053835e80af015c02c819704d2065c16f89fd05b20d7c0ee80ad0a8a2d5c0c040ad832e0b7c4fe82d906be11ac001848b02ca091c0568159033a0eea056c4550855015e0cb89fd01260b6416f8056812707540cb826b0bae09240cb809313fa0b640e6835f044206da049c2df066a0d1202cc19713fa01640ee81e106be0b7c04980a7866a09a410a4093815a065a02cc197043601640cb89fd08d60d7c16f8aa880b3000c245819713fa0594049813b02b2178c21580f102ce11e41b18059081a029c3cf83ca814f065c4fe813703b609a41a180df05be0d9c1108aa280b304ec0b38165000605640cb8059026e006c134834300da037c057836680b3000c0b280a700b2370466688ad0782103c0fa4167832e000c245816502b2178c541405982ca059c24d8059196d059e0b28cc700b31a5402c415982b2371469c849b1b7905660ac8499092a34da0acc9771a7d04ee001848b032e27f40b283bb1752074c5ab81d105be0d7c11181db07a2139c30480f1027636ec0b28499168e32da09dc1651b8a2d1c66440f18bc610a2049c0030916065c4fe81651b8e34ec24c849b1b8636fc038c5e31385015630489c0800705940b380031b6e06d40cb809305be0b644fe805500af0d7c0ee8b57036d01560cb81b500ae024c17282e701e20b640388bff032e097c0dc84bb09ae39ba001c19701260b9c16c80570bca0544172807117fe03c409d81f10006015402c8695032e024c17381651b75016643b88f500b222c202ac19701260b64001805705ca0b9c078813b03e217940a8807117fe056402a8407016d05660b2815880ab21dc47a805510a9000e0da8057032e024c17282e702760b642f2815100e22ffc16f82cb13fa000c0b2853f17462e9c65b8ccd0e1e1a5440a880b10ee1c7c3ed810f0422075c0e681dd0b4e23241af832704260a8c12f88d305f61ba43a881ed00e601e413a88548423015c0cb809305ca0b9c078813b03e222b42d981d080e3015c0cb809305ca0b9c078813b03e206d44fe81e3003601c426e84bb0bc609a43b0820b83a205fc1238553173507ee134815683eb2294421886e83e313641db84bc827706d4078819701260b9c16f82d905ca015c4fe818d03e20d7c12f80df057604ec0cb809305be0b644fe81f106be015c17282e701e206340da825f01be0af40e881e317fe032c00e81b483e306d40ee84c083b7006c1fc41b784d615540c041b582ce06d2061c79308b60a640618156836b058c0b28d6c831b07c40c64199832e0b7c4fe82c103322a8a0b3c0f1032e024c16f82e513fa059c0a7829503fe) (ReplayFast.packedGroup 6 0x2edc04d40a582b6002c06181270f120bc400f8a4906ba05840ae835706c20d3c0528ad917ae0a1c009801515ba1e7c60e40a582b6002c061815f053203b422085dd04960b9c09387851d0606543c087311c7a1e24178801f0012055c126836b1492072c0fb80a51756098a052c1f7001629240b0815d0f3e1c645f281d7014907de0058a4902c205740098015173a1e7c5f241cb82c205745d98be3050e004c00a8bbd0f3e30920cac00b135a29245f48c3717663102093c00b02b60a640af8a8701d9002e0058c4481fb08f434d40a5835605aa019c36f0065026e00f816102b624cc15a809a813338f410b4033861e106a005c00b068200cc62e405182c2056c4a5807b13e500ce04c8195039600940ad815f00661104076827b00a21d5c5388e2680a338c46158a8518d100ce29c853500160d0404c839f03ee149c0e5801f07de00941ae836103920b3c019806502c2056c0ae815f06fe0a9c3c28e57014a116c0768a6b12ba2cdc4e98a2704f60864028812701fa2e1a052c1cb004a002c0ca803304660d740ad815d069e057c05242a786d60bea0fbc00b006612bc258836b02b6057c0fb80ed04f631cc4018bee83ef002c0ca82f70065072e00581950066056c0ae815f055906560058195006506860b0815d0d9e27444ac8053153902660058033013206560ad815f001203a45e0841d04f60044032836b02ba033c126817b842a28aa04cc0330016056c0ae815f055a00cc005815b02ba057c04c8025001608cc1ae834f05421e4c2ad85db06ea08cc1ae835708761a6c4c98278814b0a8404cc2a901d900ce005837504660d5c1a7802b05660bb42ef803301320a9c2ac835d06ae153c52d81f68133002c2ef837506ae0d84012855f0a9e154c50781e915ad00ce1ab802b04660d3c159800b05da29ec22d844105960d041b082cf00663b241e9837b0f0a395c04c8c6f1cc630aa04cc5df06ea00942b2820116c2153c0d0817b039500ce0058341059e14e429a839f06ae00ac119834f05660bb453d845b01320dd4293815b02be0fbc1808025014a0bf40b0815d0a7214bc0ca81cd001e1bbc02786cf079200ca180c00b069e0d5c119802b05660bb453d845b01320d04293853907de0b3c220837f0f1239cc17e81eb18de2954615409984660d740b0815b069e057c00f809915650bf616785390a6a0e7c0f68bce83ef154c0fb42a7801608cc1ae815b069e057c0048bc101d2116c150423b8596122c38741f18df600fa0f7c0150356058e0ac817081ff208c00a83008017002c186400d856e1bcc326400b83de0ddc11985350a4e056c0af81630016056c0ae811905d6056c0ae800b01fe046c24581190596007c0068009128e07bc1bb85270a7214bc1b084b70e0e07c42a18555059e173c11d82a70b820ee40e6871907a10a9e0b0815d06ae0d8440885bb00d617ba11dc3610a72173c2a181ef0f8216fc1e981eb16f21e143c48e571ce608ec61b89e1183908ee0ad815f04762f820f8c00d020d03fe00589470ba207bc1bb815b02be03a407586370c5e03fc1de82a681ff179429a835d0a720d842a385550aa20e7c07f41c3963a098a005c23303de0ddc29a852702b6057c00581638636162a005c23305fa07bc0f8800b001a0094296823305fa14e42aa8377059e1e6c1e98b790f021e243988e731856166c607400b8a7214d40f7837703e20e7c2f2835d02b60d840af80e901d60a7c317800b0a8e155407fc1c30b9e0b3c007816102be05741ab85390a5e0d84377804f07a207a43678b3312f62cc453385710e45002e0ad815f04660bf407480eb0c6e26cc0ad815f04660bf407480eb0c6e14e429a81ef06ee07c41cf852702ba14bc25c8ee500160b3c0b1886d11ca03fc5f741f18466056c0af832101d20a7c329855b0aa207bc1bb853506ba14e41b083a10b1e07c40e043218ab6154417e800d1dc90c6e29a852706ba056c1a7815f08c20a8401280ea83df0c3463282330a6a056c0ae853902be3174013879101d203ac13d8441063610b420b87ab0ebe2e1c165811905f20bf44ca83a903dd0c6e2b5837103e208cc0ad815d0a720d840af80cf049a389c3ae8e890836122c08d82fd1dca174c2a88607137a072c2dd8688862f004c10a430f800e1eaa186c2330a6a14bc21f815d02be033400e8938860308543ae42fd8a4e134217dc0070d6d0be6293815b02ba14bc015811909710bc60ad815f05e107fe1e081fe85ef05740af82a8806705840af8a6712f600cc4ac42cf859e317217ac16102be00bc016893485e30a6407442d58c8e1a1a167c39918d10b162f882bd8dd608fa15ac1eb16990ace0ad815d02350ac65bc80070f110abe1ea8b78855b03ac154c41d01990a9e293815b02ba14bc08d811905d612da0acc2150e71000e00181588183000c0604137800604da152c00307990a8e001851a852b000c5fa429180063902145c0030ff90a1e00187ea8507000c4da40b9800602e2140c0030dc90206001808084eb000c412426b80060fea133c003158109960018a3084c7000c36c425f80061b5a12dc0030db9095e00186e08483000c55a423f80063982118c003100108be0018e388437000c2a0421780062e2210ac0030dcd001e00180068427000c33b421180061aea0ffc0031cb507de13c869a83eb176434e41f1803a))) (q (q (ReplayFast.packedGroup 6 0xc7c13e813e89d71a0c42244e986de08c2260c45f0ace176c260879289cf0dac10d41cf84ee23641fd81cf0c25134e09685f689a3150c2a486128983009c5c185e7132e065225ec4d702d50d761ae83b88977137c0b5426b878209aa25cc0271cd502462038090895f09b40ab44a38ab615444c2433989c610fa166c26d177d0a6e22287f7070229142f582cc84131a8413c41a5841220ec19c81a483fb15940fe829a891b177c1ba8aee88ff14c478044738a0e2c1a043c0430146021c13144618bc20a82055c1390155115e2b3845708ab10ac227c4271e42100c28184d7170605aa1a6c77904431ecc223403183ba2dc40b0402f84420d6c1a681ca805b00bc0168031126d1126241898c887b15843f344378b2a08fc409870e8863150c1dc8ec9159213642de82f30d7e1a1425d42a185ce092e12482a10495105e408806c882b176c2148427093a112c0b5440f8a22080a048c0910d2d0bf63238b1b042d0a8615c82fd03a90a4e15c82a1069209e2121c29305be090a113c01d136206140c3822702c10d7e1af818e87f7007447c422d845a02c21fcc6bd13350f9e5a8805703a10f7e1cc86f113750f760458971070d0f66013853b01d60ea607c83a8879b1cd406842d584fe0b521e5c5450a86116c31f40e381c604821d8cb0109660bac063811e873f0bac5f54393896a2d621aec00906b90d8e2a284b106c610aa0aec54508b605743c9415f88b2057a1c2c4a115050dee22d84591c1d0d9e100899f135d0d8e2a284b100aa10a21b0c47f01990d7e03e803e86bb04b4047415f8a8a10ac013815e86af17cc5c240f1838e0154078434f86da0f0405c42e98bc20ba4072857a8167088c059433b86761a9219ec33d0d850d1619681c086830c1c1718160867f1754239433b862a23c219bc01f141d0cd626f840902d502de20680b684cf1254133432f87ce1052194c1dd038605fa192c807070e12d45af409986d6026455f4323808a209a190c1d515c60bb218dcb43047d0c662b187c8861f051c074430d87323722180c36d0501059e0b3814e84c32b842bd82e50b22098417ec1d3066a00e217dc50308290be62b5833f0806140c0b541958aba009c3e486c508b20654227850305e2100c250816a85ef141c28681c685eb176441442f1884e1dcc21542d186a60b0405342cf9d620e0202cc5c9094605aa005c00b00b1015e005805680ab002c02a42b580161a7a159c00b1389039600580e4855b002c2fa42a98016194214fc00b07b909660058258847b002c2694219801615f20fcc00b151d07de00581f883db002c1d841cb80162a8a0e1c00b16ad07060058aa08347002c1974039801600e20cac00b063105ae005836282c3002c1af415f8016150c79085030806109c224858682bb150c012829f034618fc2bf82c90bfe120c332415b8016176c7648ba908560f8c33940b780c602da0a5c14b15f9040e1b58102826b0f5479e4127834e00ea081c0070fa503f600c81348187110410940bf8bc610ec1368614814b165410d409b84da16b2035c0170521019602385970fd101462f082e7049500ae17382d08017002c4d680a51856030c015809b181d00ae015800b135a0d740ae836102be05a40d581c100a20194035803512d6040c4ba406b80ca05840ae893b02062532028c02b03560d8400589ad06ba05a40e0816100d600d441c805080d7057c42e8051842a002c29a852702b6057c39c87430322063c13d81eb03a2075c0b5824d02ae037c2c5402b801626b4524835d02c205741b0815f00a228bc0e0802b0032033434d806b0e3209340eb80bf141e009c00f8bf3185e30543e38bd3009206ac00a8897052100ae1b0800b135a0d7451781c100a229240b0812700e62eac0158baf185e03f460a80a3035620e40ca402b801629240938073175628bc4d6835d02b60d5c1b0834f02be0d0401380e904f600ac56e8ba517420dbc0d580150385065601f86f704bd00ae09380a30026056c0af800b004e03a413d80eb08820d040f68a4900e62eac51789ad005607dc61b836f04ae00cc741848b039606520fbc1ab03ed00ae0af815b0016009c075844106823074019848b093200ac1738c2483ef3cc40c841ed824e002c5178051135a29240ad815f17d22fcc5ce81f717ca009c05181ab01d200fc13d86fb123d049e02881ed18ba007c1b8812683db002c5178051135a29240ad815f17a62eac5cc8bc517860d04013801303562f5c074813704f6247a0e5c2e70055049e093800e8343012424c8032824f056c0af802701d60d040b085390a5e2d4c49983830dde2f5417c81cd0792068207ecbaf002e305204dca2f00150146061809b02b6057c028827b01da11041bf8789050e02960058015145e303a04dc15b02be014413d80e9003e2f3a028c051001626b4615405182b6057c04d844101d6007c5e7809b088202943c48b7906ee14d429c83a1001626b41ae8361145e070402881ab181d02960af815b001603b45e08e7301f9026e1bb85350a720dfc3c48e731c56029404d83a102c2056c4ae8079144d026e04d8bce814b026c5e7853506ee149c052846106fe1e247398e2b03d6182c04d80c306d6002c29c8049024e039c1d081ed0cd62d840088006824f0dac17a800681fb38ac0f580fd03a9030e0058a4917dd026e0ad815f003e) (ReplayFast.packedGroup 6 0xde156836b06de378c01b86ad001604345b4810900a615646f2813b0a5214c423d847d07a205dc2b8413b86d637942a4854306de378c00582b303da107423b8949081619742b8405386d60dbc6f180530276147c25382b480a70dac00585290a6211e423d847d07a21314029815b8ae2164c6f2405386d60dbc6f1810d1bd6014c00583bf0a7a171c56485a90b1e1f7c2a283630aa2204c2148d491bce122c322870e82770dac01b86ad06de378c0848de900a6002c1df853d0276171c20585a908ee1f8476480f10ebe16cc6e481d50d5e0b2c7318dae82770dac1b78de3006e1ab40848de9021a2da46f585bd0b7e10041db81eb040205ac0788daf027637246f3827f0d2a1e5433c89188213114c2ed844b093e056c0e183b716ed00de005810d06de0dac01b850b0212171c1568de316e21b0c31586310896127c0ad81c303da172c2b88de482130ab40c0850b021a1b54029800b077e139435186a903e60d240844181821a0dac6f586d500a6002c0c08de70d2a22cc450892311ae102c38085b10ab2232c0cf818b1b5d060608686d500a6002c1df818103e70dac29e80010a8615542a885131bca1c440d688bb1b5d0606086850b16e2042201bc053021a0da41b7836b116a0b5c4988037124e102c38082ad0ab237ac6f186951bce175452c4037821a014c45a82d712620dbc1b580371bd6378c34a8de70f9a043402988b505ae24c41b580371bd61a6434a836f1bc6002c45183b703da107448388ed12120fdc2b9846d07361ebc217403780a622d400588a303020edc0f688ed0ae600dc0118aa708b221ea01bc063006e21620c0c053116a002c45186e300c621647648383006e23b2029c2ad06d60dbc6f1844d021a06045b481d703a607b4280836b06de378c258841d1bd6002c23b834d047a102c66981d91b1207cc5ff84f307fe379c34a885700a621e20f9c36b06a60c140f9858d1bca19942b8418186d604346f581d700163b245d48b6900aa074428481c1047a05ac6698b7b03b236241b5836f1bc60da424f84690a8a379c0c081a30d2a260c1d0822d8aea215a0e0c36b06de11346f141bb840236ba0bbc4c5159105d62ce88ae80170c74156836f06d6378c22d8de90016144c0738dc902ea36bc4d4836b06de378c22d8de90016144c0738dc902ea36bc56b836b06de378c22d8de90016144c0738dc902ea36bc0128345135d05d60d38001038209fc4b740e78bc60aea005c36b06de378c22d8de906d206ec6d781c102f205dc0ba81e3001e002c66980e7003e372467f822d04fe028c41f41c186d60dbc6f181d303a20b2c0e081eb1cd237220ddc10d004a06ec1b342bb8382092a0e1c16b0c1210520e0c2bb05b20b7c0e081c28aeb218c01a88ea821b043430384590cc515c62b8891d11d215cc44f45718ae2225c2b7889c8ae315d42b888e6821b0ab433140d3821a034a334c36f06d6378a331c36f06d6378c1b6836b04b2378232fc019134d0c763268459063919361b7836b0c9a181a328c36f06d619361568de28c93157452d464586d60b2c169824b1b91189636284590a923ca2180c59706010be62b5842705f210aa30cc55d080618641c8451b89620aca0acc01502b106ce28d8625036636d2319c63316cd18de2a989508c4703144ad86228c5f3b242bec4a70af918a60098015198518960d5851a8c4706c42bb461d9b9a37e46fd8db305aa37da30cc39d02d506d623c81b48c2b0b7c0b0461382be11643e48141077a0bc2308c4450fa9181e1b7836d1bd918166dd84951b65143e2a185bf0b82143c361419d88760672300c36d093610da17cc02905f117fe2cc8240895712ac334875a836f06cc0db45fd86da012c10a419d8a8a10a42a8824909d606722fbc2e517d517d622284e71d122eca2f9c4450fa50d6e1ad83b882b305644d0422383a201a411182bf803226da0cec5e3084e037c30882bf0c5e06721c5c56307150d3620684768143007c050406380c61f4218ac31518050b0627a837908ce0d3215dc2bb0582037a2f7c43b0aad17a616f80ad02c10af632382bd0c45065e35e837d0a5a065c31d45e584fe206227ec27f09f916962cb82d30d2a126c3dc458b99c60134679457f808a15fa082c27f020916262cb89808b0f1cec2c44105820a293a2bfc1d900d515f624e816a8af7095425544db873206c43e2829685f3135c5c182f8895706cc00a8170832f18040cb410986e604221fcc4db0d550ac61b582b086b715841fc41a58aca0692043c013010d00c60f0803086530d6c19442678b32099a0a5c52302950866262821887af0dac11f431786d60c5a195c4f507ad0be601482f880b312ac02c410786e6041a0a2c32b028901a600c80688ad30dcc4e6434585760d12275c30b09d50cd6240833485470dac151453b8ac614ea2afc4050b8913fe35e8b2a828b13fc0a2436188f20d82094c2b7025115061b781371675053e2838331022e053a23bc4d90a0205aa094c12908ee1bca29fca6109cd039601580e50b5914e601384028943128421c84248167230c427840d016514d62ed842a8a670e645a284e6816f081c0e880b70139149e291852680d304b4034452f83a61a34272895e8a57125410843d786f20fd41eb452787c62d9228dcd8f036235b2289c36b1b1114363638abc84fb06ac675413f8d8e)) (q (ReplayFast.packedGroup 6 0x15616781908057176c21480550a69002e1cc8bed0189001612a85a480030db4002836b1bc2158c1b68005000236c41b6800506d60aa46f0400180560db4002800b1b9625f4000400b86da00141b58de1004e0db4002836b1bc219340a28f210722100c4ec81c702120492000c36d000a0dac6f0864d02a236c4014856b00020434005863480030db4002836b1bc219346e5845906da00140318d8b06d637840a88db100521934000833f1be21eec47d406386da00140a88db108d60dac6f0864d00c6057c23789511a0202c466a80a3040220f20a8c36d000a0dac6f0802702a2362c1b48e6a82a3018c01589e91c550516002831c80570db4002836b1bc2193422c827b06da00141b58de10c9a05146f9827f1b961b7c2f189d90056071c57082f716250516326836d000a0dac2608de0824b140c25e40b38c7221fc3214005855a0014334409181220ee2002c2ad000901f60b380ea800b00141dd83b906d205142ea815100fa074c275812480fb00141b583b9028a02cc1b485d502a2018c00081d700fa15442aa8de50a2620846d7802502ba08040d2850e80fb00140a2807d086602a203ec1450baa0ef400283bb093a02cc03e8427000a11f40544151880a16cc0e887010ab229620a2c005077205442d9814503a10546059833b028a054a092c005024a05442cf85a311e50546002815082a700141b58deb1bce1a54092815191ee1684491414f85a608e20a2c0b306760014263806306d637ac6a48de70d2a232c0e688e10c8a0b4c2f18dc8824b00144598175114d036606c8144821b178c17c406386da018c1b58de106de37b40f5845906da0dac6f0856306de37b41b4810d02be153a086c36d06de37b40868aed1bea04941b58de10ac6372c0ea81d103ae0aa46d882cb0a7a176c2ea8df31be2398c3aa87590fb63acc34a813d8cfa1b6c2d3410d86da0dac6f081250ac60754571836f1bda043409dc15f02810436176833106da0dbc6f6836b021a3782092c36d0b220dbc6f6836b1bc2158c2f18612821b0cb436f4109890211ec4ec406386de0ab41b58de3016637ac0028a7303d604240868125038e2b8c07380a909021214241843300c6379c0a883a50d2a08b2092c36f055a0dac6f180b3000a131c0f5810d021229cc1dd81d515c602a40a782ed090a0cb4076410d82120dbc156836b000a378c26380b314e607ac4ec83bb01520754571814f05da0cb407c80ec821300141b5836f055a378c0e080a88167001429b40a987720eec1ed857c800b00141b680b308020dbc6f680a9006e0f241b58de1004e0da450740b3821202cc1b6800501520dac6f0836f1bda009c3e480eb071a15741d44109815200141b6836f1bda0dac6f080270f9218941c685490a0e0cd421340b386da0014054836b1bc210241c540a9800a0c7203ec54909a204343064061803e1ca201bc4d909be1092002c0370212194405481c713b201840028b3d081a10d42be406386d6056a030c36b024a02cc0548037021219441018b93038e129c4ec83350bc60dbc1b5807d11fe222447184f902a60c9c03c8467108e1034031857d11520664241820d10be241436582b7088e1edc39582ef05fe0184438407d816602a401b81090ca2080c5c981c7094e276419a807d0106103444688830afa120c44a813b074a224a09dc3f508ce0db41b5856f0656067c1cd40b3815200dc084865104062e4c0e384a713b20cd4002836f06d622f445f887d117213e423383f5016601ec41e840d0afa120c46384470f6a185c1cd856f074a2312059c36b024902a60028109006e1944406820306d602a405981d515c60744176806316e20cb409d88bd117e233443e88b7107a188403d8d090b7233fa09dc0370212001405480b30ca2080c40681d515c60bb419681d100c60dac09d8847111201e420c8cfe8277001405480b303a2018c1b5807d024b0ab467f407d810601f441b40b38152001408481d5029e3b22054c0050212028400281090ca22034101814d064100161038004806b178c1254005806e0424156836b0ca2080c00287c71d9211cc6a4880d1bd627646e482d308120e842438bf9037500160848651000a129c764400580a604243288203160e001411e80b2800b0014084865104062c1c02982ad06d633fc2448125015200d4471807b110502a642d807b10bd014e2068696800b04243288203160e0ab41b58cff00a61a5c01b81090ca20ab41b58cff04062c1c029862f08c620346f58d49000a05dc09280a9027a220c44a803510b612144ec8ec91b92122c169881704f6187c09d863d1bd104f61b7836b027a01ec22388e3120a1ed430b839b0ada15bc1128902824b0ab41b58109006e33fc0bb8651101a37ac62f8c5b06de210442383f505821a645b48856816700dc08482ad06d633fc0bb8651101a37ac1018d4918be316c0f5836f19a6028c420884707ea0b042478125016620cc5ff877d0611014e1b582ad006e04241b783f1081610341e1817719a6028c420884700a6119c0c0839a837707ac1b587950375067e3c6879c830313d4110878a82ef212c47f807b111904ee20a833c821b0c44354410987c60ab41b5836f1bc60edc200803715ea14d421584251bd637a42ea84df1bce1a8c0b586950906243c496861f0c36235c319893080a72144420856f10a5) (ReplayFast.packedGroup 6 0x13141158d8f0f06173c1e9843d03d6002a115c37316fa1c1c11543e584f62062122c629001a091413e80d708ea04dc085838d90321f4c13d844106fa364a13ec00d055a3622122c045009232b20b8c4e71d123a3c22285ae81af0034069c4611af9003600683af04b2034c06b8015048a340a069c00d06e6006472280d7071a05c400a810b01a6341468481ad080105c600a80d7071a0dcc08582451a12156c3838d0704fa09540b8834d0e650e3606b801508c233ec122c28b0b55034e14583f680d710b420980d2801b01ac1fa80d7071a01ac1b9836507ca0dcc085824519b206b43f785870df61f643e98e4508860e6402089610e6615e42bd800c87cb1184667410b874217cc222827f0bca1d7c5c38e89021509162ac87f080d7091412c8045002e09746fb8045002e01ac20483a104b20f946fd440984b23732035c0170bc20b9c3d88ec303ae07ac10a874300d5101609c80ec848b011400b82f280d738ac13d8245049a01aa201c27f02f5065e2b081968803161c3ec87d308820e641ffc5850af10e6e10a85aa86ff08543ae825506fe208a1c6c46106e60e6c67d8caf002e011412e83a11a0a3424383838d1a0d0fde3f783b51c02012423a83f1903214643e9439b87360fc41fac25919ad0fc6230839b199e035c3148049042a11d41da88190fa6146466d43e586e61c1c12c838d1bf10f663f283c9849a07ba1dec56106990a5e23a82630fb20a5a1dbc24d0779035e15680d6864f0124179c1370b55035e00a80d682b308645b7837c81af035c3f8815907b10b762c0817282b3035c0ac87f108c20dcc52d82dd1bd233fc1da8dc885bb3b9c115c4cb0cb201620acc37301ae296c23087f102b2372412a832719a505661e4815919bd035e00a83b70ab20fc42b08beb040e0f9406b82dd05e607440f4822b0b850fc61e4856104ba344470983b508c2375a1ecccff057637921e4c045009232c21dbc461076d0ef613d87e4876f00541d78559076e0aec67f43b79bae00542b08e13076a344405bc01f14e60f9405b43b580920e821d7c373066d0eb602283a1842a17921cdc017018216aa1c6c255064d0b5e12a81ee859f005415dc04904b90a866a581cb0736039411282bb0b320a846948d2b03da0e3215dc2a10a92358c2b08d3106ee35a416b84451aca06b41cc84ab1512182a150c2a1074216641d681ad059e085c718854915e207cc15d43ad8ac6355a1d0c5631ab50e362b08d2e859f15842b18d588583158c6a442a18ac63492112c0e50396352c1d682250542165c1d082171c7a15842b28d3d088a1d6a150c5651a71097610a87ee80ab1114057827f05820152112c0e51a96072c12e83ad044a0a8215dc5631a850a866948d210ac215942b18d2f1a3e349422280af04fe1d5c73182cb05421e143ad42a18a923a0c397425d8542072a072c1cb0ac2039412e81ca81cb0eb469180e51a960aec6a981ad1aaa0b3c6a042bb9a46072c6a58597071903960e580e504bb159469940e5839615841d68d4b03960e6c15d80e5035a350412e8d52875b0e6c6a742bb8ac234ac2b18d250576159468f42bb857634ba1d2c4db042d0e862b285631a690e6e2ac81ca85431524150430b817e1f34064830b10890e362a481f28717011c65d4285850a09d2097c661152204ba1c1c597042e38f41cc82ae86ff17b4148436f888a00ca1b5c36b08350db653b84e686d73a0c11f436980960c02146c82304db08543ae420184262a0419e41fd80960a020e5c2cd004b00941d7863503fa080414681ca833b09b40ce43679036085a166c2cd1a650d367188e3d0d7a06440c7827b03d60df441685c4869338f410b4145828a109a1a2c505016505660ec8158867b0ed474f825a867708544074167804e117c49e833b0806117407c816707b10cae220832a8677117c01385e6859b0b34691432b853218fa000c0010bfd0566000815882c700040b142bd80020af2193c0010afd0b1600082c48643000421b40878002021a17ec00105f90c6e000831a82f700040bd40a580020292035c00100d503fe00080fe8007000400140c18002030218ec0010a290c460008804852b000414a43098002200a148c00105210c1600084928173000405c42638002098a12fc00104bd096e000825a84af000412b42418002090211fc001047d08c60008230845f0004117421b8002086a10bc001042d08560008214800f000400342ff80022d2217cc0011cf10bde00a828180020a02177c45b06f9067e13d819e85af00046a38d5b1aca09fc22280af035a01543d183ad042d0b3e2cc820c83df00040f742cd844a352a0f9c00104821cec0d5801503e62a240b842c18f460eb215dc0010b2e136c10b42ab800217fc73982aa856f0004316417588b205d2159c3711ea10aae39d859a84bb165c106422d835a0382112c0010b2e18b2110c1ab041b09fc07041f3835603820f6c3990131071e222839916161d6a0e1c2690486089a0e0c3710971038600080e08287176c2a9814283773a3c3ad41b7800212fa0d2c647036d067e71e8e3106fe2fc40c841818aa2175412e417784f60b320bac5d5004e113c155415d8bc6056e22c802708a9054e1e9862282a300042cb823e828b158435e8347090602ca092c9650065043620084ba8213116421240b1800227b2031c6051b61)))) (q (q (q (ReplayFast.packedGroup 6 0x56e16e815b0bc60eac13085e308b2009c36289d9057a2c4a0adc56303fa176c0ad41fd83fa0eac1b485171a1233ac1108cfa82bb158c0ae41fd855207f20a2c5db028907f60fe836906020eac071858a83fb07f42cc8dba83fb07f4678425d8ba20972033c04300cd06760ce830a85af0b642f441978bb2065a168c2c705a10b161aa8328857b140417d408f8012023a14bc5db08ad02fe0ce80be80bf0c4c02f40ad8bba02b2028c16900a109762a9860e839f15540e7425380960dfa128c49b04e907be29186b2835f013424b833c818f09fc0db82ff058a0af4070825304a20c7c27b81af0a1902762cb821703620ef2028c01500a2027400682d71bdd014602881ef06ea031c006822500a20a5c0f7837505e609720f7c1ef001a0a5c6f640c78966031c58042dd8ac604ea0f7c01503de0b5e028800d0b560854103804d05ad0a5e00682dc8047008c32f820707d60c0c5ad41ef80a2027400681891bde06b414b8de103de0974112804519aa0cdc0e283a30732226214bc09d001a37bc028865f052e335216ec25d07ba013411242d7870e089214bc00d07ba0bbc112429185d6089209fc4970449042e2968dd2813b04fc04e40c79c8a031c799409d802a00341128051013a0a5c230856d1b96081c5f5848d03a20b2c1488866813b02740068225021637b214bc04d07350a460eb82dc813b005404e800d0522089204ec09d052e0034028820703a2075c0d589a112e61ccc13f82d685bb095416e409d801a01446f0837100460fac1038e4f03a22b8c49f809c85e7011419b8cd485df011417942d7877a37ca14bc015001a089414884611b9509f6025804319a90806164863a83df0f746f741bb8b6e1a42037c5d90d7a237c037419586921842071c37509662bb41d882eb01c6003a028c00d00a2089409fc387011607ac03ec1d713f10146006819500fa0144680804d002a098c0d58d0507320a5c1de8d0880a3065402881ef009a04fc0dd827c827f013409f41ef832a003468041bb86ea1e8203ec19500a200340dd85df06ea03ec01386c508b212a42138e4700f906ee686804d035300541804195802a06520cfc44103750656028819f032a01241318e31001a06ac578819104f608041778df2832b067c0248051032a06a402483008353098c71885df06460dd400681a90f2617bc2964195833e012402885df001a06541ba855914b607bc12a8de6833f0144006819f0092098c71881ab032209ec1ec8dcb04030f542cb8200833f01442ef800d062a0b5c0cf83238ac6056a18ac5df05ae06546e442d7809207bc12685ac85771af42b0855f08790ac6739875f09f906a670781a91c19067e15d8dd680a3005402840cd8efa03320b3c0111e99058e02b886b02c101be35e85d905ea0fe4345405182ce0034028806f12f20ac2037c97900de385c0d681631c360ef4131416380de385c4bc81ad04c6058c7188af11bb101be4bc84611bb2095c1318e571c6213f470d855b06fe386403784a3069901460068051033d0ac62cb82a2833f3404085c04d0601035e13d828f053a22040ef816080a3059c143879900a2042c0cf804904c6003406b85610561035e145866705ae035c3f78e1c81af012413180af190e035a16bc7ef1bb5042e0068167050e1e64085819f87aa1622085c0510092098c333810b033e156c158c1ab069901be1ca82b1054e0f4c220806f0b060d1a0cfc0491b96067c1bf8e1e833f0a2c3ae86031916035a085c04904c6174c2a8810b0ab6194c35e83470c7611040cf410b85161d743a18dcb09fa37ca06bc28b0ff21d743a18049088a0dbc24880d680a30a2c3a180490bc20b9c028824904f6093471581eb0215059e006831512f2059c68782d704ba34620b1c21502c50b5e1b889790c92118468d82d719f9059e006831512f20c9c0068461064603ec2fe82bb0e861d747088ddf09fa38942b38166864f25e423083270bfa16aa193ce0b1bb20dc4324837f1c310c8e12e8e1682c71d0c0b14315801a0c9c6808291809a0bca13eccfb05ae341a0b1c1ad03220edc0b141a9835a2bc209fc5e105ce0f24124410b92820a4206bc27f15e2398c56a8627035204fa006c2590019019e00980a3073206c43bf825e801b035c6c680b704b2035c006810b00ce3532085c10b001a035c13e8259197a339c00b804306e60dfc1d0825d1abe35843838d5c84fb003406b846104b2351206bc27d01ae019e494839300ce022a0acc45102b108ae13d83f481af035c13e822b09aa13142308d410dda354c1fa828396de0a3c0b0427d84fa007c369427d862a035c13e810b196909f608580d7062a118469083230026035c18a827d0dda0a0c00383f11a5d0a6e13f829a862b02dc0858314864b1dfc3c0431581ae32ec085831504fa035c00b832500863392192c6ed000e085412e837f0fa62064220827b1a9e0dcc3d0837d1acd0c5608580d708c2350213ec0d7021608ae1568d4882170e1c04583150649035e06b83af0455035e06b8011158e08aa06bc27d001a035c0228cc281af035c085800d08ea08541c6427d845609f40088ac684fb08ac06b800d071e09f46c4438f801a364c00683ad198509f62b3838e848b0d4c053422b84fa035c115824487eb0dcc296837d0c9e11f402c83bb078a0ad2115c6ed001a0dcc6c985c90a5a) (ReplayFast.packedGroup 6 0x36445c68d95103e348c1ae82a700d100fe0128d6d0c52330c021812f054500f6220827b04be1bdc12d87030146021c1bc803d007d062e2b086bf0a4d00f601e818b01e61014042408784f6010c009825f0dee028c1548087031604e44c7803a832700ac16a40bf817e00ac6c682851afa17740c9824b059636541e08320850b15846c18da9050a17740c9821b049634b474482cb0932106c14c84ed06350b566c6823f9b2a14ac6c540bf817e00ac6c68d931b2236546be812f014a17d47478d23047e2bca05fc02b1b2602fc6c681951b150a162ca8da8847f0f4c54682a7077108be10780568303090410b8e731c7a1f140a9413d87320b52073c0291b1100ae0148d89005609641d6802b825e039c2b085db004a365409e832f1a4600ac245818108b608fa0c0c3ab00520dd46be8079065200d209ec5db050a362a073c0e7025f16546ca40e781ce0f1c09785490baa35f46c98d951b2209fc34a8217045e38c43e78eb31c5607ac0e881d503ae0b2c09e412f878e039c1ba8d7d1b26365413f8309050a348c6c5851b06c6153a073c025005208cc1db859700f215640c080bf01e2039c09785e30bf50ede119802500520edc03c8559030208bc7598d951b16364407880350d2a2492097c5e3025e02a42e5857c878f00946b643c19a4612646ca43b78bc60a121d8c04519c907d635e85df03ea10a21d6c5df1b160ea62cb8284817f165c05f439d9cae0f5a02cc05907763b241f1823c873701240218cba80cb0f54032438d80920e321cac13704350e4e2cb81948723011c657436d8b2a342a142c3d500960a141b64077807e01dc5bc41f583ea1384434438f892a166419e438d808632e21c5cdd50f42373a1bfc375141d06be1ea8597035d0dc600c876d13561c4a055c71d1cae02aa14ac04904b61c6c24c829500d600ca055ce8305a612645d98b870156043a07ec1e501f90d9e26f83c6823f12d449489b9023d00962b28024854b37c46f78df3088a17c20dbc445054a06dc2f583668297140c0a5436f892e0dba1afc3990a7d08fe11f8e5705a62e1c277831a852b0a54264429f853e2b2a1a6c08d00d10d260a682ec8673101c238432f896200aa143c2870be50c9e2dd832686531c1c16583211b210c9e267852e8647011c009833c8553010c154431f80860c5a161c375066d0256258812d012a046c207823d098d0aae22d8534854f075c15342098e261db41618208815709ec05542a98026028c3588262849f004c07a40bf8b2a366a03cc0bf1afe01e42308d9a80f3165403c41c78362071a05fc079017e35ac23085951af502fe05f8078835316546c34083808a020a05fc595001a365203ccd891b1601e405f8d811ad60904739821b1d1e13a43de81a91b0a15840a9c39902a506a66c083a51ad502fe6b680bf1b260e946c740bf8ad212bc2ab408389320dba03dc3990362004c1af8b7880f335f403c8d9d1aea00346d3823f102600d407882cb091619fc34980bf055101e66b681a9038a363403c80b719d501e60398b9300e60e8c1cc81b113e601ec0058a6903d601e41ed81d10842252a03dc1b1073201cc1e9808300f60ee412780531295054e0a98b78835303ac0d442a986423692153c3bf01710a7e57c8060849f0e6455641a9873206c40c98da104c20bf42eb8d9e823b004c14040f587320a9a020c027055201440208e090b3200541b88281008e0aaa020c1a9055200540288371063e15740d5810515e21d0c3a086fb1d1217f410a8e57008e2b541278323064e2d7459c846508820e447908395073a0a7c02084c3023a03d2193ca0f19b90c8e5078cae863f0aa400a81890366008c0288af10e8639cc2fe80011a150496025812506790c063d58b388557283c66d42a985520bec011836919e104de0268136835300a46c681a900460144014830105563472180c01500a200a402582810b3237f20d4c02906e206a4025804715320c045078cc8860300a41b8846f141e0c0218cc1470231099e1e08266852f0a5c06843018096011c65942dd8b2a37720bdc00314c605ea14bc33901950a362ca8df484db1d7c4324029805211643824175809a0e2a0aec047060104ee0d880b08213006c74e40ff9986011c6c540ef84de0582014c1c1005103ae25880f08053057409d8029019f0ab46e54029819e04ec156802901ca0aa418f8cf31a2e0b4c0138319052e259c28b82f8805300a407540cf8552033a075c13b0645033e22c8027065e033a014c459004e0cbc01482a9019f033c2508618819f009c2b1829702ea116429c853b0752179c07580ef17060a4c0848113019d00a6156856302760394024801500520b4c154802702ea0a5c07f828d1c3d03fe13680ff1b7d09b61368e628053005415680e5009204ec01482ad05ba0c9c6e0802704aa0a5c2018e22805304ec01489af134a09ec0d3867104aa0b74193c2ad0ac605d47104323855a362a00bccd5002e362a18fccf300a233b20cec2690b59026e04d819c862b35b400b8cc4862700546ca430b802632ea181c0e114c606da0b3c013198904ee1b8816702750bee00a8d6c85e7004c65742ef8026333a0afc01319b9056e0098cda8277158c09d83690756145c10d879706d2056c0af831912a20f4c0328cae837306140dc8186857b154c700422183c60ff20fec26f0ffd)) (q (ReplayFast.packedGroup 6 0x9ec13f820704de05fc16483cb1a120e0c15e409d8006154c2aa8375003a027472286671a0a2f346838caf0b2e062c063848b03ea342204ec0030bbe0ea2038c003005e0dd400e8dcb0166027403840b38aa637bc2aa800300520fa413f80b31be502762a9809d1bdd01c67228d00805f000c014802f1b9200bc00180e312a200a41ba801d1bc2334c0ba80db19fe14b40fe8de8805f00bc00189510052372c66780d701b6373c67d830d05de06c4112402f8006177c1ba818900e2035c06d852d005e0ea46828d09027a341a06dc3750255035e246800280e3000c0a085df031212346f78561040200be21d81ce800701c401780031b9900be038802e80cf0bbc140402f8382000c00e80d71b960dcc0178e4519f500be0018dc9005e15542a98dd11b9e0c340e381b100ce374c667822b032100be00e83730cce06244a880db07f600bc2b6838a81b737440de8dcf038e042a06bc003003a035c67d817912a2333c0c58497073e350206bcdc90422035c24b81e30116350206bcdc907aa012c2cb8ac304c903166e48cfb199e01ec6e740af875609f41c8405d87360ec465740038382000a005c02702a9000e00582930006379402e813b19a5017602385970239000e0058293003a06246f0800312ae00bc1fd400380060fa413d827f07ea37a2001cde506e606c400e8b61158e33fc0c48cd3005e010c0098003074209ec6f480af0116036a005c05d00160a4c062405d80ba0fec4ab800b052600740c4802f1bd902be00e81dd03c2058c13780f7030a1eb4053402f805e072405782d080bb002c149805d018b37dc0d88597042e38c457883bd1bf50176149800b1bee08cc0c48399018a1872005c29300ba002a057c2eb023d01761fd88d912ae01740ee81a7003a06242cb80b103d60e1c06b405d8ba6007413b805d11b207741fd8957015e06246f9852501ad02be2aa810707f623640ee89570aaa02bc14d40d785a20722057c01d03120274680801f02a209ec06b81c8813b019c66a400b813a0a4c057800a82f3151c72240af830e0e0c0cf80af02f1067e00e8d090b2e007c10d89d712a207bc66d41879c0237fc13f8597036d002e04e8293003a061c10086ed00162b1c684400b813a0a4c0c38201033e065c3d681e312c607440f5800b098a0f4c2184197832e08066f9813d1be1067e0c3801d12a209b40cbc6ed00ce336a0c3ce01026b1bb46f7409d852604d404e80c48277078c0e881eb0b2e04ea0bcc597042d035e163830f05a10316149818701660e8c06284d501ae0fd2062c7ad003a2d8400e854703620e64062827b01b7065c1be820101ba0912062c01d110207840bc817d14a2036c05340b3803a151c72285431a0202cc0f5820500ce031466a8743033e08620c3c2930bb200740c4825f030a06e416482c70f960a5a0a8c9b112a200743c781dd02c6081c13780f7070e029a09ac01d0426165c0a8821b1cae1e5c0c385471c8a34141088065026a125c66c83bf0442353a109c01d1bde2b1c682829b0f5a353c02482a504f60d6c1fa837d07a63364220801304250a961f48819063e3362151c013000d09b66f9827f04da1fec15242018bb2080214dcdef06e614b2074c147003e03a2100c56109fd06460c8860b0e7a11043de83fe80bb155402e41878d7a15842ec818705960802059c6bd0bb20aec2e2847f07de1424059420184722e1c126827b030a080459542998cf602c20dec9b1013e06f2149c09f0aa626c40dec1bd02c50a46684815b1bf609f42a0405d84fe0174222826d085a1fec4a141878d7a176454a806f030d07f613f81fc850b10f415d870084eb05240cd425f84de097c0c1802f0391097e0ee803106822a5212dc0570b8906f60ee81bd15fd08fe1f1810c847709fc2ca822c845f00542c38595048108960518325055d01f62c882e503d601f40e941ff8b220b94097822e83fb004c0bd41ef808e0c5a0dfc9b1035106ee00983108353015c1f3819583aa07740c9c2e102c1062e02381fe827f011c13340fd8bba0b5a069c025052501060b48040819300643b6409f837e07f2049c0f1047600d203cc44505620c0200bc01719d500ae28f81ee802f005c6c482ad1b160da41598628802f00ac6c68025002e35b201fc59502e1005e01f801700f2024c04f8597032a361417380c8813f165c04f40bf8756122c24b822505d606ec1c3409f80960f5413a83ab092e08941c381eb013e364a049c01700f2034c1d5824b07aa096a03cc3ab047d005e05f803f004a005c1bb809300f2362c2ac83730e1204fa049c0931b363664222827f05621eac3fd841b0c4e19d433c82fe81271bb46c9403d807a1f4a00bc03f0ba20ddc015802501fa01e42a88653020e35fc13082cd012601240c58017098a0b5c064418b8ac20cac01940fd9b1600fc07e8192825f0b6c55240fd8b9213142b083730e0e062c097821b063a16d413d84410ba2190c31f8b710caa195c07e8160832718a40c980431985064e0978540827f36140d48170807f00ac6c680251ada064c01f800d04be35f42f08261027e084212fc19307aa097c6c8829b1b25097e0c983d5007e0034125825b97c211041be827b00960f5440c87971d55092e245849705220bd20c9c03f017f00346c540878faa3a3c2cb821a807f00ac6c680bf032600fc2e484c5016a) (ReplayFast.packedGroup 6 0x20642fd827b0cca0f2c04081530579017602180490b2a32fa02dc05700620624001855300160dd403285550a8a0174140815f06160b4c17c82ff02b609ec2fd86650795015e0a58144806301ac04e80310006015c05d403180ae33ec0188003001601ac02b802912a20e346e48dd51b9635041ea82508063002c02b802912a2016c4d8800300d600c427d406b80ae002c014800302aa046404f80bb00b7090410b86fd1ce638f40624057819e027400181890016033c014801d00ae342c67f8ce500b606e4126814f06da0e7202dc0570006033c1b680031a163394169800b00d601fa02bc1890006033c00e805700f606e412680970006254402e805a80f7000c0678057012e002c4a8802900f6334c0dd8d4880f7254403d801d0482086c739875f0f2e03440c18cba80f701ac00540579362000c06784fb12a201740c4801d019a06e4126805b018e015c03d40f38b2a3552066c9b1006307740b08031001600745b78b6106ea156402b854f04b607541ed83e30662035c211841f01ba03341dd40d781da03e4054803702d503461828a6f02b5033e005802906ea000c00e8155001e0464137803d030a10d40d38089012e086c070827f17ba37a466d831f1a1102765a5814c8113080c11f84c68103002c014800302a20ed42ca8d5a80ff0be4684406b86ea050a017c5951bd5002e00e8175000600740c4802f0a8e154c032800b1bfa335c052801301823914681406583c6258c50780b303a213cc1a68154801700bc005801d02f1002e017855300060074044806500ba002c04b80210482086c02d828101021c84744824d02be0c2c20d82d300d5002e02e80030aa602242aa85450a8606241d5800b019e0db405880c701820e843ae807f02420272067c0030312090402d828105620934090815a8113333c6ea80bb0482086c09f86fd1ce63a3c06780c480cb00bc2a985550a8a150c001818900ca025c120875f056201fc08e829080ff09340be807e807b007401e4065805e00744bf83ab005e06240a585530aaa15142a180030112122c032836d0162031c0218145074209bc08e809d857a065c0a840898aaa00741dd8ba907a20514294826f01ee0a5a032c14b003a02042168145007b09bc278402f92a200f4001802f136204c2017c003007a00bc00e8ac7007b26c4001801d007a01740328dcd1a0637f466b8d4d0146004c169826306761be412680a7030a03cc09340658006019405d80650006022404bc5970519022601e89b10006031c27d805d1362053404b8057049a01ee1a8833a80cb00f402e8067007a000c032802100ba000c00e824104360a04181805b01021c84744830b049a08d4035841a80cb000c01e89b109f6017404b824d00b70904140875f02be053c185403d807a37346818cd700b607046f1405b800637f400e8595136201ec10d879700ca37b45b0805b03ae068a03dc0031bfa16540c483fb013a069c1068dfa80b7000c6fe85950086028c6fc8241043602e437e83891ce63a3c1df807b077237dc1e9809f02fe022201ec01d0006016c2cb828d01760d640018597007a0a3205dc5951ba900f6001801d018e0db40588043000e05ec1d0818916c2068c05d809d007a0542063c013016102ee02189b1003a098c0bd8e3104f6031c0c281a7031e07ac08f80f701a2032c0c082968163165466e405b8382000c02d80b11b96375467d852b1b9102c610d8e8904821d7c00e8003060609ec05d8185034e042c058822703d603dc0a040bb93620074126826f017608e40b082cb01ad016e10d8e8f048239cc37f86fd136200745b081a303ae077408880c5199e0bbc67d809f0146010c0b0805b05c205240914111803a2d840d189b1060609ec0638185034e02c40f5811f03aa03dc06880cb09c604540888181056a03b20bac269021207e40ba85450a8e0924123818785b21dd40534131829a04c20c1c0651a9506062718531036a29b408983ba82eb0074134810902e905fe0f5811e821304240f18545041505d60fc814d038504c627d81dd0261053600e826f05a20612098c1f702c2053409d402f936200740178147027604c40e68b5082ab078c11141518b2a38520a5c1e1130d051602b811e821b165c16e4097803a029c07c810d17fe025c3258e6e821b0eec764877d07c60434737409797fe39bc30489bf0a46140c04b414181a2032c21681d502222aec076413d8a4214041a2413b81420ce4499413183ee047e0ca81d0823b007408f82c5023904ae07b80a682430074162811d06960d4c07b82ed12c6029a08fc28f01ee03442248296823b07240bf81e10062058414e8b2a823300740df410b85c20a6206dc0570ac21b0412d88750b7d035e0ee8641030502ee0a482e10242046426e80bb096e140407640c784e609bc00e81a8813b09dc1fd88d90aaa00742e8825d013902ce00e835506a609cc0f38808813b06e40e782c9043901c607b830e805f290c00f83190262052c25b400380060964001819d000600a40388dc900e200bc2a985550006007405981e312c6074416581eb013a00a4440827f06f6051470740b380e202cc2cb80030482038c0148cd302ea0a8a059c00300e200a46f0409d8b2e09043f680b080e300bc2a9854300e202746e78597030102760388003005e007404e84d503c613141f481d102c6))) (q (q (ReplayFast.packedGroup 6 0xcf205dc00d07ad02ce00684e8816300342994099801a0262057c00d063502ae00683b28147003411b401b8036027a03cc03505b20b7c07880eb0bc6172426280b70afa05845c9819900f1027e134810880fb00340b8407785a6012403b829480eb0034120407182de019e398800d04610196006821a80c3003415b4051801a0a0201dcdaf004633c2019ccf101463312010c02104522832010cacb079e2832006c02500a202dc010800d00a2018401982ad1b5d00ce0198051001a008401d837706e600046788d331b66019400882fb02ce1fd44b1805d03c625442a980590b92131421881d10a5202d42dd8417152d01960248021001a01440038215050e1f4c3ae8db9088217644d986bd068e0df413d8b87059617e4033403b804200342308daa8067014412c8021804a027c006c595001a01441568032801b008402880b700e216ac00a8003001a0a2c1b6402180a202dc03885ab0df606ac00a8003001a06241b982150156008403e836d0176030403280b10b92131409780b50032283c09682bf06ba075c11e89f912e6076c07c807504fe0dc4065803b09061ea4094894e81570144001800d01e501c6001804300a301440128070812f000c6c54051812e000c02885971b150216042813915a5029e1e980c305e1027607280818002072a03cc44d051203b203bc24d067501c62cb8db080cf01bc0e9403f8b2e00fc02ac05500060eac0288017040e0e1c150804d06ea000c00b83650501015602880030756005c103838705420154001801717d60b2c6c684970f86364a02ac0510006000400b8beb05c6081c571877b0bb21af421e82850b8a17341e981e902c6086432d84410c76019c1c0403f8006014400b8667004600ca017c2070ef62fac506801f15c60b841148161051e01c2010c3e3095a3b22000c001007e01e40018d8d00a208bc6fe40018ac200fc00180011b26027403c400180f200fc00185630a920004019802104c200bc02881ad1baa09fc376822d00aa37d2019c0031b1201446f54021800200fc0018021005f02040538d9480431114000803f0a9602bc0288d55088a00846fa8ea7009a0f5401983651a15000603c803f005e158c03b8001015611140598d4b1766136c3d140b38156111403c803f0ac600bc03b8001010202be2da85aa8157158c017803f00f201dc00080811bc20b0405b82cf19fd020601f80030102362a000c599000239cc05981ad015e2bc405540b38b320eac0018d890bea0a82057c59902ee08b2055cd410bea372203bc66700f200fc2b1854904c201dc055859900020ac40f68dc880ef1524130866700f200fc00185630ac2156405b8017047601dc6e440ab8006362c6e581ad04fe025c0704079807e000c2b185610ab215246fb8e011bca363c0288e030156353c1308dcf00f204d2055c0891bed029e00180170a922fac05f846105961f0c6be4081807e000c021c0b7002d00fe2b185651b5e010c2b085650a9202040538db91a66149401f8dba814f0204021802f0ac215946dc80b719e20a1c17d80a592ae059a044c5950be9020602185610ab215942a585431b7236d46d8844501023314023824e810311146da8951141e35b400f8cf1002a012c07a40438aca36ca017c565005e36cc01780810ac215946dc85591b6a010c6d884450b2e0d7a021c5650ab236dc0448cc50ac236e42228db5016e33c4021824e813f16546dd40898ac215946dc84450ab236d42a18951034a35b2040c565005e158c6d7402f8ac615842ac8549000602046c48de51bd2379c0d681051b9207cc0018d8900a200ba040c5610ab2158c04080030a9202247028d91088a0144703809f0f46085c5d985991aa237c413086ed1ba1027e04485591bfe158426d8e04811315842ac85630102000c0448d8f00a2380c2ca85590006363c0288e030ac238042a482410bea1d7c6a7860304c2373a044c5590ac2158c04080030112071c6c940898112158404ec051045e3822044c5590ac2158c0e380819bc637dc6fd8df90732000c6c680511bfa37dc0d6859505f901fe662804319e101ee262807a8073131405680fd03a607547858205007101ee3bd8beb03ca185203bc0bb1b9e0e946e9406b92a2154c05940679d1e0f92032c3991d1e1bec03b405b885a016a030c929100e12d41758327070d01762a2895080b71a542ca8101046100f62a98990806306c41cc82fc80170a7c20680608013002405582568007002c001834304d2037c1ba801d03f204240c3400380160dd400e8e450062002c001818900b600f4032805d19f5019613783530aa60dd400e810d00ca01aa02ec03d00b609bc1a9800b0062154c1ba8003003a0624032812b06c62624033403d80b609bc1a980310aa615140058375000600740c4805d00ca00f40358516807b0bcc1378353003a0a042fd80f7007a029c04480af1a010176018805b04de0d4c2a9800b06ea000c00e818900ba019404b806b86c604aa02ec03100b609bc1a9855300160dd4001801d03120194120812b06c60ac413e800701ee056c065828f0556116c08980ec80b7016c67d81890006002c018855300b60dd4032802905de373c6ea8ccf061a06c405181f10149016e001805b06da016c02b80310312000c2a9800b06ea01942aa85450a8601740638007042a0e843c487d90e86) (ReplayFast.packedGroup 6 0xc004800f800a010a004c005012e0002003c017000b0184000c0250012006c00c8007000236c40098009003600440028001073e007c0a38beb040e1dec56982e10276283456584c500be24fc1f681610236275c0078845096e153426b8680801300442aa80088037006c17d80a50021006e00880011b620144026805512ae0272008c011003300146d94011802235b400c8d33000e00046d884970196059c0f1877b042233c200cc02d000236c4023804f00ad004600a8169000236c400880cb013900460088019073e33c200cc01105d20bac0458db7000e00046d8839300de094c6d6401182d2001c0008db11b76125410880cb19e2027400880c5005900461e982071595001e0138dae800b00a46d780111b6e00640028cf10ef6001c00d8dba800b00046d883d5000a02c46da401b800236c40eb81e3069e3312003c075003200046d885df01c60ea46998cf1009a1dec00381e302cd00160008db107aa012c00c8637000900660088db7000236c46b6801919e20ea410880870bbe178c24584411b7636ac212825500b500660088db700ea1d7c6b680011b622fac16588231b56178c13084611a6618046dd4011805200046d880110a8615442aa8db5074635b417d81c503660e6400c81d702de0f7c39983d307aa1f146788577040e23f200cc0011b621dec5238cf1055e028c3c085a1133100462ea8375000236c45778db5001235b417d81b300e2075c3bd838319e100260008db112a233140b3815c800b09ac6624001804a000400280b719e20064258801102ce002403a40118032122c000802504b236ec01a809b002100661dd8001000a2ea41e880370882009476483d30052019474783811b5d004616583211b6d002669983051b550016015800106fe00140ef81e500120ee404780110032176c22d8793017a006c14180ec80370eec2538b91161d0066012800100120eec253849d000a079412c8045003200ac03c80a90b9217ec21a844d01f217541ab83cd01a60d2c0b280d6802329cc004c001004a00141e283c3077e075c12c80090baa00746db40098bf615f415a842a800b0064015837f04b20744002813300da13ec1e180f10bc617ec2be4005811a014c0484001800200946d94001804a002402180010092001454682e50b22004403a81d703d6087c1c4873b02e617dc1268cf10056083c121803300fe02140b04005804e001469940098092006c15680011b5e07e40048d32809300046d5401d817236ea000c001004e36bc00e8373001e019c0328cc5003e01fc18b401d803a000600080b7009200ac03f4049800200440284001816e0004678831500d234ca000c2ad1a6636bc000807d1b7636e40ac80588017002c1dc404580560172020c04d06dd00f600182a0807701cc00b4027855a158c6d880291b66009c159803b1b5601040e08d6c807700a401e8167007500f66d88db3092e018c1748d32807736c40148db3004e0ddc063803a805b00ac662401399e20e4c6dc83d50022012c1d5838f017e092c6dd401180560c52004c0091b7211140088db1092e030a008ccc5008a00246dc844500260044081401386e6331402280091b7211146d58377000a2b1c6788167049e06846da803d1b7500266d5837703f600166d7800500260dcc19b8008802736ac18a8d6d198a07642308dbb011202cc6dc8731005900266788049018235b2002cdab1b5e35b46d88005002633c2002cdb11b5e00142308dba800b35b40448db90ef6075c03581370e7200b2000c667082235b407d8233000200240448db11b72001403b8db719e217445f5877b060e0bb41a5832d066625b406d40779ada004e00a81ae801336ac00980b719e2012417d800900ed004e067855512ae33140838db90026020a035c16705f6004404f406792a200ac03340418082159c1d5801502d200a41bb803b018e092c031406980920142033c025055a000c6d78d330aaa36dc2a280bb1026019c12c8dbb012636ac169870f091601741dd8ba915060f42033c553055a000c6d780651d1e36d42aa85450a8636cc1cc809916f236e41e98ec9027a063400e897f000609642a98daf1b6636d403e80651b723a3c1cb83d306b5017600e806b03c6027c27d405782ce0142016c7e302ad00ae02e8057005a00ac09680190192134c03381df03ca058415c827101d21d2c35a843e80cf032401683fd00d20d9a02ec05701ee017416d84c502c1017607b8057154a1ddc0b0405785c209d2016c02b025a00645c683af00ae1d1408d83bb1d922ea416d83c50a2205ac0ed80f901a203241268335098a248406a80b503ae005c03a873b02da00b40b94057875e2e3402b811703a6258c0eb806680af12b42528b8d005607fc096801915a60d7411e81db06c203e406880ed0572015c13c402b812a0b0c02e843508720064096802b02d601a40f180cc81ab03540a480ef09a5033602e843508720064096802b02d601a40eb8ae500cf0334269824d002e019c00a8172819b03dc06a819b060e077c0c9406980d210341fe405d80322b940ff805d0586033406480dd067d017609681e30f3e01741fe83850e2903463898bf709a5033e40f8db6819b00641044055809a25a2006c00d00a900c60068030819700341ca40c7801a0492062c00d0645030e006836a8183003417b40bf801a)) (q (ReplayFast.packedGroup 4 0x1194169851d015e03640874007800e000400180051af9002600480108017001400080030016348c0008003005e005a005c009000e00040018005002e36346918d931afa00ac0058d8b007e365424a801900261efc3e1400b8012001c00080031afa363400b86ed0016004a003c0010006001c011800c802300040018020801b018400b40078002000c003800d016e002402780010006001400f8d8d01fe099c6c5400d816e0024009800108c2000c008801500360c4c0068d8d003a00e40448d92802300240008003002200860028d8c802300040098003004200146c58d9317d601041728010804302b40028001000601ec661401f8002118400180051b29007600880008037000c31440198002000c011801680170f84005400f8002000c00740138002000c0028d88802300240018080801b00ac3144009800a0024000801300320034001801717d6081c571801100360f4c56583490141006e032879700020064001801700260024006877b040e0eac1ba8d95074e0cdc010803c8033000400180111af9004e000800301cd0046000800300523624004800100060eac2f18261013a013400b820715c61dec23080110c52004c2a1881d014e1702009c00100060dd404d85e3139a2bbc6c88d930062363a008c00100060b0c00b40098002) (ReplayFast.packedGroup 1 0xf000a00040018d8b0002000c0028c11181a001c00480651d121e5c03a87210076002c01f804d092e02ac75587dd14fe36541f984cd09ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28103 : (runProg 6 (evenMask 217) (s28103,get4 s28103 0) p28103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h54 h57 h69 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s28103 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5225,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2058 112),Z6340,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2987,(R (R Z7757 u34 34) u98 98),Z2987,Z2987⟩⟩,⟨⟨Z316,Z4212,Z316,Z316⟩,⟨(R Z1381 u11 11),Z5404,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2279 112),Z6600,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3131 u57 57)⟩,⟨⟨Z626,Z4629,Z626,Z626⟩,⟨(R u32 Z1534 32),Z5711,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2428 112),(R (R Z7129 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3384⟩,⟨⟨(R Z931 u81 81),Z5053,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5863,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2670,Z7516,Z2670,Z2670⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1232 96),Z5266,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2115,Z6380,Z2115,Z2115⟩,⟨Z3018,Z7816,Z3018,Z3018⟩⟩,⟨⟨(R Z352 u69 69),Z4307,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1408,Z5477,Z1408,Z1408⟩,⟨Z2328,Z6668,Z2328,Z2328⟩,Z3181⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4713,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),Z5744,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2473 112),Z7400,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3449⟩,⟨⟨(R Z985 u81 81),Z5072,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1866 u68 68) u98 98),Z6046,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u54 Z2750 54),Z7550,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4011,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1293,Z5308,Z1293,Z1293⟩,⟨Z2189,Z6446,Z2189,Z2189⟩,Z3050⟩,⟨⟨(R u74 Z500 74),Z4401,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1450 96),Z5573,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2347,Z6946,Z2347,Z2347⟩,(R u119 Z3255 119)⟩,⟨⟨(R Z747 u11 11),Z4763,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1627 32),Z5775,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7434 u34 34) u98 98),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3503⟩,⟨⟨(R Z1036 u68 68),Z5140,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u54 Z1934 54),Z6110,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7611,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3762⟩⟩,⟨⟨⟨Z288,Z4101,Z288,Z288⟩,⟨(R u74 Z1336 74),Z5370,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2236,(R (R Z6536 u34 34) u98 98),Z2236,Z2236⟩,Z3101⟩,⟨⟨(R u75 Z555 75),Z4547,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u85 Z1506 85),Z5666,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2386 112),Z7068,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3323⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4874,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5811,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7472,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3564⟩,⟨⟨(R u85 Z1126 85),Z5179,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2016,Z6164,Z2016,Z2016⟩,⟨(R u113 Z2937 113),(R (R Z7733 u34 34) u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u119 Z1192 119),Z5247,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2067 112),Z6351,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,(R (R Z7768 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R Z323 u3 3),Z4223,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u75 Z1389 75),Z5410,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u112 Z2287 112),Z6608,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3152 u117 117)⟩,⟨⟨Z634,Z4671,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5720,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2432 112),(R (R Z7135 u34 34) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3394⟩,⟨⟨Z936,Z5059,Z936,Z936⟩,⟨Z1810,Z5868,Z1810,Z1810⟩,⟨Z2674,(R (R Z7522 u34 34) u98 98),Z2674,Z2674⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1241 96),Z5272,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2134 u73 73),Z6408,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3028⟩,⟨⟨(R u4 Z360 4),Z4339,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u32 Z1419 32),Z5499,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2333,Z6708,Z2333,Z2333⟩,(R Z3208 u118 118)⟩,⟨⟨Z695,Z4720,Z695,Z695⟩,⟨(R u32 Z1581 32),Z5748,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2477 112),Z7404,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3460⟩,⟨⟨Z990,Z5093,Z990,Z990⟩,⟨(R (R Z1870 u68 68) u98 98),Z6058,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7565,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4025,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5318,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2217,Z6498,Z2217,Z2217⟩,Z3055⟩,⟨⟨(R u74 Z504 74),Z4413,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1457 96),Z5583,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),Z6964,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z762 75),Z4779,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1643 96),Z5779,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2512 113),(R (R Z7444 u34 34) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3528⟩,⟨⟨(R Z1040 u68 68),Z5144,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1972 u98 98),Z6120,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2865 u55 55),(R (R Z7688 u34 34) u98 98),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3767⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4147,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u74 Z1341 74),Z5374,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2248 48),(R (R Z6546 u34 34) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3107⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4579,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1511,Z5678,Z1511,Z1511⟩,⟨(R u112 Z2390 112),Z7082,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3327⟩,⟨⟨Z883,Z4904,Z883,Z883⟩,⟨Z1659,Z5815,Z1659,Z1659⟩,⟨(R u113 Z2616 113),Z7488,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3577⟩,⟨⟨(R Z1147 u118 118),Z5186,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2021,Z6298,Z2021,Z2021⟩,⟨Z2959,(R (R Z7739 u34 34) u98 98),Z2959,Z2959⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3869,Z35,Z35⟩,⟨(R u32 Z1209 32),Z5258,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,(R (R Z6363 u34 34) u98 98),Z2083,Z2083⟩,⟨Z2995,Z7776,Z2995,Z2995⟩⟩,⟨⟨Z336,Z4236,Z336,Z336⟩,⟨Z1397,Z5414,Z1397,Z1397⟩,⟨Z2308,Z6622,Z2308,Z2308⟩,(R Z3157 u117 117)⟩,⟨⟨Z647,Z4689,Z647,Z647⟩,⟨(R u96 Z1558 96),Z5727,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2436 112),Z7139,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3433⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5063,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1815,Z5872,Z1815,Z1815⟩,⟨Z2679,(R (R Z7528 u34 34) u98 98),Z2679,Z2679⟩,Z3661⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3954,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1247 96),Z5284,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z6416,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3037⟩,⟨⟨(R Z400 u68 68),Z4361,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1426 32),Z5508,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2339,Z6892,Z2339,Z2339⟩,Z3224⟩,⟨⟨(R u74 Z704 74),Z4731,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1601 96),Z5757,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2481 112),Z7410,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3488⟩,⟨⟨(R u4 Z999 4),Z5110,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1894,Z6070,Z1894,Z1894⟩,⟨(R u119 Z2822 119),(R (R Z7589 u34 34) u98 98),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3715⟩⟩,⟨⟨⟨Z258,Z4035,Z258,Z258⟩,⟨Z1311,Z5353,Z1311,Z1311⟩,⟨(R u75 Z2225 75),Z6508,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3078⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4449,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1482,Z5603,Z1482,Z1482⟩,⟨(R u48 Z2361 48),Z6984,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z777,Z4803,Z777,Z777⟩,⟨(R u96 Z1647 96),Z5786,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2550 113),(R (R Z7450 u34 34) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5148,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z6132 u34 34) u98 98),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2921 113),(R (R Z7694 u34 34) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u74 Z1349 74),Z5380,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2255 48),(R (R Z6564 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3114⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4605,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5696,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2404 48),(R (R Z7097 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3335⟩,⟨⟨(R Z907 u50 50),Z4926,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5836,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2646,Z7493,Z2646,Z2646⟩,Z3613⟩,⟨⟨(R (R Z1171 u21 21) u55 55),Z5197,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z2030,(R (R Z6312 u34 34) u98 98),Z2030,Z2030⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7745 u34 34) u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3874,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1218 32),Z5262,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6370,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2999,Z7800,Z2999,Z2999⟩⟩,⟨⟨(R Z347 u69 69),Z4276,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u75 Z1402 75),Z5453,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2314,Z6632,Z2314,Z2314⟩,(R u54 Z3166 54)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4703,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5739,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2461 48),Z7152,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3443⟩,⟨⟨Z969,Z5068,Z969,Z969⟩,⟨(R u4 Z1828 4),Z6030,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2698 49),Z7544,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3987,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5303,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u74 Z2169 74),Z6424,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3046⟩,⟨⟨(R u74 Z496 74),Z4383,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1440 96),Z5543,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2343,Z6935,Z2343,Z2343⟩,(R Z3235 u55 55)⟩,⟨⟨Z724,Z4751,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5764,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2485 112),Z7416,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3495⟩,⟨⟨Z1017,Z5133,Z1017,Z1017⟩,⟨(R (R Z1920 u69 69) u117 117),Z6092,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u119 Z2832 119),(R (R Z7595 u34 34) u98 98),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3756⟩⟩,⟨⟨⟨Z267,Z4047,Z267,Z267⟩,⟨(R Z1330 u10 10),Z5363,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u75 Z2230 75),Z6532,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3086⟩,⟨⟨(R u75 Z545 75),Z4512,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u85 Z1497 85),Z5649,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2376 112),(R (R Z6995 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3319⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4859,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5803,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7459,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3557⟩,⟨⟨(R u54 Z1114 54),Z5164,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z2002 u55 55),Z6146,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2930 113),Z7705,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3800⟩⟩,⟨⟨⟨Z308,Z4183,Z308,Z308⟩,⟨Z1355,Z5393,Z1355,Z1355⟩,⟨(R u112 Z2269 112),Z6576,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3121⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4617,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1530 32),Z5704,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2408 48),Z7106,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3352⟩,⟨⟨Z922,Z5007,Z922,Z922⟩,⟨Z1770,Z5856,Z1770,Z1770⟩,⟨(R (R Z2652 u50 50) u51 51),Z7499,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3617⟩,⟨⟨(R u85 Z1177 85),Z5211,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2039 48),Z6320,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2983,(R (R Z7751 u34 34) u98 98),Z2983,Z2983⟩,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1188 85),Z5230,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2061 112),Z6344,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,(R (R Z7758 u34 34) u98 98),Z2988,Z2988⟩⟩,⟨⟨Z320,Z4215,Z320,Z320⟩,⟨Z1382,Z5405,Z1382,Z1382⟩,⟨(R u112 Z2280 112),Z6602,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3141⟩,⟨⟨Z627,Z4635,Z627,Z627⟩,⟨(R u32 Z1535 32),Z5712,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2429 112),(R (R Z7130 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3385⟩,⟨⟨(R Z932 u81 81),Z5056,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1796,Z5864,Z1796,Z1796⟩,⟨Z2671,Z7519,Z2671,Z2671⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1235 96),Z5267,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2121,Z6396,Z2121,Z2121⟩,⟨(R (R Z3021 u51 51) u57 57),Z7817,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u4 Z354 4),Z4311,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1413,Z5478,Z1413,Z1413⟩,⟨Z2329,Z6670,Z2329,Z2329⟩,(R Z3205 u118 118)⟩,⟨⟨Z671,Z4715,Z671,Z671⟩,⟨(R u32 Z1578 32),Z5745,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2474 112),(R (R Z7401 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3452⟩,⟨⟨(R Z986 u81 81),Z5077,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1867 u68 68) u98 98),Z6049,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u54 Z2754 54),Z7551,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4013,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5309,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2191,Z6448,Z2191,Z2191⟩,Z3051⟩,⟨⟨(R u74 Z501 74),Z4403,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1451 96),Z5574,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2348,(R (R Z6949 u34 34) u98 98),Z2348,Z2348⟩,Z3260⟩,⟨⟨Z748,Z4773,Z748,Z748⟩,⟨(R u32 Z1628 32),Z5776,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2506 113),Z7435,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩,⟨⟨Z1037,Z5141,Z1037,Z1037⟩,⟨Z1954,Z6114,Z1954,Z1954⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7615,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3763⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,⟨Z1337,Z5371,Z1337,Z1337⟩,⟨Z2242,(R (R Z6540 u34 34) u98 98),Z2242,Z2242⟩,Z3103⟩,⟨⟨(R u75 Z556 75),Z4559,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u85 Z1507 85),Z5668,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2387 112),Z7069,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4875,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1656 96),Z5812,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7473,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3566⟩,⟨⟨(R u85 Z1127 85),Z5183,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u119 Z2017 119),Z6166,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2939 113),(R (R Z7734 u34 34) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3865,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1201,Z5253,Z1201,Z1201⟩,⟨(R u112 Z2070 112),Z6360,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2992,Z7769,Z2992,Z2992⟩⟩,⟨⟨Z331,Z4229,Z331,Z331⟩,⟨Z1390,Z5411,Z1390,Z1390⟩,⟨Z2295,Z6617,Z2295,Z2295⟩,(R Z3153 u117 117)⟩,⟨⟨Z638,Z4673,Z638,Z638⟩,⟨(R u96 Z1549 96),Z5721,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2433 112),(R (R Z7136 u34 34) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3395⟩,⟨⟨Z941,Z5060,Z941,Z941⟩,⟨Z1812,Z5869,Z1812,Z1812⟩,⟨Z2675,(R (R Z7523 u34 34) u98 98),Z2675,Z2675⟩,Z3652⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3884,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1242 96),Z5274,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2135 u73 73),(R (R Z6410 u34 34) u98 98),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3031⟩,⟨⟨(R u4 Z372 4),Z4349,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u32 Z1420 32),Z5501,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2335,Z6712,Z2335,Z2335⟩,(R Z3210 u118 118)⟩,⟨⟨(R Z697 u10 10),Z4721,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1582 32),Z5750,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2478 112),Z7405,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3462⟩,⟨⟨(R u4 Z992 4),Z5097,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1871,(R (R Z6062 u34 34) u98 98),Z1871,Z1871⟩,⟨(R u54 (R Z2759 u50 50) 54),(R (R Z7578 u34 34) u98 98),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5330,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2218,Z6500,Z2218,Z2218⟩,Z3056⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4415,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1466,Z5585,Z1466,Z1466⟩,⟨(R u48 Z2352 48),Z6969,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z765,Z4789,Z765,Z765⟩,⟨(R u96 Z1644 96),Z5780,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2513 113),(R (R Z7445 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3536⟩,⟨⟨(R Z1041 u68 68),Z5145,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6126,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u119 Z2872 119),(R (R Z7689 u34 34) u98 98),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3769⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4148,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1342,Z5376,Z1342,Z1342⟩,⟨(R u48 Z2249 48),(R (R Z6548 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3108⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4583,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u85 Z1512 85),Z5679,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2401,(R (R Z7085 u34 34) u98 98),Z2401,Z2401⟩,Z3328⟩,⟨⟨Z904,Z4905,Z904,Z904⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5816,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),Z7490,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3579⟩,⟨⟨Z1148,Z5188,Z1148,Z1148⟩,⟨(R u119 Z2022 119),Z6300,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2962,(R (R Z7740 u34 34) u98 98),Z2962,Z2962⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3870,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1210 32),Z5259,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,(R (R Z6364 u34 34) u98 98),Z2084,Z2084⟩,⟨Z2996,Z7785,Z2996,Z2996⟩⟩,⟨⟨Z343,Z4239,Z343,Z343⟩,⟨(R u75 Z1398 75),Z5415,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2311,Z6624,Z2311,Z2311⟩,Z3158⟩,⟨⟨Z648,Z4693,Z648,Z648⟩,⟨(R u96 Z1559 96),Z5729,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2437 112),Z7145,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3434⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5065,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1817,(R (R Z5914 u34 34) u98 98),Z1817,Z1817⟩,⟨Z2680,(R (R Z7529 u34 34) u98 98),Z2680,Z2680⟩,Z3663⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3979,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1254,Z5287,Z1254,Z1254⟩,⟨Z2165,Z6418,Z2165,Z2165⟩,Z3038⟩,⟨⟨Z403,Z4363,Z403,Z403⟩,⟨(R u32 Z1430 32),Z5526,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2340,Z6894,Z2340,Z2340⟩,(R Z3232 u55 55)⟩,⟨⟨(R u74 Z714 74),Z4732,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1602 96),Z5758,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2482 112),(R (R Z7413 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3489⟩,⟨⟨(R u4 Z1005 4),Z5116,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1896,Z6074,Z1896,Z1896⟩,⟨(R u119 Z2823 119),(R (R Z7590 u34 34) u98 98),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3716⟩⟩,⟨⟨⟨Z261,Z4039,Z261,Z261⟩,⟨Z1314,Z5359,Z1314,Z1314⟩,⟨Z2227,Z6512,Z2227,Z2227⟩,Z3080⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4461,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1485,Z5623,Z1485,Z1485⟩,⟨(R u48 Z2362 48),(R (R Z6992 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4816,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5787,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2552 113),(R (R Z7451 u34 34) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3542⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5151,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨(R u113 Z2924 113),(R (R Z7695 u34 34) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3793⟩⟩,⟨⟨⟨Z300,Z4169,Z300,Z300⟩,⟨(R u74 Z1350 74),Z5381,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2259 48),(R (R Z6566 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3115⟩,⟨⟨Z565,Z4607,Z565,Z565⟩,⟨(R u32 Z1521 32),Z5699,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2405 48),Z7099,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3337⟩,⟨⟨(R Z908 u50 50),Z4932,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5849,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z7494,Z2647,Z2647⟩,Z3614⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5198,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2032 48),Z6314,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7746 u34 34) u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1219 32),Z5263,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6372,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3005,Z7801,Z3005,Z3005⟩⟩,⟨⟨(R Z348 u69 69),Z4293,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u75 Z1403 75),Z5459,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2315,Z6648,Z2315,Z2315⟩,(R u54 Z3167 54)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4705,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z5741,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2466 48),Z7155,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3445⟩,⟨⟨Z972,Z5069,Z972,Z972⟩,⟨(R Z1839 u34 34),Z6032,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u54 Z2736 54),Z7545,(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3993,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5304,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u74 Z2172 74),Z6428,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3047⟩,⟨⟨(R u74 Z497 74),Z4389,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1444 96),Z5547,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2344,(R (R Z6936 u34 34) u98 98),Z2344,Z2344⟩,(R Z3236 u55 55)⟩,⟨⟨Z738,Z4752,Z738,Z738⟩,⟨(R u96 Z1606 96),Z5765,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2487 112),Z7420,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3496⟩,⟨⟨Z1019,Z5135,Z1019,Z1019⟩,⟨(R (R Z1922 u69 69) u117 117),Z6094,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u119 Z2833 119),(R (R Z7596 u34 34) u98 98),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3758⟩⟩,⟨⟨⟨Z268,Z4055,Z268,Z268⟩,⟨(R Z1331 u10 10),Z5365,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u75 Z2231 75),(R (R Z6533 u34 34) u98 98),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3087⟩,⟨⟨(R u75 Z546 75),Z4529,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u85 Z1500 85),Z5658,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2377 112),(R (R Z6999 u34 34) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3320⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4860,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5805,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2603 113),Z7460,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3559⟩,⟨⟨(R Z1116 u21 21),Z5167,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u119 Z2006 119),Z6158,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2933 113),Z7706,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3810⟩⟩,⟨⟨⟨Z309,Z4197,Z309,Z309⟩,⟨Z1360,Z5394,Z1360,Z1360⟩,⟨(R u112 Z2273 112),Z6580,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3125⟩,⟨⟨Z618,Z4619,Z618,Z618⟩,⟨(R u32 Z1531 32),Z5705,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2409 48),(R (R Z7118 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3357⟩,⟨⟨Z925,Z5012,Z925,Z925⟩,⟨(R Z1787 u3 3),Z5857,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2660,Z7500,Z2660,Z2660⟩,Z3618⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5213,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2041 48),Z6322,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2984,(R (R Z7752 u34 34) u98 98),Z2984,Z2984⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5236,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2064 112),Z6348,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2989,(R (R Z7766 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R Z321 u3 3),Z4216,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1383 u11 11),Z5408,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2281 112),Z6604,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3147⟩,⟨⟨Z628,Z4639,Z628,Z628⟩,⟨(R u96 Z1546 96),Z5713,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2430 112),(R (R Z7131 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3390⟩,⟨⟨(R Z933 u81 81),Z5057,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1798,Z5866,Z1798,Z1798⟩,⟨Z2672,Z7520,Z2672,Z2672⟩,Z3647⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3881,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1236 96),Z5269,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2131 u73 73),Z6398,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7821,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z356,Z4333,Z356,Z356⟩,⟨(R u32 Z1414 32),Z5479,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2330,Z6672,Z2330,Z2330⟩,(R Z3206 u118 118)⟩,⟨⟨Z680,Z4716,Z680,Z680⟩,⟨(R u32 Z1579 32),Z5746,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2475 112),Z7402,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3455⟩,⟨⟨(R Z988 u81 81),Z5083,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1868 u68 68) u98 98),Z6050,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u54 (R Z2755 u50 50) 54),Z7554,(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4017,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1302 u81 81),Z5311,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2203,(R (R Z6494 u34 34) u98 98),Z2203,Z2203⟩,Z3052⟩,⟨⟨(R u74 Z502 74),Z4407,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1452 96),Z5576,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2349 48),(R (R Z6961 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3264⟩,⟨⟨(R Z749 u11 11),Z4774,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1631 32),Z5777,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2508 113),Z7437,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩,⟨⟨(R Z1038 u68 68),Z5142,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1959,Z6118,Z1959,Z1959⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7617,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3764⟩⟩,⟨⟨⟨Z292,Z4123,Z292,Z292⟩,⟨Z1338,Z5372,Z1338,Z1338⟩,⟨(R u48 Z2243 48),(R (R Z6542 u34 34) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3104⟩,⟨⟨(R u75 Z557 75),Z4572,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u85 Z1509 85),Z5669,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2388 112),(R (R Z7072 u34 34) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4900,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1657 96),Z5813,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7478,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3572⟩,⟨⟨(R u85 Z1129 85),Z5184,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u119 Z2019 119),Z6294,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2946,(R (R Z7735 u34 34) u98 98),Z2946,Z2946⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1203 32),Z5255,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),(R (R Z6361 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2993,Z7770,Z2993,Z2993⟩⟩,⟨⟨Z332,Z4231,Z332,Z332⟩,⟨(R u75 Z1394 75),Z5412,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2301,Z6618,Z2301,Z2301⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z643 u9 9),Z4685,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1556 96),Z5723,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2434 112),Z7137,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3397⟩,⟨⟨(R Z958 u51 51),Z5061,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1813,Z5870,Z1813,Z1813⟩,⟨Z2676,(R (R Z7524 u34 34) u98 98),Z2676,Z2676⟩,Z3654⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3885,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1244 96),Z5281,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,(R (R Z6412 u34 34) u98 98),Z2136,Z2136⟩,Z3032⟩,⟨⟨Z377,Z4353,Z377,Z377⟩,⟨(R u32 Z1424 32),Z5505,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2336,Z6887,Z2336,Z2336⟩,Z3211⟩,⟨⟨(R u74 Z702 74),Z4723,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1599 96),Z5751,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2479 112),Z7408,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3465⟩,⟨⟨Z993,Z5103,Z993,Z993⟩,⟨Z1885,(R (R Z6064 u34 34) u98 98),Z1885,Z1885⟩,⟨(R u119 Z2818 119),Z7586,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4029,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1307,Z5336,Z1307,Z1307⟩,⟨(R u75 Z2219 75),Z6502,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3075⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4419,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1473,Z5586,Z1473,Z1473⟩,⟨(R u48 Z2359 48),Z6970,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u75 Z767 75),Z4794,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1645 96),Z5784,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2518 113),(R (R Z7446 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3538⟩,⟨⟨(R u85 Z1070 85),Z5146,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1974 u118 118),(R (R Z6129 u34 34) u98 98),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 Z2873 119),(R (R Z7690 u34 34) u98 98),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3771⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4152,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u74 Z1343 74),Z5377,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2253 48),(R (R Z6560 u34 34) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3109⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4587,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1515,Z5684,Z1515,Z1515⟩,⟨(R u48 Z2402 48),Z7087,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3331⟩,⟨⟨(R Z905 u50 50),Z4910,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5832,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,(R (R Z7491 u34 34) u98 98),Z2628,Z2628⟩,Z3589⟩,⟨⟨(R Z1169 u21 21),Z5189,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u119 Z2023 119),Z6308,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2965,(R (R Z7741 u34 34) u98 98),Z2965,Z2965⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3871,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1215 32),Z5260,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2105 u9 9),Z6366,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2997,Z7796,Z2997,Z2997⟩⟩,⟨⟨Z345,Z4243,Z345,Z345⟩,⟨(R u75 Z1400 75),Z5416,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2312,Z6626,Z2312,Z2312⟩,(R u54 Z3163 54)⟩,⟨⟨Z654,Z4697,Z654,Z654⟩,⟨(R u96 Z1560 96),Z5733,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2457 48),Z7150,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3437⟩,⟨⟨Z967,Z5066,Z967,Z967⟩,⟨Z1818,Z5946,Z1818,Z1818⟩,⟨(R u54 (R u49 Z2686 49) 54),(R (R Z7530 u34 34) u98 98),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3665⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3981,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1255,Z5293,Z1255,Z1255⟩,⟨(R u74 Z2166 74),Z6420,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3044⟩,⟨⟨(R Z404 u68 68),Z4367,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1431 32),Z5529,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2341,Z6932,Z2341,Z2341⟩,(R Z3233 u55 55)⟩,⟨⟨(R u74 Z715 74),Z4739,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1603 96),Z5760,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2483 112),Z7414,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3491⟩,⟨⟨Z1011,Z5122,Z1011,Z1011⟩,⟨Z1897,Z6076,Z1897,Z1897⟩,⟨(R u119 Z2830 119),(R (R Z7591 u34 34) u98 98),(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3721⟩⟩,⟨⟨⟨Z262,Z4041,Z262,Z262⟩,⟨Z1316,Z5360,Z1316,Z1316⟩,⟨(R u75 Z2228 75),Z6524,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3081⟩,⟨⟨(R u75 Z543 75),Z4493,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R Z1487 u21 21),Z5624,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2364 48),(R (R Z6993 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4848,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5788,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2557 113),(R (R Z7452 u34 34) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3553⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5152,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1990,Z6138,Z1990,Z1990⟩,⟨(R u113 Z2927 113),(R (R Z7696 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3794⟩⟩,⟨⟨⟨Z303,Z4172,Z303,Z303⟩,⟨Z1351,Z5388,Z1351,Z1351⟩,⟨(R u48 Z2260 48),(R (R Z6568 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3119⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4613,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1522 32),Z5700,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2406 48),Z7100,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3339⟩,⟨⟨Z920,Z4947,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5854,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2648,Z7495,Z2648,Z2648⟩,Z3615⟩,⟨⟨(R (R Z1174 u21 21) u55 55),Z5203,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u48 Z2035 48),Z6316,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2978,(R (R Z7747 u34 34) u98 98),Z2978,Z2978⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3877,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1221 32),Z5264,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,Z6374,Z2110,Z2110⟩,⟨Z3006,Z7806,Z3006,Z3006⟩⟩,⟨⟨(R Z349 u69 69),Z4299,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u75 Z1405 75),Z5464,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2326,Z6652,Z2326,Z2326⟩,(R u54 Z3175 54)⟩,⟨⟨(R Z668 u69 69),Z4711,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1575 32),Z5742,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2471 48),Z7157,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3446⟩,⟨⟨(R Z983 u81 81),Z5070,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1852,Z6042,Z1852,Z1852⟩,⟨(R u54 Z2748 54),Z7546,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3995,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1281,Z5305,Z1281,Z1281⟩,⟨(R u74 Z2178 74),Z6440,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3048⟩,⟨⟨(R u74 Z498 74),Z4391,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1445 96),Z5548,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2345,Z6939,Z2345,Z2345⟩,(R u119 Z3248 119)⟩,⟨⟨Z739,Z4757,Z739,Z739⟩,⟨(R u96 Z1607 96),Z5766,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u49 Z2500 49),Z7421,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3498⟩,⟨⟨Z1028,Z5137,Z1028,Z1028⟩,⟨(R (R Z1923 u69 69) u117 117),Z6098,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7605,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3759⟩⟩,⟨⟨⟨Z285,Z4059,Z285,Z285⟩,⟨(R Z1333 u10 10),Z5368,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2232,(R (R Z6534 u34 34) u98 98),Z2232,Z2232⟩,Z3099⟩,⟨⟨(R u75 Z547 75),Z4533,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u85 Z1501 85),Z5660,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2378 112),(R (R Z7000 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3321⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4862,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5807,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2604 113),Z7468,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3560⟩,⟨⟨(R u85 Z1122 85),Z5173,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2010,Z6160,Z2010,Z2010⟩,⟨(R u113 Z2934 113),Z7711,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3813⟩⟩,⟨⟨⟨Z310,Z4199,Z310,Z310⟩,⟨Z1362,Z5395,Z1362,Z1362⟩,⟨(R u112 Z2274 112),Z6592,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3127 u57 57)⟩,⟨⟨Z621,Z4620,Z621,Z621⟩,⟨(R u32 Z1532 32),Z5706,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2410 48),Z7121,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3359⟩,⟨⟨Z927,Z5028,Z927,Z927⟩,⟨(R (R Z1788 u3 3) u51 51),Z5859,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2664,(R (R Z7512 u34 34) u98 98),Z2664,Z2664⟩,Z3619⟩,⟨⟨(R u85 Z1185 85),Z5217,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2048 48),Z6324,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,(R (R Z7753 u34 34) u98 98),Z2985,Z2985⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3863,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5242,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2065 112),Z6349,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2990,(R (R Z7767 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨(R Z322 u3 3),Z4221,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1388,Z5409,Z1388,Z1388⟩,⟨(R u112 Z2286 112),Z6605,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3150⟩,⟨⟨Z633,Z4647,Z633,Z633⟩,⟨(R u96 Z1547 96),Z5714,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2431 112),(R (R Z7134 u34 34) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3392⟩,⟨⟨(R Z934 u81 81),Z5058,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1808,Z5867,Z1808,Z1808⟩,⟨Z2673,Z7521,Z2673,Z2673⟩,Z3649⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3882,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1238 96),Z5271,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2133 u73 73),Z6400,(R Z2133 u73 73),(R Z2133 u73 73)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u4 Z359 4),Z4335,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u32 Z1418 32),Z5480,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2332,Z6704,Z2332,Z2332⟩,Z3207⟩,⟨⟨(R Z692 u10 10),Z4719,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1580 32),Z5747,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2476 112),Z7403,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3456⟩,⟨⟨Z989,Z5092,Z989,Z989⟩,⟨(R Z1869 u68 68),Z6051,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7556,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4019,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5317,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2211 u11 11),(R (R Z6496 u34 34) u98 98),(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3054⟩,⟨⟨(R u74 Z503 74),Z4411,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1456 96),Z5581,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),Z6963,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 Z761 75),Z4776,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1642 32),Z5778,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2509 113),Z7443,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3510⟩,⟨⟨(R Z1039 u68 68),Z5143,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6119,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2840,Z7631,Z2840,Z2840⟩,Z3765⟩⟩,⟨⟨⟨Z293,Z4124,Z293,Z293⟩,⟨(R u74 Z1339 74),Z5373,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2247 48),(R (R Z6544 u34 34) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3105⟩,⟨⟨(R u75 Z558 75),Z4575,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u85 Z1510 85),Z5671,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2389 112),Z7075,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4902,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1658 96),Z5814,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2615 113),Z7486,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3575⟩,⟨⟨Z1138,Z5185,Z1138,Z1138⟩,⟨(R u119 Z2020 119),Z6296,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2958,(R (R Z7738 u34 34) u98 98),Z2958,Z2958⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3868,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1206 32),Z5257,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2076 112),(R (R Z6362 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2994,Z7774,Z2994,Z2994⟩⟩,⟨⟨Z333,Z4233,Z333,Z333⟩,⟨(R u75 Z1396 75),Z5413,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2305,Z6620,Z2305,Z2305⟩,(R Z3156 u117 117)⟩,⟨⟨(R Z644 u9 9),Z4687,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1557 96),Z5724,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2435 112),Z7138,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3399⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5062,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1814,Z5871,Z1814,Z1814⟩,⟨Z2678,(R (R Z7525 u34 34) u98 98),Z2678,Z2678⟩,Z3656⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3886,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u96 Z1245 96),Z5283,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2157 u34 34),Z6414,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3035⟩,⟨⟨Z395,Z4355,Z395,Z395⟩,⟨(R u32 Z1425 32),Z5506,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2338,(R (R Z6891 u34 34) u98 98),Z2338,Z2338⟩,Z3223⟩,⟨⟨(R u74 Z703 74),Z4729,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1600 96),Z5752,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2480 112),Z7409,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3467⟩,⟨⟨Z996,Z5104,Z996,Z996⟩,⟨Z1892,Z6066,Z1892,Z1892⟩,⟨(R u119 Z2821 119),(R (R Z7588 u34 34) u98 98),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3712⟩⟩,⟨⟨⟨Z247,Z4031,Z247,Z247⟩,⟨Z1309,Z5337,Z1309,Z1309⟩,⟨(R u75 Z2224 75),Z6504,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3077⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4445,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1476,Z5597,Z1476,Z1476⟩,⟨(R u48 Z2360 48),(R (R Z6982 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z774,Z4796,Z774,Z774⟩,⟨(R u96 Z1646 96),Z5785,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z7447 u34 34) u98 98),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3539⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5147,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z6130 u34 34) u98 98),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z2892 u118 118),(R (R Z7691 u34 34) u98 98),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3773⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4153,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u74 Z1347 74),Z5379,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2254 48),(R (R Z6562 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3113⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4601,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨Z1519,Z5692,Z1519,Z1519⟩,⟨(R u48 Z2403 48),Z7088,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3333⟩,⟨⟨(R Z906 u50 50),Z4916,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5834,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z7492,Z2645,Z2645⟩,Z3591⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5191,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2025,(R (R Z6310 u34 34) u98 98),Z2025,Z2025⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7742 u34 34) u98 98),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3872,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1216 32),Z5261,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6368,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2998,Z7797,Z2998,Z2998⟩⟩,⟨⟨Z346,Z4275,Z346,Z346⟩,⟨Z1401,Z5417,Z1401,Z1401⟩,⟨Z2313,Z6628,Z2313,Z2313⟩,Z3165⟩,⟨⟨Z660,Z4701,Z660,Z660⟩,⟨(R u96 Z1561 96),Z5738,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2458 48),Z7151,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3439⟩,⟨⟨Z968,Z5067,Z968,Z968⟩,⟨Z1824,Z5951,Z1824,Z1824⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7539,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3668⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3983,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5298,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2168,Z6422,Z2168,Z2168⟩,Z3045⟩,⟨⟨(R Z405 u68 68),Z4375,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1432 32),Z5537,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2342,Z6933,Z2342,Z2342⟩,Z3234⟩,⟨⟨Z721,Z4741,Z721,Z721⟩,⟨(R u96 Z1604 96),Z5762,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2484 112),Z7415,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3493⟩,⟨⟨Z1016,Z5127,Z1016,Z1016⟩,⟨Z1899,Z6080,Z1899,Z1899⟩,⟨(R u119 Z2831 119),(R (R Z7594 u34 34) u98 98),(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3724⟩⟩,⟨⟨⟨Z263,Z4043,Z263,Z263⟩,⟨(R Z1328 u10 10),Z5362,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2229,Z6528,Z2229,Z2229⟩,Z3082⟩,⟨⟨(R u75 Z544 75),Z4507,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R Z1488 u21 21),Z5643,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2375 112),(R (R Z6994 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3317⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4854,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5801,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2574 u98 98) u118 118),Z7455,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3555⟩,⟨⟨Z1095,Z5161,Z1095,Z1095⟩,⟨(R Z1998 u55 55),Z6142,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 Z2928 113),Z7699,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3799⟩⟩,⟨⟨⟨Z304,Z4181,Z304,Z304⟩,⟨(R u74 Z1353 74),Z5389,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2261 48),Z6572,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3120⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4615,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1523 32),Z5702,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2407 48),Z7105,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3351⟩,⟨⟨Z921,Z5001,Z921,Z921⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R (R Z2651 u50 50) u51 51),Z7498,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3616⟩,⟨⟨(R u85 Z1175 85),Z5205,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2038 48),Z6318,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2979,(R (R Z7748 u34 34) u98 98),Z2979,Z2979⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3878,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u96 Z1229 96),Z5265,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2112,Z6376,Z2112,Z2112⟩,⟨Z3009,Z7815,Z3009,Z3009⟩⟩,⟨⟨(R Z350 u69 69),Z4303,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u75 Z1406 75),Z5476,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2327,Z6664,Z2327,Z2327⟩,(R u54 Z3176 54)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4712,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5743,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2472 112),Z7398,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3447⟩,⟨⟨(R Z984 u81 81),Z5071,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1865 u98 98),Z6044,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u54 Z2749 54),Z7549,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4003,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1287,Z5306,Z1287,Z1287⟩,⟨(R Z2183 u98 98),Z6444,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3049⟩,⟨⟨(R u74 Z499 74),Z4399,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1446 96),Z5558,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2346,Z6945,Z2346,Z2346⟩,(R u119 Z3254 119)⟩,⟨⟨Z740,Z4758,Z740,Z740⟩,⟨(R u96 Z1608 96),Z5774,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2501 49),Z7422,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3500⟩,⟨⟨Z1030,Z5138,Z1030,Z1030⟩,⟨Z1924,Z6100,Z1924,Z1924⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7609,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3760⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,⟨Z1335,Z5369,Z1335,Z1335⟩,⟨(R u75 Z2235 75),(R (R Z6535 u34 34) u98 98),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3100⟩,⟨⟨(R u75 Z548 75),Z4536,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u85 Z1503 85),Z5661,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2385 112),Z7006,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3322⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4865,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5809,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2605 113),Z7471,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3561⟩,⟨⟨(R u85 Z1124 85),Z5178,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u119 Z2015 119),Z6162,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2936 113),Z7712,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3814⟩⟩,⟨⟨⟨Z314,Z4211,Z314,Z314⟩,⟨Z1375,Z5403,Z1375,Z1375⟩,⟨(R u112 Z2275 112),Z6596,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3130 u57 57)⟩,⟨⟨Z622,Z4627,Z622,Z622⟩,⟨(R u32 Z1533 32),Z5707,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),(R (R Z7128 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3380⟩,⟨⟨(R Z930 u81 81),Z5047,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5860,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2669,Z7514,Z2669,Z2669⟩,Z3620⟩,⟨⟨(R u85 Z1186 85),Z5224,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2050 48),Z6328,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2986,(R (R Z7756 u34 34) u98 98),Z2986,Z2986⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28103 ok28103)
