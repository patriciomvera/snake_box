import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s14890 : Store4 := (node (node (node (node (node (lf 22541666230281) (lf 131405666967755) (lf 68727732084845) (lf 141299189956646)) (node (lf 3087335463) (lf 1794139) (lf 9372026940224896368670) (lf 16778215432)) (node (lf 134702322573477) (lf 16040927463) (lf 9298239972726016966702) (lf 16375513126)) (node (lf 2105535) (lf 16577880275) (lf 1319052) (lf 2105535))) (node (node (lf 14295670937) (lf 14027432081) (lf 2105473) (lf 1157552660737228868)) (node (lf 385069) (lf 9224371956933029675162) (lf 7600842279266732589100) (lf 16375709812)) (node (lf 135252682408119) (lf 136905372803273) (lf 9372026953419035902006) (lf 14094516306)) (node (lf 5637734469) (lf 9298276040563618513076) (lf 11946696754) (lf 5637734469))) (node (node (lf 119859250970779) (lf 119311307530437) (lf 3391773) (lf 1157559258746617938)) (node (lf 130854635831471) (lf 17114587351) (lf 8855419034664868462636) (lf 15972810774)) (node (lf 105015911276699) (lf 68726792233005) (lf 9371900864724097204300) (lf 16375513196)) (node (lf 99135754527527676485861384) (lf 9372063017957968363702) (lf 16375881844) (lf 99135754527527676485861384))) (node (node (lf 1319065) (lf 14967038163) (lf 3473785) (lf 1157562559563251828)) (node (lf 3624304691) (lf 1712289) (lf 8855337970971087274030) (lf 97867541135396)) (node (lf 12684992669) (lf 8855513644349823500462) (lf 9298239993616737894484) (lf 1107993268392067110)) (node (lf 128657491853515) (lf 69827377979483) (lf 141302814687336) (lf 128657491853515)))) (node (node (node (lf 112711552966797) (lf 131406606491851) (lf 114852675792886373586534460) (lf 17247862822)) (node (lf 22542605918217) (lf 138003542139083) (lf 8855220874082240544808) (lf 137452510461960)) (node (lf 16443154597) (lf 1958119) (lf 9371765743541136310324) (lf 13557448754)) (node (lf 2105533) (lf 16309182643) (lf 115459526590546) (lf 2105533))) (node (node (lf 14228553880) (lf 49483795300435) (lf 2105599) (lf 1157560357318737988)) (node (lf 7315234853) (lf 14832853205) (lf 9371765739143089799212) (lf 90170289389604)) (node (lf 8120639513) (lf 9150666052579048063144) (lf 8855364999165921312826) (lf 16376217716)) (node (lf 125908377215173) (lf 2023543) (lf 1654817) (lf 125908377215173))) (node (node (lf 1279072875734892573) (lf 134704470319301) (lf 3391797) (lf 1157555961688080488)) (node (lf 7583703081) (lf 1827037) (lf 9298276000423524368428) (lf 11007115300)) (node (lf 1126004373065261210) (lf 68177036410924) (lf 9298239989218691383372) (lf 135255903092846)) (node (lf 15638077641) (lf 9372058511608756486326) (lf 16778535034) (lf 15638077641))) (node (node (lf 2953117733) (lf 8120901719) (lf 9371765723749927010320) (lf 1261576)) (node (lf 133603213615283) (lf 1990885) (lf 9371864819434403758126) (lf 127554355527716)) (node (lf 12819325087) (lf 62129856946281) (lf 9372062999808240975958) (lf 1125997771565662258)) (node (lf 114912724082885) (lf 69277555056730) (lf 141303754211446) (lf 114912724082885)))) (node (node (node (lf 112161730035853) (lf 7583965257) (lf 69827243729007) (lf 1157532868319674418)) (node (lf 89464347826477860678565896) (lf 122610245066907) (lf 8855355982071061905448) (lf 11007000612)) (node (lf 65424633258023) (lf 66528037642281) (lf 9298239976024551850036) (lf 130853829984306)) (node (lf 2105521) (lf 68727597867061) (lf 134151224262772) (lf 2105521))) (node (node (lf 47282624069655) (lf 120410953392339) (lf 3416479) (lf 17248632940)) (node (lf 96768634421388) (lf 16980353237) (lf 9371864818334892130348) (lf 11006148630)) (node (lf 16711622839) (lf 9150666052578913616040) (lf 9150666026733141884986) (lf 14093746258)) (node (lf 125358554316997) (lf 69826975031351) (lf 14094180434) (lf 125358554316997))) (node (node (lf 14832345229) (lf 14832804037) (lf 3539273) (lf 141303216980076)) (node (lf 11879686313) (lf 1826977) (lf 9150404811357684154414) (lf 1654938)) (node (lf 8389107757) (lf 62129856700463) (lf 9372081008709192351820) (lf 134150754304022)) (node (lf 1044953874766045380) (lf 113643749955257345633878072) (lf 141303753916438) (lf 1044953874766045380))) (node (node (lf 125905692598437) (lf 14564384969) (lf 9372080975723843518480) (lf 13153894408)) (node (lf 133053390684339) (lf 133056612319460) (lf 9150539919346505515054) (lf 135250937036836)) (node (lf 17114325175) (lf 132507191877809) (lf 1318920) (lf 17114325175)) (node (lf 121509793849485) (lf 140204578791643) (lf 1157540563961659428) (lf 121509793849485)))) (node (node (node (lf 936845490254913676) (lf 16174948559) (lf 9445881521099734106334) (lf 1157555958064201778)) (node (lf 1044936280432255140) (lf 120410684874907) (lf 9150512894450206359592) (lf 1654924)) (node (lf 135802505322675) (lf 61579698176040) (lf 9150512902146787754038) (lf 13557596228)) (node (lf 46734412161093) (lf 68177774944308) (lf 11007172644) (lf 46734412161093))) (node (node (lf 102265185861787) (lf 133055538446547) (lf 3547567) (lf 141304023040122)) (node (lf 7449468967) (lf 14967070935) (lf 8855392013067104190508) (lf 1654806)) (node (lf 12416524441) (lf 137454927306954) (lf 8855365006862502707272) (lf 137453047332946)) (node (lf 1761487) (lf 136905775538391) (lf 1319020) (lf 1761487))) (node (node (lf 270361) (lf 65426781003799) (lf 3408241) (lf 1157559260625666158)) (node (lf 16174686377) (lf 1777873) (lf 8855274920576303972398) (lf 16375824500)) (node (lf 16980091067) (lf 140203907735787) (lf 9298276019115222040654) (lf 134150754304038)) (node (lf 129207314800843) (lf 136905641238713) (lf 141299190808626) (lf 129207314800843))) (node (node (lf 125356406538405) (lf 16711885013) (lf 9371765730346996776988) (lf 884744)) (node (lf 64325255864357) (lf 16443547845) (lf 9371909855430677545006) (lf 1654822)) (node (lf 1564861) (lf 16846332147) (lf 141302814277640) (lf 1564861)) (node (lf 990906280989769868) (lf 9372081034555501002938) (lf 1157559255659610148) (lf 990906280989769868))))) (node (node (node (node (lf 40133852274697) (lf 16040730831) (lf 68727732019293) (lf 141300398063654)) (node (lf 3624206375) (lf 121510733439179) (lf 8855211866882985787432) (lf 945846087204503560)) (node (lf 16443154611) (lf 16577798375) (lf 9298276001523035996206) (lf 16509747238)) (node (lf 1548473) (lf 16577880243) (lf 17248239756) (lf 1548473))) (node (node (lf 14295670941) (lf 14027399313) (lf 1056895) (lf 141300398391364)) (node (lf 483375) (lf 9224371956933029609626) (lf 8855220876281263800364) (lf 16509927542)) (node (lf 135252682399922) (lf 132506789159081) (lf 9298276005921082507318) (lf 15570911336)) (node (lf 5637767237) (lf 9298276040563618382004) (lf 17248436274) (lf 5637767237))) (node (node (lf 1286173) (lf 14564368595) (lf 3440925) (lf 1157560358258262098)) (node (lf 130854635831471) (lf 14967038111) (lf 9298140892434703007788) (lf 16375513110)) (node (lf 138001260109979) (lf 68177238007884) (lf 8855419052257054507084) (lf 16509747308)) (node (lf 14027399365) (lf 9372063017957968232630) (lf 17248977012) (lf 14027399365))) (node (node (lf 1319057) (lf 16577650899) (lf 3506553) (lf 1157562559697469558)) (node (lf 3892740147) (lf 9445732885817342951584) (lf 9150485876150976970798) (lf 107763145932836)) (node (lf 16980091053) (lf 9372026984762365821102) (lf 9298276022413756923988) (lf 1126007667169984550)) (node (lf 128657491869899) (lf 69827377979451) (lf 17248239724) (lf 128657491869899)))) (node (node (node (lf 94568470151309) (lf 16040845519) (lf 1153060609606779068) (lf 141303216980006)) (node (lf 57727112241189) (lf 121510733373595) (lf 9150368779262130241576) (lf 1044950569250865160)) (node (lf 9002857885867424759972) (lf 2023655) (lf 9371783757939645825076) (lf 115460666966066)) (node (lf 1515697) (lf 9224480056519836713138) (lf 141301338177618) (lf 1515697))) (node (node (lf 14228553884) (lf 5772050515) (lf 2105597) (lf 1157562556342026308)) (node (lf 97318390243469) (lf 14832853197) (lf 9371783753541599313964) (lf 801730903021076516)) (node (lf 12416639157) (lf 8855486620552901755048) (lf 9371873833230728282170) (lf 16510435446)) (node (lf 116561924391109) (lf 69827109511255) (lf 1654945) (lf 116561924391109))) (node (node (lf 10537361549) (lf 14295916741) (lf 3424565) (lf 1157559260223012968)) (node (lf 7583703057) (lf 1827033) (lf 7822230230848925761582) (lf 1261606)) (node (lf 1126003273486450842) (lf 1957999) (lf 9372026965513663807564) (lf 135256305746036)) (node (lf 15638143177) (lf 2039929) (lf 17249026170) (lf 15638143177))) (node (node (lf 3489988645) (lf 8120901717) (lf 9371783738148436525072) (lf 11006148616)) (node (lf 133603213631667) (lf 1925351) (lf 9150512897748741242926) (lf 11006738468)) (node (lf 17114325179) (lf 111225898279994892218925104) (lf 9298239996915272777818) (lf 9224416979728653418564)) (node (lf 114912724082829) (lf 69277555056698) (lf 141304022646906) (lf 114912724082829)))) (node (node (node (lf 918828892453732493) (lf 7583965201) (lf 69827243663455) (lf 1157540564901183538)) (node (lf 128104984289445) (lf 138003676356811) (lf 9298077839840896450600) (lf 1146918)) (node (lf 65424633258007) (lf 62129453998121) (lf 9297996782744185028662) (lf 134152364916786)) (node (lf 2105505) (lf 66528305913909) (lf 141303754096758) (lf 2105505))) (node (node (lf 1253401) (lf 119861130461395) (lf 3449251) (lf 141303217733742)) (node (lf 103365905588364) (lf 14832803997) (lf 8855364991469339918380) (lf 311318)) (node (lf 12416622761) (lf 16846282987) (lf 9298239979323086733370) (lf 130855977467986)) (node (lf 14430101705) (lf 69277286588502) (lf 17248698450) (lf 14430101705))) (node (node (lf 8117414157133615939724) (lf 16443416773) (lf 3391829) (lf 141303619682412)) (node (lf 11879686289) (lf 1810641) (lf 9297978763947629002798) (lf 14094123090)) (node (lf 8389107741) (lf 69826438094895) (lf 9371927887421373104206) (lf 1126007667169984534)) (node (lf 120410416455883) (lf 136905775554793) (lf 141304022384662) (lf 120410416455883))) (node (node (lf 125906229502117) (lf 16711885015) (lf 9371765728147973521432) (lf 1654792)) (node (lf 133053390700723) (lf 16443580645) (lf 9298113871936450363438) (lf 137449960325156)) (node (lf 17114325167) (lf 1153054011731607728) (lf 2105352) (lf 17114325167)) (node (lf 114912724033677) (lf 140204578660539) (lf 1157552658589745188) (lf 114912724033677)))) (node (node (node (lf 114361021759633) (lf 14027448465) (lf 9445881521099733975230) (lf 1157559256599134258)) (node (lf 127555698294953) (lf 138003407855771) (lf 8855392010868080934952) (lf 14094008402)) (node (lf 104465954169010) (lf 65977744687144) (lf 9371900852629469298742) (lf 115461874925636)) (node (lf 46184589230149) (lf 65978550091828) (lf 1318950) (lf 46184589230149))) (node (node (lf 119857371906203) (lf 1744981) (lf 3408145) (lf 1157552661676752978)) (node (lf 12752126127) (lf 14967070927) (lf 9298113870836938735660) (lf 14093533206)) (node (lf 16711622825) (lf 68727060930637) (lf 9150512912042392404040) (lf 130857453863016)) (node (lf 126458200178888) (lf 140204444672215) (lf 2105452) (lf 126458200178888))) (node (node (lf 270353) (lf 14564384979) (lf 3408249) (lf 1157560360137310318)) (node (lf 16174686353) (lf 2105561) (lf 9150422825756193669166) (lf 16510042230)) (node (lf 12685058221) (lf 132507192090799) (lf 9372062995410194464846) (lf 945863684222763076)) (node (lf 1053962173398221003) (lf 9445854497302812229816) (lf 141300398768196) (lf 1053962173398221003))) (node (node (lf 125356406571173) (lf 14564368537) (lf 9371783744745506291740) (lf 15972810760)) (node (lf 11363716799950966136868) (lf 16443547813) (lf 9298140893534214635566) (lf 14093533222)) (node (lf 1564857) (lf 16443662547) (lf 17247862792) (lf 1564857)) (node (lf 990906280989720716) (lf 9372081034554964132026) (lf 1157560355171254308) (lf 990906280989720716))))) (node (node (node (node (lf 95118293082253) (lf 14966972619) (lf 68727732019261) (lf 141301337702438)) (node (lf 3624255527) (lf 138003542139091) (lf 9297933724652820332584) (lf 115454224154632)) (node (lf 12416622757) (lf 1908967) (lf 9372062977818008420398) (lf 16778215462)) (node (lf 1548465) (lf 16846315731) (lf 141299190693938) (lf 1548465))) (node (node (lf 12080873624) (lf 16174948497) (lf 1056893) (lf 1157555959272161348)) (node (lf 3892690988) (lf 8389369941) (lf 9297942734051098345516) (lf 90169349013526)) (node (lf 8120639541) (lf 136904835670185) (lf 9372062982216054931510) (lf 1654892)) (node (lf 117111747322053) (lf 9150688575524852891828) (lf 13154656324) (lf 117111747322053))) (node (node (lf 1279072875734892573) (lf 121510330785989) (lf 3473693) (lf 1157562557281550418)) (node (lf 15973466287) (lf 17114587343) (lf 9150666019036560490540) (lf 16509747222)) (node (lf 855787295844221082) (lf 68177238007852) (lf 9298140910026889052236) (lf 16778215532)) (node (lf 14564270277) (lf 9150697582724241866934) (lf 16510099574) (lf 14564270277))) (node (node (lf 1351717) (lf 16577716439) (lf 3391869) (lf 1146888)) (node (lf 3892756531) (lf 1892581) (lf 8855355985369596788782) (lf 13557334052)) (node (lf 4228309039) (lf 9372026984762097385646) (lf 9372026971011221946454) (lf 111062620667954)) (node (lf 1679437) (lf 68727731871803) (lf 141303217340526) (lf 1679437)))) (node (node (node (lf 112160656195725) (lf 1071978771065200842) (lf 1153060609204125884) (lf 141303619682342)) (node (lf 57727112241161) (lf 122610245066955) (lf 9371765736944066543656) (lf 1146902)) (node (lf 1499191) (lf 1908841) (lf 9371864822732938641460) (lf 127555295051826)) (node (lf 2105529) (lf 2007157) (lf 17248125036) (lf 2105529))) (node (node (lf 116560313417880) (lf 6040485971) (lf 2105593) (lf 141301338685522)) (node (lf 103915460010125) (lf 14832853149) (lf 8043699245025388494892) (lf 97865930522662)) (node (lf 12416639145) (lf 9150634525732254580904) (lf 9371900854828492554298) (lf 16778870906)) (node (lf 125358017413317) (lf 69827109511223) (lf 1654913) (lf 125358017413317))) (node (node (lf 121506572230797) (lf 16443416787) (lf 3408193) (lf 1157560359734657128)) (node (lf 11879702697) (lf 1827025) (lf 9297969756748374245422) (lf 11946639410)) (node (lf 1126004372998078618) (lf 69826572574799) (lf 9298276018015710412876) (lf 10335076374)) (node (lf 128107132035269) (lf 66528440393833) (lf 17247862806) (lf 128107132035269))) (node (node (lf 3490021413) (lf 8120901705) (lf 9371864802941729341456) (lf 311304)) (node (lf 102266796671155) (lf 1990887) (lf 9298086850338686091310) (lf 130852890460196)) (node (lf 12819292335) (lf 132507192074449) (lf 9298276037806919712880) (lf 1126027463748436072)) (node (lf 121509793849541) (lf 68177976049722) (lf 141298250334244) (lf 121509793849541)))) (node (node (node (lf 1225023082331373585) (lf 14027448525) (lf 140204578889967) (lf 1157552659529269298)) (node (lf 128105521160357) (lf 122610245001371) (lf 9371864816135868874792) (lf 11946524722)) (node (lf 65424633159703) (lf 66527500509225) (lf 9371846809433940754486) (lf 135251876560946)) (node (lf 9445588753034933305504) (lf 68727329169461) (lf 2105366) (lf 9445588753034933305504))) (node (node (lf 118759605141657) (lf 133055269994707) (lf 3482023) (lf 141303620386932)) (node (lf 103365704188044) (lf 16980353229) (lf 9298086849239174463532) (lf 11945787414)) (node (lf 12416622745) (lf 16040943819) (lf 9298276008120105762874) (lf 134154512400466)) (node (lf 1695945) (lf 65978684325942) (lf 15570575464) (lf 1695945))) (node (node (lf 122058542678175) (lf 9003002018649834406084) (lf 3440993) (lf 141303753916524)) (node (lf 16174686381) (lf 2105565) (lf 9371765740242601426990) (lf 1261676)) (node (lf 12685107373) (lf 61580100878382) (lf 9150666037728258162766) (lf 137447141638166)) (node (lf 129206509478091) (lf 136905775456473) (lf 141298251284516) (lf 129206509478091))) (node (node (lf 98967590600869) (lf 14564384921) (lf 9372026936926361485336) (lf 14093533192)) (node (lf 1482805) (lf 15638241477) (lf 9371900848231422787630) (lf 11945787430)) (node (lf 9371806279240076607646) (lf 1153054011328954544) (lf 17248632840) (lf 9371806279240076607646)) (node (lf 121509793800333) (lf 9372081034555501134042) (lf 141298250907684) (lf 121509793800333)))) (node (node (node (lf 936845490254913676) (lf 14027432137) (lf 9445881521099197104318) (lf 1157560356110778418)) (node (lf 1044936280432255140) (lf 138003407790235) (lf 9298113868637915480104) (lf 1146988)) (node (lf 1107989974287311026) (lf 132506789388489) (lf 9371909859828724056118) (lf 130855037943876)) (node (lf 46184589230149) (lf 68177573347380) (lf 2105382) (lf 46184589230149))) (node (node (lf 981886983952629915) (lf 64327135158341) (lf 3440913) (lf 141301337915474)) (node (lf 130854635831471) (lf 17114587355) (lf 9150548925446248644652) (lf 15570108438)) (node (lf 1531963) (lf 68727060930605) (lf 9372026963314640552008) (lf 135255500439656)) (node (lf 1646665) (lf 140204310421719) (lf 15973228654) (lf 1646665))) (node (node (lf 1319071) (lf 135804250415315) (lf 3424633) (lf 1157562559160598638)) (node (lf 1466419) (lf 1777825) (lf 9297996778346138517550) (lf 16778477690)) (node (lf 12685058205) (lf 9372026984762366017742) (lf 9372081009808703979598) (lf 107759387836454)) (node (lf 119860593524939) (lf 9445854496202495295672) (lf 17248632986) (lf 119860593524939))) (node (node (lf 30239724216359) (lf 14564270233) (lf 9371864809538799108124) (lf 16375513096)) (node (lf 12416622771) (lf 15369543845) (lf 9371927869829187059758) (lf 15570108454)) (node (lf 1564849) (lf 16443662515) (lf 141303619682312) (lf 1564849)) (node (lf 1695823) (lf 9298289549712696230074) (lf 1125990077601628196) (lf 1695823))))) (node (node (node (node (lf 112711552868493) (lf 16040714443) (lf 68727329366077) (lf 141302814277670)) (node (lf 1384489) (lf 121510733439131) (lf 7379481348182792060968) (lf 1126007667169984520)) (node (lf 12685058213) (lf 16577847527) (lf 9372080992216517935150) (lf 107764085456946)) (node (lf 1548449) (lf 16846315699) (lf 107762945196100) (lf 1548449))) (node (node (lf 14228357272) (lf 1728595) (lf 1056889) (lf 1157559257807093828)) (node (lf 1417261) (lf 8389369885) (lf 9371729710346070769708) (lf 107761535320086)) (node (lf 8120639529) (lf 9150666052579048063176) (lf 9372080996614564446262) (lf 15973564526)) (node (lf 125907840344261) (lf 9298276040562678857908) (lf 17248583748) (lf 125907840344261))) (node (node (lf 1279072875734892573) (lf 14832804051) (lf 3522857) (lf 141302814310504)) (node (lf 7583703085) (lf 106390194915959185433296928) (lf 9298239971626505338924) (lf 16778215446)) (node (lf 1126004373065261234) (lf 61579966644268) (lf 9150666036628746534988) (lf 134156391448686)) (node (lf 15638012101) (lf 9372063017957162926262) (lf 17248993398) (lf 15638012101))) (node (node (lf 29140078370853) (lf 1108007568621101266) (lf 3416479) (lf 180232)) (node (lf 102816619602099) (lf 1925349) (lf 9298077843139431333934) (lf 115459727441956)) (node (lf 12819325111) (lf 9372022478413690945710) (lf 9298276023513268551766) (lf 1126010969463406642)) (node (lf 59929625468997) (lf 69827243499579) (lf 141303619993716) (lf 59929625468997)))) (node (node (node (lf 112161729937549) (lf 5436448841) (lf 2089087) (lf 141303753916454)) (node (lf 57727112224777) (lf 138003676356819) (lf 7600959370658021179432) (lf 1261708)) (node (lf 30239992635415) (lf 66528037642313) (lf 8855392017465150701620) (lf 11946262578)) (node (lf 1450145) (lf 68727597867093) (lf 141303217225838) (lf 1450145))) (node (node (lf 47830836387863) (lf 6040502355) (lf 2105585) (lf 141302815080552)) (node (lf 103365905588388) (lf 14832804045) (lf 9150503889449974857772) (lf 1261590)) (node (lf 12416639129) (lf 9150666052579047833768) (lf 8855419042361449857082) (lf 127557442535506)) (node (lf 125358554284229) (lf 66528440148023) (lf 2105546) (lf 125358554284229))) (node (node (lf 12684861581) (lf 14564368581) (lf 3457353) (lf 1157562558757945448)) (node (lf 16174686383) (lf 2105567) (lf 7896026214343152943150) (lf 13154598980)) (node (lf 8389107765) (lf 69826572574767) (lf 9372062994310682837068) (lf 107762474844182)) (node (lf 128107668906181) (lf 113643749955258445145505848) (lf 141303216979990) (lf 128107668906181))) (node (node (lf 99517413531813) (lf 14564384981) (lf 9372026932528314974224) (lf 11945787400)) (node (lf 133053122248883) (lf 1990891) (lf 8855392014166615818286) (lf 134151425392676)) (node (lf 12819292319) (lf 132507192074417) (lf 9372081032898448162936) (lf 1071972167417954386)) (node (lf 112713566560397) (lf 69277487677498) (lf 141300801503268) (lf 112713566560397)))) (node (node (node (lf 10035389090458612408328) (lf 14027448521) (lf 140204578889951) (lf 141299190431794)) (node (lf 101166882300068) (lf 138003407855819) (lf 8855364989270316662824) (lf 13154484292)) (node (lf 135802102669491) (lf 65978214719560) (lf 9371864823832450269238) (lf 137450899849266)) (node (lf 1613893) (lf 68177774944340) (lf 1319066) (lf 1613893))) (node (node (lf 120409073885339) (lf 133055538430163) (lf 3514795) (lf 141303754604662)) (node (lf 846773498580074636) (lf 14832738461) (lf 9371873825534146887724) (lf 13153894422)) (node (lf 16711622837) (lf 16846250187) (lf 9372062984415078187066) (lf 135254024044626)) (node (lf 1761481) (lf 69277219209270) (lf 17248878696) (lf 1761481))) (node (node (lf 270365) (lf 1761367) (lf 3490145) (lf 141304022384748)) (node (lf 11879653521) (lf 1810593) (lf 7600896323561772761134) (lf 15973171310)) (node (lf 12685107357) (lf 69276682272814) (lf 9298239990318203011150) (lf 1126034055449444374)) (node (lf 129207314784459) (lf 136905775456441) (lf 17248239654) (lf 129207314784459))) (node (node (lf 125355869667493) (lf 14564368585) (lf 9372080980121890029592) (lf 15570108424)) (node (lf 64324987412517) (lf 15638241445) (lf 9150548926545760272430) (lf 13153894438)) (node (lf 96718788214909369626001440) (lf 16577896691) (lf 141301337702408) (lf 96718788214909369626001440)) (node (lf 990906280989769924) (lf 9372081034555501134010) (lf 1157555957124677668) (lf 990906280989769924)))) (node (node (node (lf 14295474329) (lf 16174948557) (lf 9445881518900173848766) (lf 141300801765444)) (node (lf 3959808045) (lf 8191345281055680184474) (lf 9150666016837537234984) (lf 15973056622)) (node (lf 135252279746738) (lf 128108474212521) (lf 9150666024534118629430) (lf 135253084520516)) (node (lf 5100863557) (lf 9298276040563618513108) (lf 11945787425) (lf 5100863557))) (node (node (lf 119859250954395) (lf 12544308438262711230532) (lf 3457297) (lf 1157555960211685458)) (node (lf 15973351599) (lf 14967038159) (lf 9371909854331165917228) (lf 884758)) (node (lf 8254873651) (lf 62129722466349) (lf 9372081006510169096264) (lf 15972810860)) (node (lf 57729259970569) (lf 9372063017957968363734) (lf 17248927854) (lf 57729259970569))) (node (node (lf 1319069) (lf 16577667287) (lf 3449251) (lf 1157560360539963508)) (node (lf 32439284441139) (lf 2105553) (lf 9371783754641110941742) (lf 11006165028)) (node (lf 16980091061) (lf 9372026984762366017710) (lf 9150666041026793046100) (lf 1071964470836232230)) (node (lf 128656686547147) (lf 2056315) (lf 141301338292306) (lf 128656686547147))) (node (node (lf 29689901285415) (lf 16711884953) (lf 9371765731446508404766) (lf 16509747208)) (node (lf 12148170917) (lf 1099005867796758692) (lf 9150666020136072118318) (lf 884774)) (node (lf 1564833) (lf 16846348531) (lf 141303753916424) (lf 1564833)) (node (lf 14027448523) (lf 9372076526007534436538) (lf 1157562554194542628) (lf 14027448523))))))
set_option maxRecDepth 524288 in
private def p14890 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc3c136842b0a4e10842338049067611a40038516833b0e340cc8429085e1484216852500021454187826d0856149c16f82d50c8e0cf419d84a90a2e06740fd8007001211a423c80490252049423981a7804214220cec253033310a42178521085a14940008515061e10ac293851b071e06640d785fd05f2192a0ccc42b0852149c21685250a360e3c21785210002145418782df05aa06340cc851703f6069c0ce8653067a12a4003800908d211e43df826a834f0b5416f84290856149c2178521000214540cc851703f610b4292830f03220634323833d0952001c004846908f209ac0938125091a0f1c284419d885e10b421582f3073e0bb4193419986760664311409d85f206c2000c429085e148421585270002145c19d82cf032606440c68189030206dc02a844b0b9a147423f802f08e500062bc842905be064c0c8818d0312060404e848d0036112c234800108e50276216842b05be0b6c0c8818d047e09a4329819d061a074404e81a5034e04241d3419d847e09a43298647063e0674216842b074e0e7c07a837d01c2185a0cec23f03ca06f411d81a5033a188a134c429085a1494215852705be0b540c98191031a0e3c1c8851b0a12069401181fb0036115c005423f885210b4292842f0a4210ac29382df05b60b540c6833d0f8212a400c8469047e07ec0e88009061a11e4134804907221ef2134c429085a149413481b70a39012621584290a4e054c153805b085a1494210804884d710ac214852702a60a9c02d842d0a4a10841c7826b00930f44024845a847f10a421585270f8210b42928421032e069428d838f04d60a943d8830d07a2116c2188453047d15e6214842d0a4a10bc290842b0a4e0b7c16d8191031a15e41868311091a15ec0e8809d067a0cec17e84a90a2e01bc0d28509074e0e442be4047885610a429382a702a6011a2bcc429085e1484215852705be0b542bd833d067612a428b87c10af21ee40fd8007001211a423c805b01960a9c0a987b708760126218844100911f06214842f0a4210ac293833d095210b4292818d0f7f049c092848d0f7b115c2844579885210b4292851b04d610ac293838f085e14842bd833b0a2e0cf42548421032206241e8845d086610f42bc80190afa11a417980cb074e0e7c3db82ed016e1eee03783288f6f001c234805b0f6d1ee6214842f0a4210ac29381a50a2e0cec2bd47b78426005a233c153054e0f44204845b08ce11923dac18d08ad1ece140825704711ec60c8818d01351ebe16f82db03a11eb630a813f0c9d0d96330813f0c350d8e1b282eb06c51e8e1c287a28f570e1c0a180f28f53194405c86088eff0bec1be877e8f4f0c1c1ae47a5878219523d1c42b08520fd414d829e8f4306440c080ba88af034422b479f82f602ea3cec44901f51e6e12980288f330bf403c479785ee01e23c8c2bb0f2e1e421bac42f06e91e5e15482ab03611e561b483548f23085c0e282e2878f01bc04e43c387860bb41e34787870603c23c1c43308b9115e0378096886f10dc22b82c68bfb0bd40d7445f8bfa17fc0ca444b80c2175416d81948887012407d844308be112a3bdc37f05e11dde17e81f68bc300942f0802a8bcb03fc07845e184f617522efc0ff004917761c382f08bb7018413e80348bab018401a444d860e0bc2212c33305e105de21282a702ee012422684670881147e125823689df071c0dd44e785f60bc2272c38305e11356084807a894b10bc21584290aba0d3c2ab448388561294273401985be064c0c8800700310a7e21784290322060414f8333090602ec1af448386120a7e2158429031206043bd829f07f60fd41c38144853f1dec21584290bba139414f82e907ee17942ef8181032202f409e82d5085e0b6c241825509aa0bdc05c85e70bc6176c2f0823d06d213ba26ac5e30eee175405480a489070bcc17d8189032202bc0c68099085e178c2ea84830bc10a7e272829f0a3e0b542ee82810ef610b421482db032206340c080bd05e20de41bf838704aa187408e86130c32186c30880b9047a135427a83ad09e1139614f851f0bba0a043bd819103021e1c27280bd05e20e1c30c842d085206340c0837f070e187408e80b909aa1e0c11744e585ea17842f182fd031206440578181017a179417a818d03220bf404c842f085a0da405c84ff0912129418a84e5034e13823c3c42f032206340c4863f0c260e1c17882fd05ea17c404c80af0c7618f4241c08b01520da4241429f8bba0a7c2ef458383de06c214fc42b05da1e1c17282d5059e177414f842d0ef2179c17282810f1e08b411d85db036207bc2c1478f847a08b23c3c77b085610a4176878e8ba30e44071451f8bba1e441bc837f0ba2177a28cc42f085a10a4292851f069a14622e8c5e70ba203740c0818d023a0a04216842b01c21e1c11644d5885a10a405c84d509a21e4e1d5822e8f2303743bd842b08521e3e0c48181028a0fda3c6c65f047a18a22eec2970bb9174608885d08f1704440724789885206340c0811b07811e1e1c983950a45174608785d08f0b03dc0714783875e1e061d885048eff10b4215810107411296217842b0efe12923bec42d08521df23bfc42f08560cfc1a085008efb098c1df44a5894a0cec251477b866e17723bcc10307411dde05c85e48eeb0cfc1a0856a8ee718fc3b8c0b90c09) (q (ReplayFast.packedGroup 6 0xc7e14e83f4861f0c7c1e3848b061e121a1f3c42f085600bc2b583e30a5d0f961c7849a87a310041f643ab867600121d3c1bd010e0062198c28107dd0c7e217842d074d0bb62ad84eb069e155211fc30b08520bb4175842b06620fd414083f7031a06042ce85c7053e1e8c14e81430b6608fc184811d0b4616fc088822f063e0eac28c43c786220c4c27143a789fe122418a84e08747089421784290a520d3c295436b821a0392198c30b06610d5e26c83e30a010d4e24b8499061e123a1a8c10f01c90cc61848330842310441ab4001885a10a41088001075a0eac2674001885210b41088001075e13e2198c5cb0b7e171c208831e865f02e42ce431f805e0c142db83690b750a9e30281110c250a961d883ee84d70f9c1f2800284d3128c1a684a0847f0b7c1678309041908961a98351005d084e2a28543067a12b2108c4d10f0213da0e0c22501b6006a0dbc21d05560b8a0d3c2c9059a07e20cec271057e085c171419986fe0fda0c9c42f085a032e1828059838e0162061c30b07021df201ac1ef0019000e2158429018614fc0c982df05b606440c6801b08e200d40018476818706d421584290aba030c21785bf0f420d8a061c42b085200bc0c8818106960d440618506802b032c109801482ef094c0d7416586ee0bcc0a9c30305e1054605485f0829f0ddc17841298bd604fc2ec412786120d72092c6070c9a044430a411b8c1a17e4044857c80b30bd4193402f885210bc167818103260154240805908ea046c0178564823710a4217805908ea10bc21482df032606440db801b0a7a11bc001c0030ae503ee21a843e8193095c11540c787ee195a05bc18d0302046a021c42d0856010a048c6170caa06340c08090813b0bec03c402f805e1652037c2df0326064400d4059832206340c481810895011e129809c804306440c68096803b012c1504005885210ac2a88005085e152c00e833d004212c200ec57b000a17d42148191031a0072021c37d0ef1007604b860901121252002c429085a153c2158551085e152c0028495062200742588077067a0bdc323401d8086042400e40438086011a024c191030202f2023c42d0852153c217854b000a125418885b6808710a4216854f08561544021838f0a820074039842f0a96001424a80c9024e06440c6818106520c0418180bd09d21ea420380ff0046047423e800100ae05940bb4043803a01cc21684290a9e10bc2a58005092a0c4432583290602011a00ec42d0852153c217854b000a1254188842b0aa2143403c839105f60bdc3254005803a10a4216854f085615440028391071e14342a0806f00460042002c01d00ca10b4214854f08561544024846d000a11f400882a702a601bc286812500ae110a002c01d085210ac2a8842f0a9600140214049885210ac2a8842f0a96012403784b1067a04243294049885e10a42a582130196016c032842d0a9e10ac2a8850d029e049407d8449086210ec00a401d83220624059801d085210bc2a5842b0aa2010e258833d0ca6007e17d84d4803b10a4216854f085e152c0248311092a0074215855107220e3c286854100de12c400f8042803b0b7c0c981910039012621684290a9e10ac2a8842f0a96012428680c700b201bc05b84b108fa0cf43298023071e150202cc05905ee06440c480b300ed031e21480490212143205bc429009214342158551085e152c16f8193032201bc258801d003d012602c82f7085a10a42a7842b0aa206340c080f507220124329877f0742185c1bb8655012302443044049885210ac2a8842f0a9606440c4804881230474088800080b306240c88429085e152c21585510c8e012619e80b30961011e32c84290322060405e860d017213a2021c02308f900860c88189015d007e02180a7067a004c2c6401986620b941974017874e0ba41d14001885210bc29080010a2a08442168525061e10ac293801709520cf421080c706d61164218844102a2194c1c88509003e11cc02c81990046011c23c4017885210bc290842d0a4a000428a830f0856149c0c88189002e0e4428480190a2e0cec32380af085e10b4039806f06610066214801f08e60164217852100320084004800708f211a406587b7087610c4220804680430064214842d0a4a10ac29380170722142400f8473025210bc29080010a2a0c3c136821105be0b540c8818903f602dc0cb806500de070424684510192024421c8446802f10a42168525003e11cc0948151085e14840008515061e09b4108842b0a4e108416f82d50ca60f4419d84610a2e10d422780190382005c0cb81fa803310a400f847300021454001801908d1007e0cc8429085e1484216852500021454187826d0856149c21081910312069c0ce8021003e142423c814f024a0f44024845b016e10c4032879c833b0664214842d0a4a10ac0ce8526834f05440cc8429085e148421685250856149c254833d0ca606761c881a682a30664214842f0a4210b429280010a2a0c3c108842b0a4e10841c6819d05e60c9c17683a1047e12a4063833d02a20dac22c843108ca1024153802308f108fe0ce82f3085a10ac2178001064e0bb41d087b50661005e214842f0a4210b429280010a2a0c3c1368211084204a41e8845d0866012402c843d08f2001423480cb002d0126214842f0a4210b429280010a2a) (ReplayFast.packedGroup 6 0x10c432f82fb086702a42fd443186d200bc1f08432868f037408d80c70b6e0bcc17b8347080202a42fc434781ba000c20882d50b6e0bcc16d852705ea095408d80c7085e10ac1a3865f0c5208f42b0833f03450d1e174823f085210b41df832f03721e841a2c003085e10ac26c84ec823703740638345074e10c406e80c7068a000c20082f305ee17e408d8068868b149c06380dd068e117c31d8369068a100432082fb0be2111c2bb445f8a4e031c06e834707be0b9c16d82d5059e06440c6818903020bd417982f704aa19042f88401069207940f084a100da0a8407a83b4868f0d1c06e80c708be10cc1f0834888670ba411f8429085a10ca22fc2e703ca078414082e9047e10a42168347086710cc1df434781ba031c29383df068e0e9c27c841108560b6c16a81910312117c32f840108da0bd417b862904aa08f405784ba88db19341b4834488bf0bcc17d864d0bf6111c2bf43a7805e0cec0014347885e10b41a384110006100421882f505e60bdc31385f900d20e9c0cf4431805e0da4216842b07660be417d86210be601b40d180f50476005a1d9c02f00060da42184347868e19341a482f30802197a06ec0c70a4e0ba4173842b085203741fa81e10a2e0794331846d0bfe117c1d9451785d208fc214842d077e095c21582e701ba0fd429380c703c2079428b845f0a520bd42954529885210ac17482e701ba0fd429380c7047e10b41df825703c2079428b845f0a520bcc295c3470c9d14a63158645096e198228bc42908560ba417383f50c8a0bf417d862b0a1219821d9c3470c9e0bd4179862b0a2e198206ec0dd076511b6322842f085a0b6c16a82fd05f60bdc31582550cc2193c11e8369079a157a1d9c52705aa0b3c150829f0bad03761d982810a4e03743228663045e09642e943b38502149c174823f085a10a41df8257076608bc32243b3853e03742eb40c7818e173218fc42d0856104400183b3045e08ac1c7826b0476194c23680e2818f149c31e82e9085a10a416d82cf0a56178c29782670caa031c30b80dd0cae10440018569076e08ac086838f01de040c32940dd85d20b9c2158429063d031e32a82e905ce10ac21480dd0a52024409e8411018d14be174823f085a10a41e0810d069618243d480848a530ba429480e48a5708fc216842904ae09641df86548a5308fc2168429021a044c3d2452785ce0f1c29380c30b76172c2e38411005e000c1b484010b6e0bcc2e1452785ce08fc21784290f420d7c2df45258532078226bc04b00750e8e1d184d68a4307bc0ef451d849a08d228dc13f01c90bb616f82cf041a0bb2189c30d0f620c4a22fc191031a06240c086570152117a28cc4110cb10bb602482ec896701242594485821a03d40774199885e10ac2428311098d016e0c481810332016c0a243c7870a0f1a28bc42d085610a40d1806d047a0e4c1ca84f90add145611f842f0852081c1ae450d8532179a284c23d0455141e16d82d504620952265c42d0856132a280c23d04510d5e217842b06ad13ce1e6865885db12cc217842d08520bb2278c0b9010913661a6850089af135c217842909b2137a265c4f109e60e4426544f98c86104432244d9869a136227bc64f0822193225bc23d034509a6217842904d112ce112842f085a10a427f834d0a0909a62598269094d12ce112842f085212cc1a784b6861f0c3c112831289d7014c0ae802885470aa415144e9870e17920b0c1610165139e13b826f0375138e0e281ae868f0da41a344e18b4a169c17144d581720202267c259045512c619283a48953045404144a5847608d214dc29b08e9128e00d800e8943162c2c481948937044403f44998222038224bc21f06e9125608884738106021c2398078891f0434041448d850208b2245c385046e08d412d828489130ffc1fa81590819048e09883da823f048c0bd811e890f021c0404481811a020a22dc2f508b5091e123823688ff045408886b488fb071c12585fc88f304ec1ed428f870a1092142c285051e0b8a23bc3fd081a05e420f4475870a08e2239c0f501c111c610f837288df08641b9446d81ea005a026c03b00be0134171446986f20bcc17844678226110a1fdc1bd03350fe61fd82ef07f11196044806888c308540d6445d822a021222dc1c70359116611d81b088af0cac193813b04e709cc1ed445585ea0bc2229c0a900d9114617e807a889f088400d427f84fe00a20fac1f50361112e0b78054889303d40714447811e01a2221c0f701c111061998309084d10fe053807a887b012c008443b85fa06c221cc387028603c2213c37909cd0f3e08180f0876b012c0154057884e0f3a022c05700890b1e22a82c680b70cdc1da401580b60052099c13308ad10d611284a48037018c00d405380be014a02ac05d00a90dce2178372881b10ac20643dd885a0f7220fc429083d0f6e21683da883b10a420e441b8852106a20cc4290831102e215840a8383018c0e042a5809600fa062c0e5054a08ba05fc0bf02fa0312210c4210c1510ce12b822e87df10441f74199885610a40cc44318802192a210c6190222196a204c411005d0ed62158429053a0dfc1fa4353879a0ed2189c42f06a60c4c18a83110a710c4e217842d0aaa0c4c29d44078532078a1e3c42b08520a5c1fa429f853a0a7a187c42d061d0d4e217842d06a5))) (q (ReplayFast.packedGroup 6 0x10b421480c306f606a430b86530caa04fc1e685368353000c01783690337100432c40c3818618f2094c0210b960e241be863d076618fa063c4110c39031627c863e8133196c0628618804316ec01085af003a08fc17883350b7d010e09f80e28043007411f82f10b960084135804308020f84017833d0b5e00140ea834b0b96007411f842f085a06440c48181017a09a41d180af028e1dfc039c3b30c1a0ca405c84868087172c010826b069616bc0c88181065e02f409481d50906029c0524021869616bc00e823f085e10b421584290322060403982f10132010c1e0810d017a00843bf80c70252076427d834f0ad504a621a8344818f172c20084f10c1900861a581910302010c05e842d047e10a41e0810d003a0bc40c480af004209a405484f10bd9010e2e58073003a08fc1788099082206440c48129015e037401080c70802010c32f40c78856031c25a41298b960264208834b0b5e10bc215819103021dfc32f8401025215ac0ec8435017a0d12094c34b0b5e10ac0c88181069e0d3405e84ed03b213ea04cc34b0b5e10a40c88181000a07540eb8553044a02f427e40738b9602642008003082206240c08147047e10b421483d1027e04a430e83bf0782095c0398369069e185400e842f047e10b419480870b9604fc086807f0c0101ce2e585af003a08fc1f3829905e2184c0eb8501045201cc3084099803a10b4215819b03520e7c1d0823b01ea172c1068099027e07da04cc61d0c2202640c98614841b172c00e823f085e10b40fb813f0c3a02642088615074e0fec19341f78b960fbc071861c8353172c32f836507dd066e216823f0f1105461ab802e804316bc0ea81d90041046e2d783350a2903ee1c48238808b18fc12c865a802b011400a80fb0889030e1b4863e800b0e9c0024021885e10ac01084ad09860cec2604021814e10bc2158775004102661b4840880e7007422c4071865e16fa00ec2e7085e10a411f801d00931e841af4021885e10ac109401d803a012417b802080931ec400ec01d085e10b404c807302360da402480190c5d01260de80730236066c19f809901860da40248071003a0ba4216842b0bde18bc17a82f30c3e18d40a881a100da08f41c9862d0ab206cc11a419b8132046c0398369003a10bc216862f05ea006430f8199837a067a08dc0c300920074217842b05be0b3c10685568187030c08d82f3003a18bc02482df059e1ebc10683128237007403885ef0186187c039842f085a046a061c073003a026417a82f90c5e18d42008639018618dc1e682ec818710a421582e705d20fd4140801d047e10b41df80c304ae08bc31640e18f060b1a024c099044a07f407080490689054600e861f04760682070c01d00e217bc0fe8073013210bc21680e105ea0be4317863506d205440d48575011e0f9424f415180920c3a070c0730132007416f82d503ee03841a683aa81c3007403885ef0c3e01cc217842d01c2046e31a82ff003206f40cf834100da0e540d040e1803a187c16f82d503ee01cc217842d05e618bc07083410922151c18a819e81c3007403885ef003a0bcc31784470ae9031e217842b00060d342634073803a18c2038c01d0c62007417b82fb05fa0264317836900e218bc31a861f085e10b421582db05aa15b41e68637018618b412a823d0ac101c600e82fd0c3e0b7c16a877705f618d417b862f06d201c417482e7085610a41a084010c720fd40398317037e15d2039c01d05ee18bc17d863505fa0ba411f842f085a10a41e68391071e18dc1df85070a1e01cc25c4071885e10b4038854709220e3c18a819a813300743194071885e10b4215854909260c442a6401d8132031c00e82e905ce10ac2148191031202bc17e82fb00e203841fa82810a2a18943c7865880e30b9c00e80710a2a1942070c5150cb901c616a80990312064405782fd05b6149c17d825500e20bdc063801d05ce1454217842d0856189432c8649047a10042b085630622127204cc01d05ce145404c865b02a2038417a82f909e61922070c2e70a2a00743128151018e026432d811b0686149c21482db059e099c25f83ad01c1054604c811b0686149c21682db059e099c25e409982360d0c00e82e70a2a1944217842d0856026426484c5067612bc0a881ef0b1d054600e82e70a2a031c08d842d05d208fc21483c1021a1894070c22b018e0074216842b047608f407086588133031c1738515003a046c04c864905ea0bcc0a84099818e0b9c28a801d02360d0c1a382fd05f21964115830d032206341c7809903310d1e06382e70a2a0074174842d047e10a41e0810d023610ac0a883470476038600b80f50206038430c434785ce145400e80c702360d0c0a882fb0bee0d1c18a8068868f0b9c28a801d034218921a1c01d05ce145432880c7015217dc17e82fb02a318942848658823700741738515018e0ba411f842d0852095c1df865b04b2173a06ec4330ca9031e29382e7003a145431f401d8a4e031c06e811b068e007420083550c8100761a3811b018e149c00e83690c760bdc0a8401d81ba0d1c29383df0236029c06382e705aa0b3c0c8818d031206041a181e50942078400e801086ab0bec0a843478236037406382e7068e0da4218834303ca07840ef81fd05020d5404f83ec88630374063834706d200bc208811b0802) (q (ReplayFast.packedGroup 6 0x1c614b81e080df0dfc226405b85560abc11b404d80220034069801a80930cd40f881de8003000402640458002122a017c0010509008600081b6803b00040ce401580021e42003c00105c5001600081948007052c0bc814c8003000c0038379000a000430d85af066e016c32f811b0cb2183405c8111010900060c680050b5e000c19b805b03020474000801d005e0f34010811b0b5e000c19b800500b610bc21687a109fe0054268402f800a00842d78003066e016c08d865b0f2a07f4307829f03c5007608d8070802b0da42104001823601c42d78003066e001402d801d047e10bc21680010c1e19342438328800316bc0018337000a016c00a842b0f42000412b802f0c2a181c092822b09320e54269402f802a007411f842f085a0ca40c980870a120014308849b0c05008601785f50042001430b811b003a038c3d480f5087e0292017c021000a185c001800706f21e143294021800616bc2158429027a0fe414e85e2802b16bc0018337078e001c1bc86410c7a001402d8643002a18ec1e6811b0c7e12cc3b88794802b10b4217823f003a0ca404385af00060cdc1e3800500b6190c30282a70105001e00285af00060cdc2158429031206041fa83f7053a0512002c5af00060cdc00e823f0bb9000e01082ef085e10a411f80490042172c037837706fa000c32d8619027e1e2c305400380de01fc001802106fa172c05c813f0c01000e2e5802100de0df40228003005e01cc2018405067a00140c48181028e10a40c884ab0166001c004846b002a11ea039c02100de0ddc039407f804201bc1bb807f00e701cc32a407f804201bc1be8045000600bc2e585af003a08fc217842d074e00141b4833d014a04fc3d68585064e07bc0de819f0c2101ce0c48181004201bc1be8147008a02442e5842d0852185c09f831f01ca0ebc29b406f808a000c2e5802105de16bc0c4818100fe01bc09e81470706170c20086550f520fbc108828103fa078a037c5cb008a000c03f801d047e10bc216806f00e6194a037c5cb008a000c03f806f004206440c08401027e185c1c18655013202f42e58045000601fc2008091044e008417785af003a08fc217842d08520b6c16a8505071e0f3410884f50c8e07f412a8327034a077a04cc0450006172c20087a880ff066c328406f808a10a40c8818100de02f430680b909bd01be2168429008a14dc00185cb08020e3c1c885e30a5a142c0118331007d011604885cb004210b42158189030201141bb8383028e026430b8653027e01bc04c85cb004201141c18617027e0ddc329807f031206040a3842f085a06442e88531069e02f426d409981220084022838306ee172c04c84010c360f841f1842d085208bc12b836b0785026604f82570132172c135822f0121027e0228429085a0f0c0108383016d026603f8189030200840228383028e10bc2158191018101fe0c48181004201141c1814706ee02442e5842d0856194432c8619080204fc037c535085a10a4072810d0786038c12b83930455011604885cb00420bbc2d7801d047e10bc216806f0cb601fc022837d03aa1e4c1e682810c9204a4193404580de196c03f83ad008a172c07280c680ff01140378021085a10ac0c48181013219641be814700fe14d204cc04500de196c3288091044e172c010842d08560b6c167838d08020e2c29a80eb0a460ec41338566808b172c037865b012209ac1f187930122089c216842b0132159c02285ce81330b6c167826680ff01bc32880910042172c1f0840101320df432c406f8b96104403780b90c1d01be2e5841100de197c03f80a7003e037203fc5cb08220084037865f06fa031c09f80a480df172c2088655085e10ac0c88181080217a4061813d00fe01bc06284c7013e02f40a840c58caa007411f842f085a06440c480a7015e1eec236406f8122089c1c685af0caa172c20082db05aa06440c481d904aa031405981ef009601bc00640c5803a10bc21584c700f6037203fc5cb018604f40108091044e0e341c584110caa007411f842f085a0d3c0d48329010e0314076810d00fe183a062c38d0caa172c20085af003a03d41ce823b0f1a160c2c940c380420244113838d0716172c2088655080210bc21581910302030c07480c0818702442e58411044e008432a8401071a0e2c06180c5085a10ac0c8818103b20d3c05e84cd09960e4c28141d9885e10b4215856d0a220e4c2b040c5803a10bc11f842d064e0e3432a822700420bbc2e585af05b60b5412a81a503c20a041e840c38b96104432a8021003a10bc21581a908da14cc05380dd01d201ea048c0210b960244061837b070207540628651082219520eac5190cbd0316048802101860e042e58389018e04fc20080c483530da427b40c7818e1862062c189030200840618389028e0e04048842f085606440c68533017a047426e8513069e1082061c0910b960084217842b032206240c0863d0c7e03141bb83830c82051c3098401027e0306299834f01821372048c0210b96000c048837707021904200863c8123000c01785cb0042030c048863d067a1004320837d0c2604fc3b980a4812300841c4809100420dec00e842f047e10b4193800305de172c2d784010a1a04a60da81e2818700842e581290186191c324863b06f60eca061c1890302051c01780210b96) (ReplayFast.packedGroup 6 0x2a02bc1eb018d00ce0f1819d014d00c61b6821d0031004e0098057006600c437c823b05d21c9c11a82630e560ed40a6c6af027b02e422e4031806600c2028c6ef047a1b9a019c14d047604f417482e7046a00ac130825b00a206e4019800682a3086c007413d8476054411d823d076a1b4a070c00703d607fc0ef405783260384372813d0df2065c17f8729061a015c33c80f98112135202bc1a101f21cb402b840104da0e5a09ec01301c21c9a07cc02d01ee1c2421c86d080af068c0d0820f05d200b40f384010b5a16a407b80f9072e1c2410681fd027a015c1f58463082610da070c1930026080417482e7034607940f081df05060a340ff80e10b8209c2070c2cf05ce068c0f281df03fe07841468283050201c40cb82e905fe0c3407085b90e8a0a143a186bf03fa119c38740e18346068410782e9005a079c07b80f905aa0f44200813d07d20e5c10684230822104c13680570b3e038216ac5c904e10b3e17482e70b7a068c0f281e103be0a0c14681ff04e3001c12d8270850b098c17482e705ca07840ef807105060a340ff800707aa0efc094c129078908060c982e70346079429286c88327080414286e503261ae2156c6bd0296199a0c9c2e90e52064c384867301de0224247428584020ab41128735050a00b4398428585d203dc38580ef021a0a12163c08901050ab611286e684031be411286fa83e30aa415781e080631ca411e87208027004c01881f10e561be410086b8854f022404586768403045404180890ce5031606286fc83e300c4009819705d20b9c172820103e208ec15382ad040e01240f182ff029a0a7c0dd82b9059e0b1a14fc2e705ca0a7a167c00704b608d2163c2c70cfa022425486c2858f08f433a86bb011212a2156c23b05ce0804174859b0e0208f410386fb0092078c11a828d05590a9e1738201032e17143a582a7047a081c39b804904c20ab612d8006854f0b9c10082e50b8a081c02481e303760bfc14fc1cb063a001c15e835c84e3090c11a426b852e08da100c201006707ac0ef403180260ba436f86f10dde09ac11d823d0dce129412b80290d6200cc08a803084d71b940f8c2e7040e07640ef405b852e01c402d81e2818b052c336401380261b9437c80618e4a02a42328672805b068c1ce834100d9004e174801303e20314030826b053e00b413886bb0327043c221402d818a0a7c07b82e7040e077c0f281a3047600b40c980430e710a7e2e081930e6909ae2d081930e1501862cd81930df500b6030805f005908c610381de83e3089411d823d02a30ed436c40c783e2001a009c26b002608c2062c59903261b9a009c2e9018a03bc3c3810d023205440098415018e1b4a0a8c23b0769004e0a4801303ca021405086d90dba054436a40c585d203bc3c3810d0232031414f84390346079403886d2853f0b9c0ec81e10026052414c82858106022433a4013830a05540ab801283b307940d1401385ce077c0ec8012818b1b9c06286c884e31054063c29700e207c4063426b844a0ba4172823b040e03bc014811704d317542ed823f84ea06ea112c2e7044908c617482310df603bc06286ca83270b9c172820704c606ec0ef804903c608740c940c585d20b9c14c8407033a08e410480c504ba0002118c70105ce08a611e8225845a068c14081e503c1064e1838192816f0bec05b40d38386034a08ec11d03bd04ae096812a80df0ccc037417785f205da0c6c3330319026615c809880e30cdc038409f86fe027a109c3890bc9075e0b581d680ff0ad403f40f3871203ca108c2fd035908361c480f083fb104407880ef027a04341f787b3076d058e0b181f78562102a0ecc21b0035075e1f982bd08390756180845483a70e041318238836f0df41e7403d80be017401e8596829b017c030814c83530ab4029419d83c208540f1419b880e0a641778238832b07bc0ee40c7866e122205bc16700f6031c04e405b842a0e1402d838508ea02dc11b419387020a34131800709ce08d20c8c33503c50606181845480c70c140e382f5065500e62d5806300be00e40e98180831b10543d34039831a077c0f2806300be160401a8193007216d40cf81bf0ae10636031805f03ae0606006858080730c140c682f308d20bc41be82d705a206041138038831b06040c6819103be079411382dd05a2099c18281bb038e164425b85868323077c0f2818100c6017c01a8194831b077c181819105e2063417b8187031e02bc0c44195832612dc2e0419385ba0b4417082d709c106460c0838305ae0b44113837f00730a8402f805d030e05fc01c418d85c20b5c22a81fa8313018c02f800a830316ac2d882990b2d05e6087808482df0f4c1d0415188020d220a7c37d01dd053611d802c829706fc0d040b581fe1e5a058c0b1030a02d2095c18b030604ac0598074815702ac0568004825305c420e412585f6053a067c35d06ce033c1ba411d85fa10ec0f081ad04ee0aec1548217000d037615c80dc823706fc0cf4111855e001a027c107009d03ae162841c81d30a5c23a40dd84e20082069c1ed038a001a063c12d018503160b782c300a9030e06881550009030602f80610bbd00e60a38038817b0e2411a40b784de029e15f8006813f0c1c20a83be813309bc118826681230ccc180846880ff058c2054073811a0c6a027c04f0049)))) (q (q (ReplayFast.packedGroup 6 0x9a401440538612081c273833500a500ae1038309066a00ac273805380b607f40c481df03e20a4c12a820b04ce024404d402b840e01c419a80290056072c099805303520adc0ed4341840e0af40c8429f838e0bd40d78335040e05fa079c28d05060a7c05e40e781e6039c106432781ee010a13ac275065d0936174812f026a03ba125c24b049a0bfa046c08d09a909b6196826d064d09c61388326867b0cf437b42f98506001a170c25f03750b0607880c305d909de17b80ff05b602d4176827700f5082e103820a81370c1c04d401d85320072135c38504d5051e17a814683b30bcc0ec4277825a0be20c7c27705c1024e0e4818e80ef0014055809300ed0afe15f82c106cd0cfe05c873e867b02e438e433b81721cea198c25f000d042e08585e0805f00bc23a416b858205aa197c2ab0572001a195c30b04c606ea18bc3170522001a194c20503fe001c13c818c86330b3419a8318863f0bf40ae400b8096002a137c2990a4a0774177820503fe08dc11c803b04de0acc003431d860a071c17a8327063709e401c41b1840a07fc11f803f01a606c218cc209019d0b8e0f48006812f0cb406c8096830f07fc0c3427d8212007c04e82e3074909ce0c5827305d60b9c13e80d906590c5e11c8237062b0984122800686270bf407f80c301dd082e19a830903760b840ef4111843e044205bc389016d073610581cc829f040c0a742db81fe1e1a12ec0ff05b500560e3830505ea098c1c081bb0072005411c40c382ce01ec03c812d018506361c08237046a0a0c12e8006803b092c28f82ef05d207840d781a5046e08cc177801c819b03343cf809681371054199818d019e0dc424b40558272026a01fc1ad035e085411f403b8076015401f431180960a9402a803a861f0d840b98126821706140c5810a84630ba414c823104710c361218006804f13ac013423185d20b9c14c8231046d0036025800c860303ec11882d282e705cc20d4247848a06c4174824685f3059c06142e586f614720b4c1cf0bf901560b4805485c30abc10e800685bb0eec13942d181c608b41ca83ec853f0904003427d85ce0bac22b421b866a07bc08e42038492086a0e6c203000d02de12580b6802b0aec1548241000e00542304147842a07340d64013846a004c11c40b7828e08d2000c001016d051e000814682230004088423f80020be20fac00103e908c6000827c80670004019421b8002086a00ec00100390086000802081c300040704133800204ca02dc00100b5015e0008056831f000414f40ab800202aa061c0010185034e00080d2823b000408e404580020112017c001005d00560008014800f000400340058002001206bc2e508020e5c06b83e8831300040c381df03c6069411f81ba82ff00040c3817f0289061e0f481de82ff08fc0f14145860a13ba060c26305350176183833509c900060008580807b0cd411840018002062201cc1c70bf9000601e80c10072000201ec187031e02ba000c2dd05a201740c382e102fe00f4000814483eb0be40fa84e3000d0be61278251000d0bb61c180ee85c704ec16fc0d101350b6e16d807884ff09e413f42db85d203ba16bc2bd01f501de17e807682c303440b040e781ce0b4c011803e80e70f340df8072822f045c07e80ee85ab0c1417842d3871208da13ec1f104f904061c480ee816f0df408080ef016e03c210dc37b046a0be40a3400d801a086c026427d84de00ca11fc2a904de0ae40034147847e06ba06ec14702d200ea00ec0dd03da00740f1423f8362037411b4111835e06b41378110842f0c2c092409d82120272008c04b002107ae10b81ea80b70cdc02d415185e60542098c04b09ce072c01340e181c20a5409841cb84fa08fa010c1cb00410386098828b01c10096025802482df0c2c0f3415186ee05ba072c33702a101c619b80708147043c07280a301090b3e05c82858892121c03c426d843e09b2138c32d04db03641b94225866a0dca110c2c10831083e08784f081ab03541df41fd866e078a0f5c2d3059a087415081dc83b30ddc0ec41e7866e1dea0ecc3d30749067e1c3842483270f4c03d8171874a058e0b183a082db0cdc2ee416b82d6107a0aec10f08e504ce19b813282a30a740f0413382620a4c14480e08263078c0ae81e081d705b405d40db84b21d2206bc3cb081e0efa06ac3c502e203aa063c13107b9029e04d807480e30a740f1406d847608b200dc4470036067a016c0a9088d006e19f831880270aec151400f8026003c00d823b005a1b9402fc0f50df201b40358089015219e2028c04b004d00b6174823504b6098411b82e70506029c070805f004d006e07a801b001e03d402881e700d6022433c802d0cf9014637780710dd5003e07a800f03260142007c00f01ea006e39481fd0dc90066044806a801f03d406b819301ae065c17f80f505ce006c0d181e503be031c00780d5034206f40f58019079601ac1cd80890cf9035e37380510449031e0578151018d03560ec80d6801f035406d800e81af04cc06b800e8403078c0ef82b905560a820aec20500ad0046005844f0021056e0ad80ae814f04d413a85d4803705740ad80a7030a05740ad801b001507f6016872480e3068c1ce81e5080201c437941eb81ea079e380802d0dfd064e03680a90e6208f43a040c7815e128a053c0110442) (q (ReplayFast.packedGroup 6 0x67e38286c7019e1a020b9c7090d721be410787268183030436840d380b6017e37c805f0dc901160e180d2802b10341fc401386160054009830b04c6080c00a838103a608d41438291048206a406381c30656073420e80d502f60f72017c26306160e1407d80bd0002011401782fd048205ca022c001020201120b0c07905be01ea095c0c3071203fc10980ef02ce04840c1824d02920094095413180f2058403d4105820a1e5a08ac1150106022c19d845c82230454163866e81d7044402c80eb028a08640d540198e2a1d2c33f80190de101160228263017a074c18583890486031c1f881d709ca13a417f404584c602f41858333033e0114213824a825302f41c4811705ca090c1ee8129018d004e0988012838b04ac0904127804e049a0c9c377032500c6032803081d70b6407541b387060b0202cc30500b101fe15a807e8043089c010415983d2056208bc383022d06be032805e81af0ba406b419385ee064a0d6c2fb04f9044600a83050406016413081c705ea044422d41ab860a0164048846f03160f6a0d4c007050e08cc159803a833308ec0d1416b811600f202fc04100be027e05186b880bf0104368870900be10e2022c263013d00be182838505ea00540e380450492090402c802f043e116a018c08902d5008619b802100a600c2020c041033201c6038829d040a0c420ccc6c90daa02a42328668831b009c36b418987960f0a020c189031a010435580a30d4906360c486a880830a740388337008106260c4868d019e19920c4c3370d1e01c414e80410d29050e051868c80830e1c0a18041058a0ffa020c7ab0286112c0204187804e1bb20bfc1ab00db0a04036413785ea00e40d8817e80d302a403440a1852e0cdc180403184d603a41c28297066e074c13080a105620ff401883f482470f6c091813701dd05f6089851a8263080c131838103a608d412082a3057a031a04fc383013e02f2067c10f058d004e131838103a6004c11a8131054501660318059063a11e2035c089058e12140354045819e011207bc38306260b6a00cc0f7003105460c185e081c30764070815082a70bdc0a9410185ee030a05bc2fd016d030e07f8101018608320b9c4e507e2031a04fc307082a027c13c80c7877e031c1e44159838605620b5c6850d16022c341415980ba061a099c381031a0a3411b40e182b207da015c0e1005504c61668132805f091418a802f062e004c0dd40e1848207140d5402b8262061c070809b040a00aa098c04905de08d402e81c3026208e20afc76708021d9209ac215055e0c32098c241013501fe03f840b02be1142093c30b07020ca406a40eb8636024202ec2e70359012612d8261009203ac07082e700b903ae130825b009207fc0d9831503550176130825b00920174130825b0092026c0ee40e1830e026c0ed40d383e60842067c1c3035d0286244816b08ed024e132833081230c140e382f504e100c6010803080bb070c0d64053860a11a2024c1ed05c500c6131816a8057091c0034027840e0c2419a8031004e04c40704027840e0cd401881df03ca064429080490042089c013830904020a840dd817301260b54367802b06fa014a018c207032200841138027040e0cd402e8201040e0c2419a8031053e077c0b981ed012101761038335052a0a2c0ef809100ba1a5a048c20706120cd40c3829f01a6001c0dd825f01210176103833503be0794010805d096e1a4c34686a10146000434a405d8cca1a4c3488051811200f604080a100d100c60108227004e081c1848335037607ac0c881df055607ea014c0ff05d900861038191005200f40cb820706120cd40ef81e5055600842738255026a059404c819903750086103833503be0aac0f28029007a065c09a805d0042033c10f81fb03320cd418480cf040e077c10f802700a10086103833503be0aac01e8197061203ac14a817d004207ec0dd821f06c2049c06683bb006101460dd820104ea014202ec027005200f409a8207066a0c2417b82f100ba06a4067838b031208040dd8323013906260148335040e077c0cb82ab026a0c2417b82f10352033c10f81fb031203820d4c207066a077c155803d032e0c24075829502fa00840fd81bb043e0ef409340eb840e0cd40ef82ab004e0c2410082a103760af41b3812706de0c8407583c282fb081c1848335052a038401082e080bb0c2419a813505ee009c014803d040e077c155819700ba033c10f81fb02fa0a840038189839601420bec13505ee01740678309040e0ae40dd8323016904d601e81350e5d05ce15e83188123009c1038309066a033c10f8090826b00f433a8029066a081c0ef81e5023504ce16582b903a206ea067c027040e0c2419a8361024e0d040b9409b851a0be2014c029007b081c19a81df004e081c1848335007a06ec10e8191051a00840c7818d01230244067403d804e081c184833504c6098412d8191065e087c1874029840e064401e8027040e0c2419a82ab00520a5438d8187053e034c00380cf0376097c048c17308360d840be8496805300f4155802706120a8415e8319053e1d6a013c207066a077c013820700e200a402d81ef03ca1b3c02981030055014e36586cd01461aba015c6d3096e1b62013c309040e00a4015807100a607f41448026805704d41344029840e0c24015818300a6) (ReplayFast.packedGroup 6 0x28c0a180710d5d001624a86c48007000c0d7802b0016001c00180050022005601380208023000c0058337026d002e001800500e5001e005800705fa11cc08786c480170bf424a40078006001c17e816e800f000c17e837f000e1a64005830b008a07d41658265082e031a005c0030d32001c18182fd00de00bc02e837f007201140fa82510baa013c049841700ee05141e482bb02ce0052004c0b90e65001e1bc800704a606b2003c2fd04a605dc04e8109096100161c380168007004c00280650012000a002c02b000a00440058027004600c400384d50edd0046002802b0e4a02a4232816b0ced002e34e80a908ca1992003c03100d1001617a81c702ee001c0ac81b1026e00140a2805904e60892003c1c702ee001c00580110da1002e01c8251038e05dc22d82f5034e07e401f821f028a032c03180cd00b20f5c1dc82dd03020d8c19c40078072094412781c702ee116c182804702f6062c0c180fd022e02ec0578059043e0704238800703f2002c0e68149028a03c417782be808f116c18282f5009a13940238339028e087c0a280cb00c60b740668362809b0c140e382f500b20f6c04b4047860a0bd42728093067207340a240038e4a000c01382fd009a1c3c09f833f0509000e0018046802f03fc00b404d8eaa05743b4400980560024023806b004e008402f831f0d7a023433340218e1a19bc0468710802f0c4c078400980d6002434d801d0da5002600b806b0006016c00482fd0e2604fc167874704361a82004c06b0006016c17e805508e6002402680210dad013617e801d0d3e008609f82ce8013005c0358009071600841408335023a0644104804c80ab1b3400e8694800703dc0014017802e0152010c10d08020f4411783e901be095c207802080d71c84035804700e71c2418f86b880d700e4001824f04a203dc02d8709007208ec17e813f050a02e402f81cd0192051202fc31f0d81016e38b831f0d8d015600f809d00be034402a404785fa03fc03d879902c20344096813902f6060c05980ed004a0522004c33503a9000e00b805d0072116c001824f03d2009c1ed80908007005c02e82fd0072116c02c8251043e07e400180ff00f600242f0401784a605dc04e804702120c9403f8016800b00e412881590362016a001c05d05fa0c140e3803908b605dc12782510baa047c1c5805907b60b5410f832d04da0d6c0fc81f501b207341ac804f0376001404c82c302ea135c001402f860600ba02fc1090f35017604a8104805700ac00986e68083010402f402b80ba1b7c03986e5005601ac370402b8dbe061c05c802b029d01ce37186ef047a1b24335814b0dd20c14006869080d71b94069818680bb1b94364801d0d2100d60258025025e1782008c04b006a004202dc0930289008e0f7802305ce01742c181b5047612340ca402383de148401181e0801b068c0d0822b03ca06f412b800d037501360f481ed000f08fc0b48006809303d42294011802202bc0ad8150806b062c085401b811e06fc00d40338292055c2f0402f85b20f540e78270805704340424023836a05fa010c189073100760f7804b001a00d402685210446017200cc18b0021004e009801d0032008c013802080270074011812b0025008e00c802700461b2c36686af041e1b5a011c019053209bc011819b0466081409a4023803208c413782990026096c130805700760adc01982ef046e008c098401d80b600660098019016e1c6400e8019002604ac39680190026098c0e980c3017a0004140823b0e52035c392401d8032004c00e81010e4500760098019005e1be435c872b003a04f4393401d80260064017872b0df2110439480730ce5006638480190e5a04fc38486b906a21be200cc01901821caa00cc6b90e12044c08887090226004c00e830908820a3c39482f70e460d4c12b8018803b1c9c09e86f880330a6c368401380d6004c00e8027005602c402481ef0142080c04586c9010611fc00c4083854e020a045c70301361b7a009c06b08fa017c03580130e561b9439186f9011612a435c404982b2012407980fa8163012401580e903da0564093832b034a04ca050c20301d5026e356874d08ce1d62035c09b019e01ac050829904de03ec0e9825b04c2015c35140a180d6009c06780a10136008436d409b81361b24035809b0dc60664067409b80d6026c05f806b004e026c067829904de02c416981e50476068c08a86b6817f009c0a686d68137033c03580a107521b2c14c826f02e6026a010c30b04c6074c010812881630084182802707120a64137823105a603ec12d82610076063c136802301ce048c1ec80ef0282048204dc0cf00d6009c0cf829904de03ec05f833d0ebe1d8c3b0825b04c2104402b875d016202a4253402180420c1413181d3017a0a0c093832b09ce026a0cfc22105ae10620ccc29904de05ce16981e5033104a61468128814301ac05080ce80d71b9406783890df201ac33940cf819e009c38480cf004e017c39680270df2009c35c810f0a35044628d872c819f033c0b986e10dea1ad4088871503a60a64366409b8392026a067c173019e061c36f80d3841e1ac2067c17301a6067c0d581a9019e0a6413781e5034608ec11b823305de06e420340cf8d5e033c33441a98d6606a40e982990d9506ae37b86b7019e19c20d4c17d0e05))) (q (ReplayFast.packedGroup 5 0x24015801f0d96005411e800c80171c0c00986fb0dea19b435986cb04b2142400a800b0dfa046c0be81e501ca1c12005c00b02fa1c1200bc30305e606dc081816d01c1005600a80270e51005638080010e8e00ac07c867c801f000402040098dfe0024365801d0df1002633686cb0dee004437c806500121c04007832702de1c12008c01b0df90026025837705e6002c1e98705008603d42f081710031001e00786f6800b00140038009004e004407c87108023001c33740098e12001e002806100a2009c33d80b9010a0434003867f027a199a003c2ed009219e2002c0010055000e200839c8003004c00280150002000c013800700221adc38f813d0e39001e07f82e90041000600a8005004e000407f80070006005c004808704ba01e403a82e901e205540b381c5005e0522004c0090101005e07f81b30f0e045c01482e70bc200dc0f181b9002d00a607f87870052045c08c8032800300540028001047a009c003800300620ab4267878f0a120a0412b80170cfe052c39e401781fe005a018c0b504ee021c26a850901b61b0200bc1b3022e0e0c17385e10616009c0f1819d03c2081406a82b703f609fc02b4001804e000407f86c30e8e04f43a581b30db200bc3504005800a1c2c00a8005004e00240bc86ba800b005c002809d010e001c00f86b509521c52002c0a3002e0bec0038005003f042404e801f05f60ddc0c98044802f00c400b8031000e000c01c803f0ea61a1c087815d09020bdc3b5403f800e000c09f851b01c6043c07a80470e9d00e605186a6806300c401f80390e2500fe34a8713047a0c1400686cc807308f4386814b0cdd00c600a814300620b9c11480a30286001c001803e806300c40518007000600fc3c7828100721aba01fc7570ea204fc2248046802b0054000803f0e4101160b081ad0276058a01fc0150d32042417d800700621b441da806d007100560038699007e0ba417b801501fe03bc0788167005e05240c28183015a029a017c0ff0096009412685e0802b1c843948007007e1a6401782f7000608f402286d1008e03d4083839d0072057c1408014808f0ed4012827b04aa0aa41578039015a10f2022c23d0eda052c344403f8d3200bc01f87210e5203fc03d807901fe1e3c3688281004a0a9409c8141015500fe3908729005e1a6411e8031000e08b436882810073012c06e82a48063041c056807a805f000c38c4015827e0b42003c007070e03fc21c80ef021a13c40c686d0800f001c01782f7002a1c22017c709004e05bc3888715027a1ad2010c0ef021a000c38c8027067a021200bc0030e0d004607f81b280170cdc0294007813e) (q (ReplayFast.packedGroup 3 0x1f40524007801e000a000c0010005001600280038df2004c37d800b0dee001c38286ff0d961a4c0048015047a000c07a804b076a009413d825505920a2c01d400780160f7c37b8009000d002e37c80130df6008c34940098012005c38140098dfe0034015866d0012002c008400d842e0cdc00f40078e0a0cdc00986fb002a08f4006870306fe001c01581530189001e3828015001a1c0c18581e7032e01940038692802f0024365800d002a040c0a780350d25003600986fb047a133c359400b802e1be2004c00b0616002400986fb0cda08a400a8165024a1bf4015802d0dfd0026005869300261bec19b82eb0dea) (ReplayFast.packedGroup 1 0x600040038005007a02243404005800a0004001813f007a010c28d806700110006000802a8013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14890 : (runProg 5 (evenMask 217) (s14890,get4 s14890 0) p14890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h51 h53 h57 h67 h74 h85 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s14890 := ⟨⟨⟨⟨⟨Z158,Z2006,Z3163,(R Z6408 u83 83)⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z2295,Z5309,(R (R (R Z6747 u7 7) u68 68) u71 71)⟩,⟨Z1342,(R u113 Z2602 113),Z5582,(R (R (R Z7104 u7 7) u71 71) u83 83)⟩,⟨(R u96 Z1647 96),(R u113 Z2933 113),(R (R (R Z6030 u6 6) u7 7) u71 71),(R u96 Z1647 96)⟩⟩,⟨⟨(R u74 Z501 74),(R u112 Z2071 112),Z3264,Z6548⟩,⟨(R u21 (R u5 Z1045 5) 21),Z2344,Z5423,(R (R (R Z6898 u6 6) u7 7) u71 71)⟩,⟨(R (R Z1411 u75 75) u83 83),Z2671,Z5704,(R (R (R Z7145 u7 7) u37 37) u71 71)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z2994,(R (R Z6126 u7 7) u71 71),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2164,Z3452,Z6644⟩,⟨(R (R Z1198 u71 71) u85 85),(R u112 Z2433 112),Z5499,(R (R (R Z7064 u7 7) u71 71) u75 75)⟩,⟨Z1504,Z2754,Z5801,(R (R (R Z7164 u7 7) u71 71) u118 118)⟩,⟨Z1844,Z3047,(R (R Z6158 u7 7) u71 71),Z1844⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R u99 Z2226 99),Z3862,Z6708⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R u112 Z2485 112),Z5547,(R (R Z7084 u7 7) u71 71)⟩,⟨(R u96 Z1559 96),Z2836,Z5848,(R Z7595 u83 83)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3108,(R Z6328 u13 13),(R (R Z1922 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨Z293,Z2017,Z3184,(R (R Z6432 u83 83) u118 118)⟩,⟨Z992,Z2329,Z5336,(R (R Z6862 u37 37) u68 68)⟩,⟨(R u74 Z1353 74),(R u113 (R u99 Z2613 99) 113),Z5597,(R (R (R Z7120 u7 7) u37 37) u71 71)⟩,⟨(R u96 Z1651 96),(R u113 Z2939 113),(R Z6074 u6 6),(R u96 Z1651 96)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R (R Z2105 u9 9) u33 33) u169 169),(R u112 (R u96 Z3300 96) 112),Z6564⟩,⟨(R u21 Z1102 21),(R u112 Z2375 112),Z5453,(R (R Z6932 u6 6) u13 13)⟩,⟨(R u32 Z1432 32),Z2676,Z5728,(R (R (R Z7149 u7 7) u37 37) u71 71)⟩,⟨Z1752,Z2999,(R (R (R Z6137 u7 7) u37 37) u71 71),Z1752⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z2170,Z3564,Z6660⟩,⟨(R u32 Z1219 32),(R u112 Z2472 112),Z5506,(R (R (R Z7068 u7 7) u13 13) u71 71)⟩,⟨(R Z1516 u85 85),(R (R (R Z2759 u50 50) u53 53) u182 182),Z5812,(R (R Z7168 u7 7) u71 71)⟩,⟨(R u99 Z1850 99),Z3051,(R (R Z6166 u7 7) u71 71),(R u99 Z1850 99)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R u48 Z2248 48),Z4848,(R (R (R (R Z6733 u7 7) u13 13) u68 68) u71 71)⟩,⟨Z1287,(R u113 Z2508 113),Z5558,(R (R Z7089 u7 7) u71 71)⟩,⟨(R u96 Z1601 96),Z2841,Z5861,(R Z7726 u118 118)⟩,⟨Z1951,(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z6344 u13 13),Z1951⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u48 Z2047 48),Z3222,Z6496⟩,⟨Z1015,Z2334,Z5386,(R (R (R Z6887 u6 6) u7 7) u71 71)⟩,⟨Z1375,Z2646,Z5648,(R (R Z7124 u7 7) u71 71)⟩,⟨(R u96 Z1656 96),Z2959,(R Z6090 u6 6),(R u96 Z1656 96)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z2110,Z3331,(R (R Z6612 u37 37) u118 118)⟩,⟨(R (R Z1144 u85 85) u118 118),(R u112 Z2386 112),Z5480,(R (R (R Z7054 u7 7) u71 71) u75 75)⟩,⟨(R u96 Z1446 96),Z2680,Z5747,(R (R (R Z7153 u7 7) u71 71) u118 118)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3018,(R (R Z6142 u7 7) u71 71),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨(R u74 Z715 74),(R u74 Z2180 74),Z3660,(R Z6676 u118 118)⟩,⟨(R u96 Z1238 96),(R u112 Z2476 112),Z5529,(R (R (R (R Z7074 u7 7) u13 13) u37 37) u71 71)⟩,⟨(R u32 Z1534 32),Z2797,Z5816,(R (R Z7304 u13 13) u75 75)⟩,⟨(R Z1870 u68 68),Z3078,(R Z6288 u75 75),(R Z1870 u68 68)⟩⟩,⟨⟨Z922,(R u112 Z2273 112),Z4903,(R (R (R Z6738 u7 7) u68 68) u71 71)⟩,⟨(R (R Z1305 u73 73) u81 81),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5569,(R (R Z7093 u7 7) u71 71)⟩,⟨(R u96 Z1605 96),Z2876,(R (R (R Z5958 u7 7) u68 68) u71 71),(R u96 Z1605 96)⟩,⟨Z1959,Z3145,Z6376,Z1959⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),(R u112 Z2064 112),Z3258,Z6520⟩,⟨(R Z1037 u83 83),Z2339,Z5394,(R (R (R (R Z6893 u6 6) u7 7) u37 37) u71 71)⟩,⟨Z1399,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5684,(R (R (R Z7129 u7 7) u37 37) u71 71)⟩,⟨Z1723,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z6114 u7 7) u71 71),Z1723⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z2135 u73 73) u97 97),Z3339,(R Z6628 u37 37)⟩,⟨(R u21 Z1161 21),(R u112 Z2428 112),Z5490,(R (R (R (R Z7060 u7 7) u37 37) u71 71) u75 75)⟩,⟨(R u96 Z1456 96),(R (R Z2731 u85 85) u118 118),Z5764,(R (R Z7157 u7 7) u71 71)⟩,⟨(R u99 (R u67 Z1809 67) 99),Z3028,(R (R (R Z6150 u7 7) u71 71) u118 118),(R u99 (R u67 Z1809 67) 99)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z2205,Z3827,Z6692⟩,⟨(R u96 Z1245 96),(R u112 Z2481 112),Z5538,(R (R (R Z7079 u7 7) u13 13) u71 71)⟩,⟨(R u96 Z1549 96),Z2815,Z5835,(R (R Z7420 u13 13) u83 83)⟩,⟨Z1911,Z3093,(R Z6308 u13 13),Z1911⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R u112 Z2280 112),Z5137,(R (R (R (R Z6743 u7 7) u68 68) u71 71) u118 118)⟩,⟨Z1322,(R u113 Z2556 113),Z5576,(R (R (R (R Z7099 u7 7) u37 37) u71 71) u83 83)⟩,⟨(R u96 Z1643 96),(R u113 Z2924 113),(R Z6008 u68 68),(R u96 Z1643 96)⟩,⟨(R Z1974 u118 118),Z3154,Z6392,(R Z1974 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R u99 Z2009 99),Z3166,(R Z6412 u83 83)⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z2326,Z5323,(R Z6799 u68 68)⟩,⟨(R u74 Z1343 74),(R u113 Z2603 113),Z5584,(R (R (R Z7105 u7 7) u71 71) u83 83)⟩,⟨(R u96 Z1648 96),(R u113 Z2934 113),(R (R Z6044 u6 6) u13 13),(R u96 Z1648 96)⟩⟩,⟨⟨(R u74 Z504 74),(R u112 Z2074 112),(R u48 (R u32 Z3274 32) 48),(R Z6552 u118 118)⟩,⟨(R u21 (R u5 Z1056 5) 21),Z2345,Z5427,(R (R (R Z6899 u6 6) u7 7) u71 71)⟩,⟨(R (R Z1412 u75 75) u83 83),Z2673,Z5705,(R (R (R Z7146 u7 7) u37 37) u71 71)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z2995,(R (R Z6128 u7 7) u71 71),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩⟩,⟨⟨Z671,(R u74 Z2166 74),Z3454,Z6648⟩,⟨(R (R Z1199 u71 71) u83 83),(R u112 Z2434 112),Z5501,(R (R (R Z7065 u7 7) u71 71) u75 75)⟩,⟨Z1511,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5807,(R (R (R Z7165 u7 7) u71 71) u118 118)⟩,⟨(R u99 Z1845 99),Z3048,(R (R Z6160 u7 7) u71 71),(R u99 Z1845 99)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R u99 Z2229 99),Z3863,Z6712⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R u112 Z2487 112),Z5548,(R (R Z7085 u7 7) u71 71)⟩,⟨(R u96 Z1560 96),Z2837,Z5850,(R Z7596 u83 83)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3109,(R (R Z6332 u13 13) u118 118),(R (R Z1923 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u99 Z2020 99),(R Z3208 u118 118),(R Z6436 u83 83)⟩,⟨Z993,Z2330,Z5337,(R Z6863 u68 68)⟩,⟨Z1355,(R u113 (R u99 Z2615 99) 113),Z5607,(R (R Z7121 u7 7) u71 71)⟩,⟨(R u96 Z1652 96),Z2942,(R Z6076 u6 6),(R u96 Z1652 96)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R u112 (R u96 Z3306 96) 112),Z6568⟩,⟨Z1133,(R u112 Z2376 112),Z5463,(R Z6948 u6 6)⟩,⟨(R u96 Z1440 96),Z2677,Z5731,(R (R (R Z7150 u7 7) u37 37) u71 71)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3005,(R (R (R Z6138 u7 7) u37 37) u71 71),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨(R u74 Z702 74),(R u74 Z2171 74),Z3566,Z6664⟩,⟨(R u32 Z1221 32),(R u112 Z2473 112),Z5514,(R (R (R (R Z7069 u7 7) u13 13) u71 71) u83 83)⟩,⟨(R Z1517 u85 85),Z2787,Z5813,(R (R Z7170 u7 7) u71 71)⟩,⟨(R u99 Z1852 99),Z3052,(R (R Z6168 u7 7) u71 71),(R u99 Z1852 99)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R u48 Z2254 48),Z4858,(R (R (R Z6734 u7 7) u68 68) u71 71)⟩,⟨Z1293,(R u113 Z2511 113),Z5563,(R (R (R Z7090 u7 7) u71 71) u118 118)⟩,⟨(R u96 Z1602 96),Z2866,Z5864,Z7758⟩,⟨Z1954,(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6348 u13 13),Z1954⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),(R u48 Z2050 48),Z3225,Z6508⟩,⟨Z1028,Z2335,Z5388,(R (R (R (R Z6888 u6 6) u7 7) u71 71) u83 83)⟩,⟨Z1376,Z2647,Z5661,(R (R Z7125 u7 7) u71 71)⟩,⟨(R u96 Z1657 96),Z2962,(R Z6096 u6 6),(R u96 Z1657 96)⟩⟩,⟨⟨Z565,(R (R Z2131 u73 73) u97 97),Z3333,(R Z6616 u37 37)⟩,⟨(R (R Z1145 u85 85) u118 118),(R u112 Z2387 112),Z5484,(R (R (R (R Z7055 u7 7) u71 71) u75 75) u83 83)⟩,⟨(R u96 Z1450 96),(R u113 Z2718 113),Z5748,(R (R Z7154 u7 7) u71 71)⟩,⟨(R u99 Z1796 99),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z6144 u7 7) u71 71),(R u99 Z1796 99)⟩⟩,⟨⟨Z721,(R u74 Z2182 74),Z3708,(R Z6680 u118 118)⟩,⟨(R u96 Z1241 96),(R u112 Z2478 112),Z5530,(R (R (R Z7075 u7 7) u13 13) u71 71)⟩,⟨(R u32 Z1535 32),Z2807,Z5831,(R Z7361 u75 75)⟩,⟨Z1899,Z3080,(R Z6292 u75 75),Z1899⟩⟩,⟨⟨Z927,(R u112 Z2274 112),Z5001,(R (R (R (R Z6740 u7 7) u37 37) u68 68) u71 71)⟩,⟨(R (R Z1306 u73 73) u81 81),(R u113 Z2550 113),Z5570,(R (R Z7094 u7 7) u71 71)⟩,⟨(R u96 Z1607 96),(R Z2890 u118 118),(R (R (R Z5960 u7 7) u68 68) u71 71),(R u96 Z1607 96)⟩,⟨Z1963,Z3147,Z6380,Z1963⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R u112 Z2065 112),Z3260,Z6524⟩,⟨(R (R Z1040 u68 68) u83 83),Z2340,Z5399,(R (R (R Z6894 u6 6) u7 7) u71 71)⟩,⟨(R (R Z1407 u75 75) u83 83),(R (R (R Z2652 u50 50) u51 51) u180 180),Z5692,(R (R Z7130 u7 7) u71 71)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z6118 u7 7) u71 71) u83 83),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2136,Z3393,Z6632⟩,⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R u112 Z2429 112),Z5492,(R (R (R Z7061 u7 7) u71 71) u75 75)⟩,⟨(R u96 Z1457 96),Z2748,Z5765,(R (R Z7159 u7 7) u71 71)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z3031,(R (R (R Z6152 u7 7) u71 71) u118 118),(R u99 (R Z1812 u97 97) 99)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R u99 Z2217 99),Z3859,Z6696⟩,⟨(R u96 Z1247 96),(R u112 Z2482 112),Z5539,(R (R (R Z7080 u7 7) u13 13) u71 71)⟩,⟨(R u96 Z1556 96),Z2817,Z5836,(R Z7446 u13 13)⟩,⟨(R Z1918 u97 97),Z3101,(R Z6312 u13 13),(R Z1918 u97 97)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R u112 Z2281 112),Z5147,(R (R (R Z6744 u7 7) u68 68) u71 71)⟩,⟨(R Z1333 u10 10),(R u113 Z2557 113),Z5579,(R (R (R Z7100 u7 7) u71 71) u83 83)⟩,⟨(R u96 Z1644 96),(R u113 Z2927 113),(R (R Z6012 u68 68) u118 118),(R u96 Z1644 96)⟩,⟨(R Z1976 u118 118),Z3155,Z6396,(R Z1976 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨Z287,(R u99 Z2014 99),Z3167,(R Z6424 u83 83)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z2327,Z5325,(R (R Z6811 u68 68) u83 83)⟩,⟨(R u74 Z1347 74),(R u113 (R u99 Z2604 99) 113),Z5585,(R (R (R Z7106 u7 7) u71 71) u83 83)⟩,⟨(R u96 Z1649 96),(R u113 Z2936 113),(R Z6060 u6 6),(R u96 Z1649 96)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u112 Z2076 112),(R u48 (R u32 Z3280 32) 48),Z6556⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R u48 Z2360 48),Z5429,(R (R Z6918 u6 6) u75 75)⟩,⟨(R u32 Z1426 32),Z2674,Z5706,(R (R (R (R Z7147 u7 7) u37 37) u71 71) u118 118)⟩,⟨Z1749,Z2996,(R (R Z6130 u7 7) u71 71),Z1749⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z2167,Z3455,Z6652⟩,⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R u112 Z2435 112),Z5503,(R (R (R Z7066 u7 7) u71 71) u75 75)⟩,⟨(R Z1513 u85 85),(R (R (R Z2756 u50 50) u53 53) u182 182),Z5809,(R (R (R Z7166 u7 7) u71 71) u118 118)⟩,⟨(R u99 Z1846 99),Z3049,(R (R Z6162 u7 7) u71 71),(R u99 Z1846 99)⟩⟩,⟨⟨Z883,(R u99 Z2232 99),Z3874,(R (R (R (R Z6713 u6 6) u7 7) u68 68) u71 71)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R u113 Z2506 113),Z5555,(R (R (R Z7087 u7 7) u37 37) u71 71)⟩,⟨(R u32 Z1577 32),Z2838,Z5859,(R (R Z7707 u37 37) u118 118)⟩,⟨Z1924,Z3115,(R Z6336 u13 13),Z1924⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z2027 u71 71),(R Z3210 u118 118),(R Z6440 u83 83)⟩,⟨Z999,Z2332,Z5362,(R (R (R (R Z6885 u6 6) u7 7) u71 71) u75 75)⟩,⟨Z1360,Z2628,Z5624,(R (R Z7122 u7 7) u71 71)⟩,⟨(R u96 Z1654 96),Z2946,(R (R Z6084 u6 6) u118 118),(R u96 Z1654 96)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R u112 (R u96 Z3309 96) 112),(R Z6604 u37 37)⟩,⟨Z1138,(R u112 Z2378 112),Z5476,(R (R Z6960 u6 6) u83 83)⟩,⟨(R u96 Z1444 96),Z2678,Z5737,(R (R (R Z7151 u7 7) u37 37) u71 71)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3006,(R (R (R Z6139 u7 7) u37 37) u71 71),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨Z706,(R u74 Z2172 74),Z3615,Z6668⟩,⟨(R u96 Z1232 96),(R u112 Z2474 112),Z5519,(R (R (R Z7071 u7 7) u13 13) u71 71)⟩,⟨(R Z1518 u85 85),Z2795,Z5814,(R (R (R Z7294 u13 13) u75 75) u83 83)⟩,⟨Z1856,Z3054,(R (R Z6276 u75 75) u118 118),Z1856⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R u48 Z2259 48),Z4875,(R (R (R (R Z6735 u7 7) u68 68) u71 71) u83 83)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u113 Z2512 113),Z5564,(R (R Z7091 u7 7) u71 71)⟩,⟨(R u96 Z1603 96),Z2872,Z5869,(R Z7807 u37 37)⟩,⟨Z1955,(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6352 u83 83),Z1955⟩⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),(R u112 Z2058 112),Z3248,Z6512⟩,⟨Z1030,Z2336,Z5389,(R (R (R Z6890 u6 6) u7 7) u71 71)⟩,⟨Z1380,Z2648,Z5671,(R (R Z7126 u7 7) u71 71)⟩,⟨(R u96 Z1658 96),Z2965,(R (R (R Z6108 u7 7) u71 71) u75 75),(R u96 Z1658 96)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),(R (R Z2133 u73 73) u97 97),Z3335,(R Z6620 u37 37)⟩,⟨(R (R Z1146 u85 85) u118 118),(R u112 Z2388 112),Z5486,(R (R (R Z7057 u7 7) u71 71) u75 75)⟩,⟨(R u96 Z1451 96),(R u113 Z2719 113),Z5750,(R (R Z7155 u7 7) u71 71)⟩,⟨(R u99 (R u67 Z1798 67) 99),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z6146 u7 7) u71 71),(R u99 (R u67 Z1798 67) 99)⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z2183,Z3760,(R Z6684 u118 118)⟩,⟨(R u96 Z1242 96),(R u112 Z2479 112),Z5531,(R (R (R (R Z7077 u7 7) u13 13) u71 71) u118 118)⟩,⟨(R u96 Z1547 96),(R (R (R Z2810 u51 51) u53 53) u183 183),Z5832,(R (R Z7391 u75 75) u118 118)⟩,⟨Z1900,Z3086,(R Z6296 u13 13),Z1900⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R u112 Z2275 112),Z5053,(R (R (R Z6741 u7 7) u68 68) u71 71)⟩,⟨Z1307,(R u113 Z2551 113),Z5571,(R (R (R Z7096 u7 7) u71 71) u83 83)⟩,⟨Z1624,(R Z2892 u118 118),(R (R Z6000 u37 37) u68 68),Z1624⟩,⟨Z1968,Z3152,(R Z6384 u118 118),Z1968⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),(R u112 Z2067 112),Z3261,Z6528⟩,⟨(R Z1041 u68 68),Z2341,Z5401,(R (R (R (R Z6896 u6 6) u7 7) u71 71) u118 118)⟩,⟨(R Z1408 u83 83),Z2666,Z5697,(R (R Z7133 u7 7) u71 71)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z6120 u7 7) u71 71) u83 83),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩⟩,⟨⟨(R Z668 u69 69),Z2144,Z3394,(R Z6636 u118 118)⟩,⟨(R (R Z1196 u83 83) u85 85),(R u112 Z2430 112),Z5496,(R (R (R Z7062 u7 7) u71 71) u75 75)⟩,⟨Z1466,Z2749,Z5785,(R (R Z7161 u7 7) u71 71)⟩,⟨Z1818,Z3037,(R (R Z6154 u7 7) u71 71),Z1818⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z2218,Z3860,Z6700⟩,⟨Z1254,(R u112 Z2483 112),Z5540,(R (R (R Z7081 u7 7) u13 13) u71 71)⟩,⟨(R u96 Z1557 96),Z2834,Z5837,(R (R Z7592 u83 83) u118 118)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3104,(R (R Z6320 u13 13) u37 37),(R (R Z1919 u69 69) u97 97)⟩⟩,⟨⟨Z941,(R u112 Z2286 112),Z5164,(R (R (R Z6745 u7 7) u68 68) u71 71)⟩,⟨(R u74 Z1336 74),(R u113 Z2558 113),Z5580,(R (R (R Z7101 u7 7) u71 71) u83 83)⟩,⟨(R u96 Z1645 96),(R u113 Z2928 113),(R Z6020 u68 68),(R u96 Z1645 96)⟩,⟨Z1977,Z3156,Z6398,Z1977⟩⟩⟩⟩,⟨⟨⟨⟨Z289,(R u99 Z2015 99),Z3176,(R Z6428 u83 83)⟩,⟨Z989,Z2328,Z5330,(R Z6847 u68 68)⟩,⟨(R u74 Z1350 74),(R u113 Z2612 113),Z5586,(R (R Z7118 u7 7) u71 71)⟩,⟨(R u96 Z1650 96),(R u113 Z2937 113),(R Z6062 u6 6),(R u96 Z1650 96)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z2083,(R u48 (R u32 Z3283 32) 48),Z6560⟩,⟨Z1095,(R u48 Z2364 48),Z5430,(R (R Z6922 u6 6) u75 75)⟩,⟨(R u32 Z1431 32),Z2675,Z5707,(R (R (R Z7148 u7 7) u37 37) u71 71)⟩,⟨Z1750,Z2998,(R (R Z6132 u7 7) u71 71),Z1750⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),(R u74 Z2169 74),Z3515,(R Z6656 u118 118)⟩,⟨(R u32 Z1216 32),(R u48 Z2471 48),Z5504,(R (R (R Z7067 u7 7) u71 71) u75 75)⟩,⟨(R Z1514 u85 85),(R (R (R Z2757 u50 50) u53 53) u182 182),Z5811,(R (R Z7167 u7 7) u71 71)⟩,⟨(R u99 Z1847 99),Z3050,(R (R Z6164 u7 7) u71 71),(R u99 Z1847 99)⟩⟩,⟨⟨Z894,(R Z2238 u75 75),Z3875,(R (R (R (R Z6732 u7 7) u68 68) u71 71) u75 75)⟩,⟨Z1281,(R u113 Z2507 113),Z5557,(R (R Z7088 u7 7) u71 71)⟩,⟨(R u96 Z1599 96),Z2839,Z5860,(R Z7711 u37 37)⟩,⟨Z1941,Z3121,(R Z6340 u13 13),Z1941⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u48 Z2041 48),Z3211,(R Z6444 u83 83)⟩,⟨Z1005,Z2333,Z5374,(R (R (R (R Z6886 u6 6) u7 7) u13 13) u71 71)⟩,⟨Z1374,Z2645,Z5634,(R (R (R Z7123 u7 7) u71 71) u118 118)⟩,⟨(R u96 Z1655 96),Z2958,(R Z6088 u6 6),(R u96 Z1655 96)⟩⟩,⟨⟨Z519,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R u112 (R u96 Z3310 96) 112),(R Z6608 u37 37)⟩,⟨(R (R Z1143 u85 85) u118 118),(R u112 Z2385 112),Z5478,(R (R (R (R Z7053 u7 7) u13 13) u71 71) u75 75)⟩,⟨(R u96 Z1445 96),Z2679,Z5743,(R (R Z7152 u7 7) u71 71)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3009,(R (R (R Z6140 u7 7) u37 37) u71 71),(R (R Z1762 u66 66) u97 97)⟩⟩,⟨⟨(R u74 Z714 74),(R u74 Z2177 74),Z3656,Z6672⟩,⟨(R u96 Z1236 96),(R u112 Z2475 112),Z5526,(R (R (R Z7072 u7 7) u13 13) u71 71)⟩,⟨(R u32 Z1532 32),Z2796,Z5815,(R (R Z7297 u13 13) u75 75)⟩,⟨Z1858,Z3077,(R Z6280 u75 75),Z1858⟩⟩,⟨⟨Z920,(R u112 Z2269 112),Z4900,(R (R (R Z6737 u7 7) u68 68) u71 71)⟩,⟨(R (R Z1304 u73 73) u81 81),(R u113 Z2515 113),Z5568,(R (R Z7092 u7 7) u71 71)⟩,⟨(R u96 Z1604 96),Z2873,Z5872,(R Z7823 u118 118)⟩,⟨Z1957,(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6372 u37 37),Z1957⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),(R u112 Z2061 112),Z3249,(R Z6516 u118 118)⟩,⟨(R (R Z1036 u68 68) u83 83),Z2338,Z5393,(R (R (R Z6891 u6 6) u7 7) u71 71)⟩,⟨Z1390,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5679,(R (R Z7127 u7 7) u71 71)⟩,⟨Z1712,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z6110 u7 7) u13 13) u71 71),Z1712⟩⟩,⟨⟨Z654,(R (R Z2134 u73 73) u97 97),Z3337,(R Z6624 u37 37)⟩,⟨(R Z1147 u118 118),(R u112 Z2389 112),Z5487,(R (R (R Z7058 u7 7) u71 71) u75 75)⟩,⟨(R u96 Z1452 96),(R u113 Z2724 113),Z5751,(R (R Z7156 u7 7) u71 71)⟩,⟨(R u99 (R u67 Z1800 67) 99),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z6148 u7 7) u71 71),(R u99 (R u67 Z1800 67) 99)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z2189,Z3762,(R Z6688 u118 118)⟩,⟨(R u96 Z1244 96),(R u112 Z2480 112),Z5534,(R (R (R Z7078 u7 7) u13 13) u71 71)⟩,⟨(R u96 Z1548 96),(R (R (R Z2813 u51 51) u53 53) u183 183),Z5833,(R Z7396 u75 75)⟩,⟨Z1905,Z3087,(R (R Z6300 u13 13) u83 83),Z1905⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R u112 Z2279 112),Z5056,(R (R (R Z6742 u7 7) u68 68) u71 71)⟩,⟨Z1316,(R u113 Z2552 113),Z5574,(R (R (R Z7097 u7 7) u71 71) u83 83)⟩,⟨(R u32 Z1642 32),(R u113 Z2921 113),(R Z6004 u68 68),(R u32 Z1642 32)⟩,⟨(R Z1971 u118 118),Z3153,Z6388,(R Z1971 u118 118)⟩⟩⟩,⟨⟨⟨(R u74 Z498 74),(R u112 Z2070 112),Z3262,(R Z6540 u37 37)⟩,⟨(R u21 Z1044 21),Z2343,Z5412,(R (R (R Z6897 u6 6) u7 7) u71 71)⟩,⟨(R (R Z1410 u75 75) u83 83),Z2670,Z5702,(R (R Z7135 u7 7) u71 71)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z2993,(R (R Z6125 u7 7) u71 71),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z2162 u10 10),Z3395,Z6640⟩,⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R u112 Z2432 112),Z5498,(R (R (R (R Z7063 u7 7) u71 71) u75 75) u118 118)⟩,⟨(R u21 Z1484 21),Z2750,Z5788,(R (R (R Z7163 u7 7) u71 71) u118 118)⟩,⟨Z1834,Z3046,(R (R Z6156 u7 7) u71 71),Z1834⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R u99 Z2223 99),Z3861,Z6704⟩,⟨Z1255,(R u112 Z2484 112),Z5541,(R (R (R Z7082 u7 7) u71 71) u83 83)⟩,⟨(R u96 Z1558 96),Z2835,Z5847,(R Z7593 u83 83)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3105,(R Z6324 u13 13),(R (R Z1920 u69 69) u97 97)⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R u112 Z2287 112),Z5257,(R (R (R Z6746 u7 7) u68 68) u71 71)⟩,⟨(R u74 Z1341 74),(R Z2574 u118 118),Z5581,(R (R (R (R Z7102 u7 7) u71 71) u83 83) u118 118)⟩,⟨(R u96 Z1646 96),(R u113 Z2930 113),(R Z6024 u68 68),(R u96 Z1646 96)⟩,⟨(R u99 Z2004 99),Z3157,Z6400,(R u99 Z2004 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p14890 ok14890)
