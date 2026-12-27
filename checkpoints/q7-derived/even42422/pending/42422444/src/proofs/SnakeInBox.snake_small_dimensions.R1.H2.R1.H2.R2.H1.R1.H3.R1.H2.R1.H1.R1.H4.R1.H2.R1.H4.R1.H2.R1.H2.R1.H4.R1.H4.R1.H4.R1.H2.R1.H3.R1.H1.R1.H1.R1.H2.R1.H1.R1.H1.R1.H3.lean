import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s24089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1098993765584617505) (lf 57349) (lf 57349)) (node (lf 3288703017) (lf 945838390623371286) (lf 3288703017) (lf 3288703017)) (node (lf 67626072629275) (lf 1107996566927245386) (lf 67626072629275) (lf 67626072629275)) (lf 3227975)) (node (node (lf 42333143965709) (lf 945832893064888332) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622837) (lf 1126015363751493658) (lf 16711622837) (lf 16711622837)) (lf 138554573168844) (lf 734172510832263184)) (node (node (lf 954848893111279762) (lf 1125977980355772430) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 46734412161093) (lf 1071986461069115428) (lf 46734412161093) (lf 46734412161093)) (lf 113643749955258445145505848) (lf 954857689941966892)) (node (node (lf 24741763391493) (lf 945837291111596052) (lf 24741763391493) (lf 24741763391493)) (node (lf 130855776862350) (lf 1126015363751493682) (lf 130855776862350) (lf 130855776862350)) (lf 3178765) (lf 1135024766928781398))) (node (node (node (lf 4630585349) (lf 74769206820872) (lf 4630585349) (lf 4630585349)) (node (lf 1378131176279400466) (lf 1098960780235964438) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 1679517) (lf 9224471044914414518380) (lf 1679517) (lf 1679517)) (lf 3277139)) (node (node (lf 43433863667727) (lf 1062926485121449996) (lf 43433863667727) (lf 43433863667727)) (node (lf 16778756283) (lf 134148203528228) (lf 16778756283) (lf 16778756283)) (lf 1144046262788341934) (lf 954852741401444376)) (node (node (lf 1253401) (lf 1125977980356034574) (lf 1253401) (lf 1253401)) (node (lf 1035945575462789314) (lf 108856349327398) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1144052860663513306) (lf 918833290969448500)) (node (node (lf 1324087979945549830) (lf 7748524305053594992660) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 133605361377491) (lf 945866977925742660) (lf 133605361377491) (lf 133605361377491)) (lf 3490073) (lf 6862963500321660567580))) (node (node (node (lf 1122313) (lf 74773770420232) (lf 1122313) (lf 1122313)) (node (lf 134153036538004) (lf 4563714074) (lf 134153036538004) (lf 134153036538004)) (lf 1990819) (lf 3244399)) (node (node (lf 79724190736521) (lf 7748542315054057996300) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 6979878948) (lf 12685058205) (lf 12685058205)) (lf 16577880275) (lf 954870333855924252)) (node (node (lf 50029859659795) (lf 7748308132271480815636) (lf 50029859659795) (lf 50029859659795)) (node (lf 1486237360156401674) (lf 115455700910118) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 2089087) (lf 927843788759089210)) (node (node (lf 1342104577880981514) (lf 9224434967738883866644) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 16443416725) (lf 135247849914436) (lf 16443416725) (lf 16443416725)) (lf 3211559) (lf 9150395803058917769260))) (node (node (node (lf 1006739467) (lf 639588115316588556) (lf 1006739467) (lf 1006739467)) (node (lf 135252682399894) (lf 115454224400410) (lf 135252682399894) (lf 135252682399894)) (lf 7047028777) (lf 3219847)) (node (node (lf 14161207443) (lf 7305586271203111387150) (lf 14161207443) (lf 14161207443)) (node (lf 12819292319) (lf 1062960569982205988) (lf 12819292319) (lf 12819292319)) (lf 2023543) (lf 981874339568369694)) (node (node (lf 10478020867438799912972) (lf 81370840072212) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 130305886871693) (lf 137447141310514) (lf 130305886871693) (lf 130305886871693)) (lf 3162371) (lf 1080976071694614604)) (node (node (lf 129754184654988) (lf 1071939182068531222) (lf 129754184654988) (lf 129754184654988)) (node (lf 135254360342726) (lf 9002956972751445442630) (lf 135254360342726) (lf 135254360342726)) (lf 3309875) (lf 1098959680723755028)))) (node (node (node (node (lf 155655) (lf 7748263089678137262088) (lf 155655) (lf 155655)) (node (lf 7583703057) (lf 1098960780235669526) (lf 7583703057) (lf 7583703057)) (node (lf 16846119123) (lf 9224471026222716846154) (lf 16846119123) (lf 16846119123)) (lf 3195211)) (node (node (lf 42334217805837) (lf 76969169682444) (lf 42334217805837) (lf 42334217805837)) (node (lf 1531963) (lf 137447141605402) (lf 1531963) (lf 1531963)) (lf 69826572574767) (lf 837759150552727568)) (node (node (lf 47832447049751) (lf 1125977980355788814) (lf 47832447049751) (lf 47832447049751)) (node (lf 4899512325) (lf 1099009158747635748) (lf 4899512325) (lf 4899512325)) (lf 16712122552) (lf 1116987276527599660)) (node (node (lf 2751766533) (lf 1098959680723894292) (lf 2751766533) (lf 2751766533)) (node (lf 7583965261) (lf 135247849914418) (lf 7583965261) (lf 7583965261)) (lf 3326223) (lf 1135026963804553306))) (node (node (node (lf 2483200005) (lf 74771354386440) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579221) (lf 2550431770) (lf 31339638579221) (lf 31339638579221)) (lf 6376087631) (lf 3424597)) (node (node (lf 96217938927759) (lf 1062926485121548300) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124077) (lf 108856349179940) (lf 4094124077) (lf 4094124077)) (lf 111225898279995991999184944) (lf 756694358065217564)) (node (node (lf 84628054252200188107194376) (lf 945833994053369870) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57729259987013) (lf 129749620391974) (lf 57729259987013) (lf 57729259987013)) (lf 2072701) (lf 1080962877555081268)) (node (node (lf 31338833174565) (lf 909808495569223700) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 1098989367538040900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3326235) (lf 9297996768450533867548))) (node (node (node (lf 40134926016521) (lf 74773770567688) (lf 40134926016521) (lf 40134926016521)) (node (lf 34638307680295) (lf 134148203528218) (lf 34638307680295) (lf 34638307680295)) (lf 860229) (lf 3375473)) (node (node (lf 1543675923) (lf 1125976880844701708) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 135247849619492) (lf 1564735) (lf 1564735)) (lf 68727597867061) (lf 1116982328255512604)) (node (node (lf 50031738707987) (lf 81368424071188) (lf 50031738707987) (lf 50031738707987)) (node (lf 927853687049044106) (lf 134148204068902) (lf 927853687049044106) (lf 927853687049044106)) (lf 115457138711704186634616894) (lf 981891933633462330)) (node (node (lf 1417261) (lf 82467935698966) (lf 1417261) (lf 1417261)) (node (lf 52232641470535) (lf 1126029657402867780) (lf 52232641470535) (lf 52232641470535)) (lf 3326247) (lf 9150539918246993887276))) (node (node (node (lf 1812062219) (lf 666609712409772044) (lf 1812062219) (lf 1812062219)) (node (lf 3825639465) (lf 134148203773978) (lf 3825639465) (lf 3825639465)) (lf 1941613) (lf 3342715)) (node (node (lf 46731190509587) (lf 945833992576516110) (lf 46731190509587) (lf 46731190509587)) (node (lf 17114325151) (lf 1126010965704917028) (lf 17114325151) (lf 17114325151)) (lf 69826975031351) (lf 810740302842593320)) (node (node (lf 1302559) (lf 1107966880112738324) (lf 1302559) (lf 1302559)) (node (lf 61028197556295) (lf 1107994367903711282) (lf 61028197556295) (lf 61028197556295)) (lf 3252619) (lf 1144026466477916236)) (node (node (lf 4228243495) (lf 82467935797270) (lf 4228243495) (lf 4228243495)) (node (lf 5973401685) (lf 1098987168515031110) (lf 5973401685) (lf 5973401685)) (lf 3350935) (lf 137447611514906)))) (node (node (node (node (lf 1335435) (lf 639585920856735752) (lf 1335435) (lf 1335435)) (node (lf 16174686383) (lf 891795196571336726) (lf 16174686383) (lf 16174686383)) (node (lf 1794261) (lf 1108000964973756498) (lf 1794261) (lf 1794261)) (lf 3342667)) (node (node (lf 112711552868493) (lf 76972793561100) (lf 112711552868493) (lf 112711552868493)) (node (lf 8254906427) (lf 1126035154961088538) (lf 8254906427) (lf 8254906427)) (lf 1648379043718479918) (lf 1134996725959720976)) (node (node (lf 84023517546408279781031942) (lf 891790796243107854) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953868503918762827780) (lf 1126034055449444388) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 69827377979451) (lf 837765199141748782)) (node (node (lf 3557072901) (lf 909808493555908628) (lf 3557072901) (lf 3557072901)) (node (lf 7583965201) (lf 1126035154961088562) (lf 7583965201) (lf 7583965201)) (lf 3277077) (lf 1135043456478969976))) (node (node (node (lf 2617319431) (lf 1062924286098178056) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 111055640756250) (lf 64324987412501) (lf 64324987412501)) (lf 6376054815) (lf 3318163)) (node (node (lf 783713206245908618) (lf 909804095509397516) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107765) (lf 129749620244516) (lf 8389107765) (lf 8389107765)) (lf 132507192107185) (lf 819744752848519196)) (node (node (lf 101165338640520) (lf 1098956382189453326) (lf 101165338640520) (lf 101165338640520)) (node (lf 99135754527527676485861384) (lf 137447141310502) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 14020102025499227553852) (lf 918834390481076278)) (node (node (lf 57727112224777) (lf 9076707892761608142868) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158293) (lf 1062964968028782660) (lf 64327135158293) (lf 64327135158293)) (lf 3473693) (lf 8043591150937750011934))) (node (node (node (lf 110511187435657) (lf 1125974681821151240) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633258023) (lf 115454224252954) (lf 65424633258023) (lf 65424633258023)) (lf 892965) (lf 3211639)) (node (node (lf 1812127763) (lf 5534689832924518449166) (lf 1812127763) (lf 1812127763)) (node (lf 4228309023) (lf 108858631045156) (lf 4228309023) (lf 4228309023)) (lf 68727329169461) (lf 810737553727979550)) (node (node (lf 85232590957988797898440714) (lf 1098959680723697684) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 59928551710789) (lf 108856349327410) (lf 59928551710789) (lf 59928551710789)) (lf 140204578824383) (lf 1144016570873266234)) (node (node (lf 7315234853) (lf 1125982378402201622) (lf 7315234853) (lf 7315234853)) (node (lf 65426780905495) (lf 1126034055449444420) (lf 65426780905495) (lf 65426780905495)) (lf 3244331) (lf 8043618185729653817398))) (node (node (node (lf 5033385995) (lf 8707529812508821061644) (lf 5033385995) (lf 5033385995)) (node (lf 8120639529) (lf 945864778902454298) (lf 8120639529) (lf 8120639529)) (lf 68727060930605) (lf 3441021)) (node (node (lf 46731190509573) (lf 78069889269774) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564849) (lf 1098993765584617508) (lf 1564849) (lf 1564849)) (lf 140204444672183) (lf 981877088682983464)) (node (node (lf 10671538318) (lf 909808493555662868) (lf 10671538318) (lf 10671538318)) (node (lf 100949364644900102929465358) (lf 1071967769371164722) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3318163) (lf 981901277938794580)) (node (node (lf 61026049777679) (lf 82467935895574) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973385241) (lf 9224471024023693590598) (lf 5973385241) (lf 5973385241)) (lf 3473729) (lf 134149076582436)))) (node (node (node (node (lf 106663500726410) (lf 666607518621007880) (lf 106663500726410) (lf 106663500726410)) (node (lf 16174686377) (lf 9002920917566147346454) (lf 16174686377) (lf 16174686377)) (node (lf 1745101) (lf 1099008059235991656) (lf 1745101) (lf 1745101)) (lf 3359055)) (node (node (lf 918828892453707914) (lf 1107962482066227212) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8254873627) (lf 111055640772644) (lf 8254873627) (lf 8254873627)) (lf 140203907735727) (lf 810737553325326360)) (node (node (lf 819742003801809042) (lf 1062927584633323534) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1468220762757849094) (lf 115454224252966) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1702428837122097210) (lf 1135002774548742190)) (node (node (lf 30239321546759) (lf 1071938082557165588) (lf 30239321546759) (lf 30239321546759)) (node (lf 1522263958689046546) (lf 1062958370958917700) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 3293463) (lf 6641539521041959993372))) (node (node (node (lf 4764852231) (lf 74771354402824) (lf 4764852231) (lf 4764852231)) (node (lf 134702859460757) (lf 130849265975322) (lf 134702859460757) (lf 134702859460757)) (lf 1990887) (lf 3473761)) (node (node (lf 1187857) (lf 1098955282677530636) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 137447141163044) (lf 12685107381) (lf 12685107381)) (lf 16577896691) (lf 918823944650850332)) (node (node (lf 50029725442067) (lf 675621310382129172) (lf 50029725442067) (lf 50029725442067)) (node (lf 1663051) (lf 1071967769371164710) (lf 1663051) (lf 1663051)) (lf 16980599021) (lf 981891933365026870)) (node (node (lf 11812544648) (lf 1071938082557460500) (lf 11812544648) (lf 11812544648)) (node (lf 12544308436063486509076) (lf 1126015363751493700) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3408159) (lf 9150422816960100646942))) (node (node (node (lf 109961364504713) (lf 945830695518486536) (lf 109961364504713) (lf 109961364504713)) (node (lf 93694038668630720082395158) (lf 135247849472026) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16577847527) (lf 3424633)) (node (node (lf 5570256915) (lf 666610817155891214) (lf 5570256915) (lf 5570256915)) (node (lf 12819325103) (lf 1107994367903711268) (lf 12819325103) (lf 12819325103)) (lf 1135043461982863572) (lf 918823944785068062)) (node (node (lf 33537051025429) (lf 81368424153108) (lf 33537051025429) (lf 33537051025429)) (node (lf 12249124497688531386380) (lf 129749620391986) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1056895) (lf 1135017070347386952)) (node (node (lf 130304007577741) (lf 891795194289356822) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804116164807) (lf 8781560015069509140550) (lf 135804116164807) (lf 135804116164807)) (lf 3457325) (lf 74775448027144))) (node (node (node (lf 13624270987) (lf 8707538819708075819020) (lf 13624270987) (lf 13624270987)) (node (lf 12416639129) (lf 1062960569982205978) (lf 12416639129) (lf 12416639129)) (lf 7315497005) (lf 3359103)) (node (node (lf 83418980840616371454885892) (lf 78072305188878) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 104466222612656) (lf 130849266532388) (lf 104466222612656) (lf 104466222612656)) (lf 9372058511608756486326) (lf 837764099630121004)) (node (node (lf 270365) (lf 1098959680723795988) (lf 270365) (lf 270365)) (node (lf 131405532684431) (lf 115455700910130) (lf 131405532684431) (lf 131405532684431)) (lf 3482023) (lf 1135023667417153620)) (node (node (lf 1450033) (lf 1071939182068645910) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 9002956974950468698186) (lf 52232909905947) (lf 52232909905947)) (lf 3260741) (lf 137447141163041))))) (node (node (node (node (node (lf 90117) (lf 630578716367486984) (lf 90117) (lf 90117)) (node (lf 3288702993) (lf 82470351962134) (lf 3288702993) (lf 3288702993)) (node (lf 12765696389844703002698) (lf 9003074068540780544074) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293511)) (node (node (lf 42334217707533) (lf 1062926485121351692) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416524441) (lf 129749620686874) (lf 12416524441) (lf 12416524441)) (lf 138554573168812) (lf 756694357259911184)) (node (node (lf 954862087519248530) (lf 78069889286158) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 5167980613) (lf 1099008059235991588) (lf 5167980613) (lf 5167980613)) (lf 113643749955257345633878072) (lf 963864889196724268)) (node (node (lf 3020234789) (lf 81370840186900) (lf 3020234789) (lf 3020234789)) (node (lf 5436465229) (lf 129749620686898) (lf 5436465229) (lf 5436465229)) (lf 3211535) (lf 1144031966183538774))) (node (node (node (lf 1409392645) (lf 74771354304520) (lf 1409392645) (lf 1409392645)) (node (lf 1378133375302656018) (lf 1107967979624923158) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 2072733) (lf 3293523)) (node (node (lf 81605370723237347941498886) (lf 1098955282677284876) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16778772667) (lf 135247849373732) (lf 16778772667) (lf 16778772667)) (lf 1080995317645164718) (lf 981874339165716504)) (node (node (lf 84628054144109948558278664) (lf 7748524301755060109326) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1035945575865442498) (lf 111055641018406) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1144052860663513274) (lf 954862087988478004)) (node (node (lf 1324087980348203014) (lf 891794097059708948) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8929206034056162730178) (lf 111057654333508) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3244315) (lf 9297933718055750565916))) (node (node (node (lf 40133315338245) (lf 1125974681821003784) (lf 40133315338245) (lf 40133315338245)) (node (lf 1499191) (lf 111055640772634) (lf 1499191) (lf 1499191)) (lf 133056343589026) (lf 3285391)) (node (node (lf 96766755192972) (lf 8707773006888699510796) (lf 96766755192972) (lf 96766755192972)) (node (lf 16980091061) (lf 129749620391972) (lf 16980091061) (lf 16980091061)) (lf 16846315731) (lf 963859940924637212)) (node (node (lf 32437673615371) (lf 675621314945531924) (lf 32437673615371) (lf 32437673615371)) (node (lf 1486237360290619402) (lf 1098993765584617510) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 69827243729007) (lf 954865386523361338)) (node (node (lf 163830319906826) (lf 9224470996535902896148) (lf 163830319906826) (lf 163830319906826)) (node (lf 134154714497172) (lf 137447141605444) (lf 134154714497172) (lf 134154714497172)) (lf 3227943) (lf 9297969755648862617644))) (node (node (node (lf 1812045835) (lf 639588117464072204) (lf 1812045835) (lf 1812045835)) (node (lf 1515577) (lf 6979878938) (lf 1515577) (lf 1515577)) (lf 66528037642281) (lf 3244411)) (node (node (lf 115458788458643) (lf 675618016410648590) (lf 115458788458643) (lf 115458788458643)) (node (lf 17114325175) (lf 1071967769371164708) (lf 17114325175) (lf 17114325175)) (lf 69827109511255) (lf 1134996726899245086)) (node (node (lf 10537312397) (lf 1062930883167944724) (lf 10537312397) (lf 10537312397)) (node (lf 15906480269) (lf 108858631045170) (lf 15906480269) (lf 15906480269)) (lf 3195139) (lf 1117004868713644108)) (node (node (lf 129754989961356) (lf 1098960780235407382) (lf 129754989961356) (lf 129754989961356)) (node (lf 118211594469526) (lf 9224317901636362715206) (lf 118211594469526) (lf 118211594469526)) (lf 3326259) (lf 8657453082)))) (node (node (node (node (lf 155659) (lf 630578721601978376) (lf 155659) (lf 155659)) (node (lf 11879702701) (lf 1107967979624628246) (lf 11879702701) (lf 11879702701)) (node (lf 16846119115) (lf 9224480033421971603530) (lf 16846119115) (lf 16846119115)) (lf 3244363)) (node (node (lf 81000833945388945089052676) (lf 76970377641996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4094124059) (lf 1099008059235991578) (lf 4094124059) (lf 4094124059)) (lf 62129856700463) (lf 918823943845543952)) (node (node (lf 84022336846697872777953286) (lf 78069889384462) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5704884293) (lf 1108016358136594468) (lf 5704884293) (lf 5704884293)) (lf 16712106168) (lf 1135001675037114412)) (node (node (lf 29140078338053) (lf 1107966880112853012) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436448785) (lf 1099008059235991602) (lf 5436448785) (lf 5436448785)) (lf 3408145) (lf 1144034163059310682))) (node (node (node (lf 4630683653) (lf 909801896485879816) (lf 4630683653) (lf 4630683653)) (node (lf 33538661834773) (lf 3355738138) (lf 33538661834773) (lf 33538661834773)) (lf 6376087583) (lf 3359063)) (node (node (lf 113810124972175) (lf 1098955282677383180) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124061) (lf 111055640870948) (lf 4094124061) (lf 4094124061)) (lf 111225898279995991998988336) (lf 774708756574732316)) (node (node (lf 84122774184073) (lf 9002956941965119864846) (lf 84122774184073) (lf 84122774184073)) (node (lf 40136939708425) (lf 130849266237478) (lf 40136939708425) (lf 40136939708425)) (lf 68727732084845) (lf 1116991674574110772)) (node (node (lf 22542605918217) (lf 8707773011286746021908) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 1107996566926999620) (lf 1744981) (lf 1744981)) (lf 3375389) (lf 6862963501421172195358))) (node (node (node (lf 40134926082057) (lf 1062924286098440200) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307680279) (lf 137447141064730) (lf 34638307680279) (lf 34638307680279)) (lf 860197) (lf 3408241)) (node (node (lf 1812111379) (lf 9003074034455920082956) (lf 1812111379) (lf 1812111379)) (node (lf 4228341815) (lf 137447141310500) (lf 4228341815) (lf 4228341815)) (lf 66528305913909) (lf 1134996726765027356)) (node (node (lf 50031738707979) (lf 909808493555564564) (lf 50031738707979) (lf 50031738707979)) (node (lf 981896882577490058) (lf 137447141605414) (lf 981896882577490058) (lf 981896882577490058)) (lf 115457138711704186097745982) (lf 1080966176089964602)) (node (node (lf 3288703013) (lf 945838390623027222) (lf 3288703013) (lf 3288703013)) (node (lf 65426781003847) (lf 1108016358136594500) (lf 65426781003847) (lf 65426781003847)) (lf 3424553) (lf 9298113870836938735660))) (node (node (node (lf 122891) (lf 666609713080860684) (lf 122891) (lf 122891)) (node (lf 3825639449) (lf 135247849619482) (lf 3825639449) (lf 3825639449)) (lf 7584194637) (lf 3375485)) (node (node (lf 29139004497941) (lf 1098956382188814350) (lf 29139004497941) (lf 29139004497941)) (node (lf 96718788214909369626001440) (lf 115455700910116) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1684412239320891446) (lf 837761900606865448)) (node (node (lf 17044242358287) (lf 1125981278890655764) (lf 17044242358287) (lf 17044242358287)) (node (lf 43435743043599) (lf 945866977925742642) (lf 43435743043599) (lf 43435743043599)) (lf 3260675) (lf 981897979403911246)) (node (node (lf 3154436111) (lf 891795194289373206) (lf 3154436111) (lf 3154436111)) (node (lf 5973401673) (lf 1107994367903989830) (lf 5973401673) (lf 5973401673)) (lf 3375425) (lf 8657453092)))) (node (node (node (node (lf 1597579) (lf 9224011622776840503304) (lf 1597579) (lf 1597579)) (node (lf 11879686313) (lf 7748542320551616135190) (lf 11879686313) (lf 11879686313)) (node (lf 1794253) (lf 9003074072938827055186) (lf 1794253) (lf 1794253)) (lf 3391821)) (node (node (lf 774704907479523466) (lf 1062926485121433612) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3959840795) (lf 3355754532) (lf 3959840795) (lf 3959840795)) (lf 1648386740299874350) (lf 734172511369134104)) (node (node (lf 100615985504407) (lf 909805195021025294) (lf 100615985504407) (lf 100615985504407)) (node (lf 1630279) (lf 1126035154961088548) (lf 1630279) (lf 1630279)) (lf 68727731871803) (lf 918829992434565166)) (node (node (lf 10773132750418941878276) (lf 945837291111743508) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1728595) (lf 909835981346619460) (lf 1728595) (lf 1728595)) (lf 3293461) (lf 1144052854756982908))) (node (node (node (lf 4764803079) (lf 1071931485487136776) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 115454224138266) (lf 31339638464533) (lf 31339638464533)) (lf 8523604047) (lf 3375457)) (node (node (lf 927828394321764490) (lf 945832893065232396) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094009373) (lf 130849266090020) (lf 4094009373) (lf 4094009373)) (lf 132507124990128) (lf 837759151358033948)) (node (node (lf 101165338624136) (lf 1107963581578412046) (lf 101165338624136) (lf 101165338624136)) (node (lf 1646790) (lf 108858631045158) (lf 1646790) (lf 1646790)) (lf 14020102025498824900668) (lf 954863187500105782)) (node (node (lf 89464347826477860678565896) (lf 945837292588253204) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 64327135043605) (lf 1071972167417741380) (lf 64327135043605) (lf 64327135043605)) (lf 3490077) (lf 6863008537417445982238))) (node (node (node (lf 110512261177481) (lf 7748542312855034740744) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258007) (lf 6979731482) (lf 65424633258007) (lf 65424633258007)) (lf 958533) (lf 3252619)) (node (node (lf 3422740499) (lf 666610812592488462) (lf 3422740499) (lf 3422740499)) (node (lf 8523341879) (lf 1062958370958917668) (lf 8523341879) (lf 8523341879)) (lf 7852433461) (lf 837759151492251678)) (node (node (lf 85232590957989897410068490) (lf 1125981278890573844) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 42336231399437) (lf 111055641018418) (lf 42336231399437) (lf 42336231399437)) (lf 140204511772862) (lf 963880284506996808)) (node (node (lf 7315234829) (lf 82465922514966) (lf 7315234829) (lf 7315234829)) (node (lf 103366625961301253300994070) (lf 1126035154961088580) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3260715) (lf 7822338323837052616762))) (node (node (node (lf 614411) (lf 9224038646573628030988) (lf 614411) (lf 614411)) (node (lf 8120639513) (lf 108858631045146) (lf 8120639513) (lf 8120639513)) (lf 62129722466349) (lf 3473789)) (node (node (lf 46732801187861) (lf 891790796242845710) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548473) (lf 1108000964973576228) (lf 1548473) (lf 1548473)) (lf 136905775308983) (lf 1134999476013858856)) (node (node (lf 12751986838) (lf 945837291111497748) (lf 12751986838) (lf 12751986838)) (node (lf 131405532717255) (lf 1098989367538040882) (lf 131405532717255) (lf 131405532717255)) (lf 3326211) (lf 1080980469741125716)) (node (node (lf 131404458745999) (lf 909809593067388950) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120901657) (lf 9224480031222948347974) (lf 8120901657) (lf 8120901657)) (lf 3506497) (lf 137447141048353)))) (node (node (node (node (lf 872488965) (lf 675614713312362504) (lf 872488965) (lf 872488965)) (node (lf 16174686353) (lf 9076707893861119770646) (lf 16174686353) (lf 16174686353)) (node (lf 2072789) (lf 1126030756914511976) (lf 2072789) (lf 2072789)) (lf 3539279)) (node (node (lf 1171471) (lf 1125976880844144652) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 115454224154660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132507191861423) (lf 837759151089598488)) (node (node (lf 963857191877664914) (lf 1071934784022282254) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 118211393167559) (lf 6979731494) (lf 118211393167559) (lf 118211393167559)) (lf 1702429936633724986) (lf 819754099167117364)) (node (node (lf 30239724199943) (lf 1098959680724041748) (lf 30239724199943) (lf 30239724199943)) (node (lf 1522266157712302098) (lf 1071965570347876420) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 3326231) (lf 6862900449926877265948))) (node (node (node (lf 2617434119) (lf 74773770321928) (lf 2617434119) (lf 2617434119)) (node (lf 103366442524820) (lf 134148203511834) (lf 103366442524820) (lf 103366442524820)) (lf 1892547) (lf 3514795)) (node (node (lf 82209907429036952849072140) (lf 1107962482066489356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107373) (lf 108856349327396) (lf 12685107373) (lf 12685107373)) (lf 16846332147) (lf 918841536836894748)) (node (node (lf 50029725442059) (lf 675621311321653268) (lf 50029725442059) (lf 50029725442059)) (node (lf 50033081294923) (lf 1098989367538040870) (lf 50033081294923) (lf 50033081294923)) (lf 16980598973) (lf 1135007172595253302)) (node (node (lf 12349415560) (lf 1098959680724336660) (lf 12349415560) (lf 12349415560)) (node (lf 16443416787) (lf 129749620686916) (lf 16443416787) (lf 16443416787)) (lf 3522847) (lf 9297996769550045495326))) (node (node (node (lf 109962438246537) (lf 9224317867551502254088) (lf 109962438246537) (lf 109962438246537)) (node (lf 104465954168982) (lf 137447141163034) (lf 104465954168982) (lf 104465954168982)) (lf 16040911047) (lf 3449251)) (node (node (lf 5570453523) (lf 9002677718788222386190) (lf 5570453523) (lf 5570453523)) (node (lf 12819325087) (lf 1126008766681628708) (lf 12819325087) (lf 12819325087)) (lf 1135043461982863540) (lf 918841536971112478)) (node (node (lf 85835946946058649289785356) (lf 891794094777729044) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12249124497688531337228) (lf 130849266237490) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1056893) (lf 954875282128011340)) (node (node (lf 130304812884109) (lf 909809593067274262) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211661586583) (lf 9076707920249398837318) (lf 118211661586583) (lf 118211661586583)) (lf 3195187) (lf 909801896485855240))) (node (node (node (lf 111060205011083) (lf 76968230076428) (lf 111060205011083) (lf 111060205011083)) (node (lf 16711622839) (lf 1098989367538040858) (lf 16711622839) (lf 16711622839)) (lf 68726792233005) (lf 3383707)) (node (node (lf 99516339658901) (lf 1071934784022020110) (lf 99516339658901) (lf 99516339658901)) (node (lf 1630403) (lf 134148204068900) (lf 1630403) (lf 1630403)) (lf 2039929) (lf 900814494413422636)) (node (node (lf 270361) (lf 81368424267796) (lf 270361) (lf 270361)) (node (lf 130855776895174) (lf 1071972167417741362) (lf 130855776895174) (lf 130855776895174)) (lf 3514795) (lf 981902377450422358)) (node (node (lf 3288719405) (lf 1107967979624480790) (lf 3288719405) (lf 3288719405)) (node (lf 67626072694859) (lf 9076743951245441122378) (lf 67626072694859) (lf 67626072694859)) (lf 3293509) (lf 115454224400417))))) (node (node (node (node (node (lf 155653) (lf 630578717038575624) (lf 155653) (lf 155653)) (node (lf 7583703085) (lf 1062931982679834646) (lf 7583703085) (lf 7583703085)) (node (lf 12765696389844703002650) (lf 9224444004624952574026) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3342663)) (node (node (lf 24740957888517) (lf 1125976880844062732) (lf 24740957888517) (lf 24740957888517)) (node (lf 16711622825) (lf 130849266532378) (lf 16711622825) (lf 16711622825)) (lf 138554371571884) (lf 774708755769425936)) (node (node (lf 1237015) (lf 909805195020779534) (lf 1237015) (lf 1237015)) (node (lf 42336097181701) (lf 1108015258624950308) (lf 42336097181701) (lf 42336097181701)) (lf 16712122612) (lf 981879287706239020)) (node (node (lf 29139809902597) (lf 1062930883168059412) (lf 29139809902597) (lf 29139809902597)) (node (lf 5436465225) (lf 130849266532402) (lf 5436465225) (lf 5436465225)) (lf 3244303) (lf 1080983768276009050))) (node (node (node (lf 2483134469) (lf 74769341120520) (lf 2483134469) (lf 2483134469)) (node (lf 1378133375436873746) (lf 1125982378402840598) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 1135026967093543068) (lf 3342675)) (node (node (lf 81605370723245044522893318) (lf 76970377756684) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1548349) (lf 137447141064740) (lf 1548349) (lf 1548349)) (lf 1144045712428351662) (lf 1134996726496591896)) (node (node (lf 84628054252200188107210772) (lf 7748542316153569624078) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1646665) (lf 115454224400422) (lf 1646665) (lf 1646665)) (lf 1135045111048782010) (lf 963869287243235380)) (node (node (lf 1384489) (lf 9002902902068126203924) (lf 1384489) (lf 1384489)) (node (lf 8929188018558074372242) (lf 1062960569982206020) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3277083) (lf 6862999529118679597084))) (node (node (node (lf 40134925950981) (lf 891787497708224520) (lf 40134925950981) (lf 40134925950981)) (node (lf 31339772796967) (lf 115454224154650) (lf 31339772796967) (lf 31339772796967)) (lf 893033) (lf 3309935)) (node (node (lf 96766755176584) (lf 8707809035685718540300) (lf 96766755176584) (lf 96766755176584)) (node (lf 12684992669) (lf 130849266237476) (lf 12684992669) (lf 12684992669)) (lf 2007157) (lf 981874339434151964)) (node (node (lf 50029859659787) (lf 81366276587540) (lf 50029859659787) (lf 50029859659787)) (node (lf 981897982156300482) (lf 1126015363751493670) (lf 981897982156300482) (lf 981897982156300482)) (lf 69827243663455) (lf 963872585778118714)) (node (node (lf 163831125213194) (lf 82465788215318) (lf 163831125213194) (lf 163831125213194)) (node (lf 1761367) (lf 1099008059235991620) (lf 1761367) (lf 1761367)) (lf 3260711) (lf 7527109346167288709164))) (node (node (node (lf 106507) (lf 8707502790911056789516) (lf 106507) (lf 106507)) (node (lf 3825655849) (lf 129749620391962) (lf 3825655849) (lf 3825655849)) (lf 62129453998121) (lf 3277179)) (node (node (lf 1220629) (lf 78067741704206) (lf 1220629) (lf 1220629)) (node (lf 12819226783) (lf 1098989367538040868) (lf 12819226783) (lf 12819226783)) (lf 69827109511223) (lf 1135014319085289502)) (node (node (lf 12684861589) (lf 1071938082556903444) (lf 12684861589) (lf 12684861589)) (node (lf 1695823) (lf 1071965570347876402) (lf 1695823) (lf 1695823)) (lf 3219847) (lf 1135019267223158860)) (node (node (lf 1433647) (lf 1107967979624366102) (lf 1433647) (lf 1433647)) (node (lf 135254360342678) (lf 1062958370959196230) (lf 135254360342678) (lf 135254360342678)) (lf 3359031) (lf 8657600538)))) (node (node (node (node (lf 1161938600137375748) (lf 639585916293333000) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11879702697) (lf 1125982378402545686) (lf 11879702697) (lf 11879702697)) (node (lf 138003407855819) (lf 1071972167417921618) (lf 138003407855819) (lf 138003407855819)) (lf 3260747)) (node (node (lf 86321394720907) (lf 891789696731217932) (lf 86321394720907) (lf 86321394720907)) (node (lf 4228341811) (lf 1126029657402867738) (lf 4228341811) (lf 4228341811)) (lf 69826438094895) (lf 954852740864573456)) (node (node (lf 84023517438318590189256710) (lf 1062927584633176078) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5167947781) (lf 1126030756914511908) (lf 5167947781) (lf 5167947781)) (lf 2056315) (lf 1144008874291871788)) (node (node (lf 3557138469) (lf 1125981278890770452) (lf 3557138469) (lf 3557138469)) (node (lf 7583965257) (lf 1126029657402867762) (lf 7583965257) (lf 7583965257)) (lf 3457297) (lf 1144034165206794330))) (node (node (node (lf 4630814725) (lf 945830694041714696) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 4563697690) (lf 29140480991253) (lf 29140480991253)) (lf 6376054863) (lf 3359067)) (node (node (lf 113811198713999) (lf 1125976880844259340) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 115454224252964) (lf 8389107771) (lf 8389107771)) (lf 111225898279995991730552880) (lf 783715955829489692)) (node (node (lf 101715094462601) (lf 1062927584633618446) (lf 101715094462601) (lf 101715094462601)) (node (lf 57729259986953) (lf 134148203773990) (lf 57729259986953) (lf 57729259986953)) (lf 14020102025499227619436) (lf 1135006073083625524)) (node (node (lf 57727112241189) (lf 8781559987581718446100) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135158341) (lf 1126010965704917060) (lf 64327135158341) (lf 64327135158341)) (lf 3391773) (lf 8043555122140730982430))) (node (node (node (lf 79791760605864921497911300) (lf 1071931485487398920) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65425170161715) (lf 4563812378) (lf 65425170161715) (lf 65425170161715)) (lf 958573) (lf 3457393)) (node (node (lf 3422724115) (lf 9224434963340837355532) (lf 3422724115) (lf 3422724115)) (node (lf 4228341791) (lf 909835981346619428) (lf 4228341791) (lf 4228341791)) (lf 8389566549) (lf 1144003926019784732)) (node (node (lf 85231410240267290920763402) (lf 945837291111399444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 981897982089117834) (lf 1099008059235991590) (lf 981897982089117834) (lf 981897982089117834)) (lf 115457138711701987074490430) (lf 1116994973108994106)) (node (node (lf 4094009381) (lf 82470351618070) (lf 4094009381) (lf 4094009381)) (node (lf 47834326425623) (lf 1126030756914511940) (lf 47834326425623) (lf 47834326425623)) (lf 3162411) (lf 9298276000423524368428))) (node (node (node (lf 5033287691) (lf 666609715228344332) (lf 5033287691) (lf 5033287691)) (node (lf 8120639541) (lf 137447141310490) (lf 8120639541) (lf 8120639541)) (lf 7584194605) (lf 3391869)) (node (node (lf 46731190542357) (lf 78067876003854) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 1062964968028782628) (lf 1564861) (lf 1564861)) (lf 1684415537855774774) (lf 918826693899681832)) (node (node (lf 86441664369572614550798358) (lf 81367216209940) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 61028197556239) (lf 111057654333490) (lf 61028197556239) (lf 61028197556239)) (lf 3285391) (lf 1135020366734786638)) (node (node (lf 7449468967) (lf 909809593067290646) (lf 7449468967) (lf 7449468967)) (node (lf 5973385289) (lf 1126008766681907270) (lf 5973385289) (lf 5973385289)) (lf 3408193) (lf 8657600548)))) (node (node (node (node (lf 1335443) (lf 666607514057605128) (lf 1335443) (lf 1335443)) (node (lf 11879686289) (lf 909809595080851478) (lf 11879686289) (lf 11879686289)) (node (lf 2072795) (lf 9003083080138081812562) (lf 2072795) (lf 2072795)) (lf 3440973)) (node (node (lf 918820095555379338) (lf 1071933684510392332) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8254873651) (lf 4563714084) (lf 8254873651) (lf 8254873651)) (lf 132507192058063) (lf 756694357796782104)) (node (node (lf 118208171548823) (lf 945833992576860174) (lf 118208171548823) (lf 118208171548823)) (node (lf 1468216364308684806) (lf 4563812390) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 69827243499579) (lf 954858789453594670)) (node (node (lf 30239724216359) (lf 81370840334356) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618231379) (lf 945864778902454340) (lf 50033618231379) (lf 50033618231379)) (lf 3211543) (lf 1144052856904466556))) (node (node (node (lf 1543626759) (lf 1107960283042971656) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 6979616794) (lf 64324987297813) (lf 64324987297813)) (lf 8523603999) (lf 3408225)) (node (node (lf 927837190414786698) (lf 76972793823244) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8389107757) (lf 134148203626532) (lf 8389107757) (lf 8389107757)) (lf 16175186096) (lf 900809546141335580)) (node (node (lf 32437673631771) (lf 8781713106670514438158) (lf 32437673631771) (lf 32437673631771)) (node (lf 13490503816) (lf 945866977925742630) (lf 13490503816) (lf 13490503816)) (lf 139105067245805) (lf 963877534855512118)) (node (node (lf 101166882300040) (lf 8707809040083765051412) (lf 101166882300040) (lf 101166882300040)) (node (lf 12544308436063486623812) (lf 1098993765584617540) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3522845) (lf 8043600158137004769310))) (node (node (node (lf 110512261243017) (lf 909801898499457032) (lf 110512261243017) (lf 110512261243017)) (node (lf 65425170161703) (lf 129749620244506) (lf 65425170161703) (lf 65425170161703)) (lf 958501) (lf 3309943)) (node (node (lf 5570224147) (lf 666610813532012558) (lf 5570224147) (lf 5570224147)) (node (lf 8523341855) (lf 1071965570347876388) (lf 8523341855) (lf 8523341855)) (lf 139104933028021) (lf 878304192522305566)) (node (node (lf 1286173) (lf 81366410887188) (lf 1286173) (lf 1286173)) (node (lf 59928551710733) (lf 115454224400434) (lf 59928551710733) (lf 59928551710733)) (lf 140204511707326) (lf 981894680869027912)) (node (node (lf 59926403915789) (lf 82466727821334) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038939215151126) (lf 7748542346939895201862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309867) (lf 8043735281518988918842))) (node (node (node (lf 9597722763) (lf 675616912335618060) (lf 9597722763) (lf 9597722763)) (node (lf 12416639157) (lf 1126008766681628698) (lf 12416639157) (lf 12416639157)) (lf 8389501005) (lf 3506557)) (node (node (lf 46732801122309) (lf 909805195020763150) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548465) (lf 1126015363751493668) (lf 1548465) (lf 1548465)) (lf 140204310323415) (lf 783720904101576748)) (node (node (lf 12751986830) (lf 81370840088596) (lf 12751986830) (lf 12751986830)) (node (lf 113813078204559) (lf 1107996566926999602) (lf 113813078204559) (lf 113813078204559)) (lf 3350935) (lf 1117009266760155220)) (node (node (lf 104465417232526) (lf 945838390623223830) (lf 104465417232526) (lf 104465417232526)) (node (lf 1794139) (lf 945866979402203210) (lf 1794139) (lf 1794139)) (lf 3522881) (lf 3355754529)))) (node (node (node (node (lf 1409359877) (lf 675614715459846152) (lf 1409359877) (lf 1409359877)) (node (lf 32439284441139) (lf 945838392099880982) (lf 32439284441139) (lf 32439284441139)) (node (lf 1745053) (lf 1108019656671527016) (lf 1745053) (lf 1745053)) (lf 3195219)) (node (node (lf 25840603766799) (lf 76969169698828) (lf 25840603766799) (lf 25840603766799)) (node (lf 12752224443) (lf 6979633188) (lf 12752224443) (lf 12752224443)) (lf 140203773255855) (lf 878304192119652376)) (node (node (lf 963870386017198226) (lf 1098956382189158414) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 127008023109831) (lf 129749620244518) (lf 127008023109831) (lf 127008023109831)) (lf 140204578857147) (lf 837768497676632116)) (node (node (lf 1324087980348211239) (lf 1107966880113000468) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1522266157846519826) (lf 1107994367903711300) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 3408153) (lf 6346436651858344083484))) (node (node (node (lf 4764917767) (lf 74771354501128) (lf 4764917767) (lf 4764917767)) (node (lf 134153036562613) (lf 135247849357338) (lf 134153036562613) (lf 134153036562613)) (lf 1892515) (lf 3539297)) (node (node (lf 82209907429036952849072136) (lf 1125976880844406796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 111055641018404) (lf 16980091067) (lf 16980091067)) (lf 16443662547) (lf 927831143905607708)) (node (node (lf 50031738724379) (lf 675621312529612820) (lf 50031738724379) (lf 50031738724379)) (node (lf 1486237360290627659) (lf 1107996566926999590) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16980549869) (lf 900822190994817082)) (node (node (lf 3959808045) (lf 1107966880113295380) (lf 3959808045) (lf 3959808045)) (node (lf 14295916693) (lf 130849266532420) (lf 14295916693) (lf 14295916693)) (lf 3178789) (lf 9371783745845017919518))) (node (node (node (lf 109962438312073) (lf 1062924286098735112) (lf 109962438312073) (lf 109962438312073)) (node (lf 135252682408119) (lf 108856349327386) (lf 135252682408119) (lf 135252682408119)) (lf 16577781959) (lf 3506553)) (node (node (lf 10134659219) (lf 675618011847245838) (lf 10134659219) (lf 10134659219)) (node (lf 17114325179) (lf 945866977925742628) (lf 17114325179) (lf 17114325179)) (lf 1135041812513849524) (lf 954870333990141982)) (node (node (lf 10478020867438799962132) (lf 909808493555646484) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15906480331) (lf 134148203774002) (lf 15906480331) (lf 15906480331)) (lf 1056889) (lf 963882483530252364)) (node (node (lf 103365905588364) (lf 945838390623109142) (lf 103365905588364) (lf 103365905588364)) (node (lf 135804116164759) (lf 9224281872839343685702) (lf 135804116164759) (lf 135804116164759)) (lf 3227955) (lf 81368424128532))) (node (node (node (lf 1155085) (lf 76969169600524) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 1062964968028782618) (lf 12416622761) (lf 12416622761)) (lf 139104396091565) (lf 3539327)) (node (node (lf 117110136316053) (lf 1098956382188896270) (lf 117110136316053) (lf 117110136316053)) (node (lf 1663171) (lf 135247849914404) (lf 1663171) (lf 1663171)) (lf 66528440393833) (lf 918828892922937388)) (node (node (lf 270353) (lf 891794094777843732) (lf 270353) (lf 270353)) (node (lf 113813011087502) (lf 1098993765584617522) (lf 113813011087502) (lf 113813011087502)) (lf 3547567) (lf 981902379597906006)) (node (node (lf 3288719401) (lf 891795194289618966) (lf 3288719401) (lf 3288719401)) (node (lf 50033349713947) (lf 1071967769371410506) (lf 50033349713947) (lf 50033349713947)) (lf 3342661) (lf 134148203773985))))) (node (node (node (node (node (lf 90119) (lf 630578719186059272) (lf 90119) (lf 90119)) (node (lf 7583703081) (lf 1071939182068793366) (lf 7583703081) (lf 7583703081)) (node (lf 14698569931) (lf 9076897073632771997770) (lf 14698569931) (lf 14698569931)) (lf 3457353)) (node (node (lf 42334217674757) (lf 76968364376076) (lf 42334217674757) (lf 42334217674757)) (node (lf 16711622809) (lf 134148204068890) (lf 16711622809) (lf 16711622809)) (lf 1957999) (lf 810737552788455440)) (node (node (lf 30238650343447) (lf 78072305205262) (lf 30238650343447) (lf 30238650343447)) (node (lf 5704851525) (lf 1126029657402867748) (lf 5704851525) (lf 5704851525)) (lf 136905708437688) (lf 1080958479508570156)) (node (node (lf 3557105701) (lf 1071938082557018132) (lf 3557105701) (lf 3557105701)) (node (lf 5436448841) (lf 134148204068914) (lf 5436448841) (lf 5436448841)) (lf 3293455) (lf 1117012565295038554))) (node (node (node (lf 4630618117) (lf 74770146426888) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 9076897045045469675542) (lf 1482805) (lf 1482805)) (lf 6376087639) (lf 3391829)) (node (node (lf 87420906365067) (lf 76972793675788) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094124085) (lf 4563812388) (lf 4094124085) (lf 4094124085)) (lf 1974385) (lf 734173611149213724)) (node (node (lf 84628054252200188107210760) (lf 909805197034340366) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 44535120453701) (lf 6979878950) (lf 44535120453701) (lf 44535120453701)) (lf 1144052310303523002) (lf 981883685752750132)) (node (node (lf 26940786663461) (lf 7748542319452104507412) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206032956583854226) (lf 1071967769371164740) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3293467) (lf 8043591149838238384156))) (node (node (node (lf 22541666230281) (lf 909801896486141960) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772796951) (lf 6979633178) (lf 31339772796951) (lf 31339772796951)) (lf 958569) (lf 3342703)) (node (node (lf 1204243) (lf 1098955282677825548) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 134148203773988) (lf 16980091053) (lf 16980091053)) (lf 68727597867093) (lf 1080953531236483100)) (node (node (lf 50031738740763) (lf 81367216111636) (lf 50031738740763) (lf 50031738740763)) (node (lf 8043708269824413548682) (lf 130849266532390) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69827243663423) (lf 981886984287633466)) (node (node (lf 163831125229578) (lf 82466727739414) (lf 163831125229578) (lf 163831125229578)) (node (lf 48934106587207) (lf 1108015258624950340) (lf 48934106587207) (lf 48934106587207)) (lf 3309863) (lf 8043618180232095678508))) (node (node (node (lf 5033271307) (lf 8781289767206029213708) (lf 5033271307) (lf 5033271307)) (node (lf 8120639543) (lf 130849266237466) (lf 8120639543) (lf 8120639543)) (lf 66527500509225) (lf 3309947)) (node (node (lf 29139004465171) (lf 78069889187854) (lf 29139004465171) (lf 29139004465171)) (node (lf 17114325167) (lf 1107996566926999588) (lf 17114325167) (lf 17114325167)) (lf 66528440148023) (lf 774711505823563816)) (node (node (lf 12684861581) (lf 1098959680723779604) (lf 12684861581) (lf 12684861581)) (node (lf 44535523139655) (lf 1098987168514752562) (lf 44535523139655) (lf 44535523139655)) (lf 3227907) (lf 1135019269370642508)) (node (node (lf 3288719399) (lf 1125982378402283542) (lf 3288719399) (lf 3288719399)) (node (lf 1108003719927611542) (lf 1071965570348154950) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391803) (lf 137447141023770)))) (node (node (node (node (lf 1204363) (lf 639585918440816648) (lf 1204363) (lf 1204363)) (node (lf 11879702673) (lf 7453376400973216923670) (lf 11879702673) (lf 11879702673)) (node (lf 137453652033738) (lf 1098993765584797778) (lf 137453652033738) (lf 137453652033738)) (lf 3293515)) (node (node (lf 95118293082253) (lf 909804095509135372) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228341787) (lf 1126034055449444378) (lf 4228341787) (lf 4228341787)) (lf 1648386740367253550) (lf 981874338628845584)) (node (node (lf 84023517546404981246148614) (lf 1098956382189010958) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5704818693) (lf 1108019656671526948) (lf 5704818693) (lf 5704818693)) (lf 69827377979483) (lf 810743601377476654)) (node (node (lf 3020201989) (lf 891794094777991188) (lf 3020201989) (lf 3020201989)) (node (lf 5436416017) (lf 1126034055449444402) (lf 5436416017) (lf 5436416017)) (lf 3178773) (lf 1135039058432458864))) (node (node (node (lf 1006706695) (lf 74773770305544) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 108856349065242) (lf 64324987412517) (lf 64324987412517)) (lf 8523604055) (lf 3539291)) (node (node (lf 113810124955787) (lf 891789696731480076) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094074909) (lf 6979731492) (lf 4094074909) (lf 4094074909)) (lf 111225898279994892218925104) (lf 810737553593761820)) (node (node (lf 101165338640532) (lf 1071934784022577166) (lf 101165338640532) (lf 101165338640532)) (node (lf 57729259970569) (lf 135247849619494) (lf 57729259970569) (lf 57729259970569)) (lf 14020102025499227619388) (lf 837769597188259894)) (node (node (lf 57727112241161) (lf 9002920916466635718676) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734814781461) (lf 115455700910148) (lf 46734814781461) (lf 46734814781461)) (lf 3440925) (lf 6862999530218191224862))) (node (node (node (lf 92919001391241) (lf 1107960283043233800) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239992635415) (lf 111055640870938) (lf 30239992635415) (lf 30239992635415)) (lf 892997) (lf 3482023)) (node (node (lf 5570207763) (lf 9224470992137856385036) (lf 5570207763) (lf 5570207763)) (node (lf 8523341883) (lf 945864778902454308) (lf 8523341883) (lf 8523341883)) (lf 8389566517) (lf 774708756708950046)) (node (node (lf 85232590831888008332066826) (lf 1062930883167862804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1679437) (lf 1126029657402867750) (lf 1679437) (lf 1679437)) (lf 140204578889967) (lf 1135009371618508858)) (node (node (lf 3020201997) (lf 1098960780235325462) (lf 3020201997) (lf 3020201997)) (node (lf 65426781003799) (lf 1108019656671526980) (lf 65426781003799) (lf 65426781003799)) (lf 3195179) (lf 8043618184630142189620))) (node (node (node (lf 221195) (lf 7453151215494289850380) (lf 221195) (lf 221195)) (node (lf 3825541145) (lf 909835981346619418) (lf 3825541145) (lf 3825541145)) (lf 68727060930637) (lf 3416479)) (node (node (lf 46732801155093) (lf 78068681310222) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 1071972167417741348) (lf 1564857) (lf 1564857)) (lf 140204444672215) (lf 954855490918711336)) (node (node (lf 86441664369572614550765582) (lf 81368424169492) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 61028197523471) (lf 1062960569982206002) (lf 61028197523471) (lf 61028197523471)) (lf 3293443) (lf 963886881576763476)) (node (node (lf 7449468943) (lf 82470351716374) (lf 7449468943) (lf 7449468943)) (node (lf 8120901717) (lf 9224444002425929318470) (lf 8120901717) (lf 8120901717)) (lf 3440961) (lf 134148203511841)))) (node (node (node (node (lf 1597587) (lf 666607516205088776) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 8781559988681230073878) (lf 16174686381) (lf 16174686381)) (node (lf 1794205) (lf 9224471030620763357266) (lf 1794205) (lf 1794205)) (lf 3457357)) (node (node (lf 918828891648401546) (lf 1098955282677268492) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 67623924949019) (lf 108856349081636) (lf 67623924949019) (lf 67623924949019)) (lf 140203907735759) (lf 774708756306296856)) (node (node (lf 118209782161559) (lf 78072305451022) (lf 118209782161559) (lf 118209782161559)) (node (lf 1468220762355195910) (lf 111055640870950) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1702429936701104186) (lf 981880387217866798)) (node (node (lf 25841275035655) (lf 1062930883168206868) (lf 25841275035655) (lf 25841275035655)) (node (lf 50033483997203) (lf 108858631045188) (lf 50033483997203) (lf 50033483997203)) (lf 3277079) (lf 6346391615862070296604))) (node (node (node (lf 2617368583) (lf 1125974681820889096) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025301) (lf 129749620129818) (lf 134702591025301) (lf 134702591025301)) (lf 12987084340326780502048) (lf 3440993)) (node (node (lf 927837191354310794) (lf 1062926485121695756) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107741) (lf 135247849472036) (lf 8389107741) (lf 8389107741)) (lf 16175169712) (lf 900827138327379996)) (node (node (lf 50029859676187) (lf 675621309711040532) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646728) (lf 111057654333478) (lf 1646728) (lf 1646728)) (lf 16980599029) (lf 981884785264377910)) (node (node (lf 12349472937) (lf 9002956945263654748180) (lf 12349472937) (lf 12349472937)) (node (lf 12544308436063486623764) (lf 1108000964973576260) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3359007) (lf 7822257243650597011486))) (node (node (node (lf 92369178460297) (lf 9224281838754483224584) (lf 92369178460297) (lf 92369178460297)) (node (lf 65424633159703) (lf 134148203626522) (lf 65424633159703) (lf 65424633159703)) (lf 565285) (lf 3408249)) (node (node (lf 3422773267) (lf 666610814739972110) (lf 3422773267) (lf 3422773267)) (node (lf 12819325111) (lf 1098987168514752548) (lf 12819325111) (lf 12819325111)) (lf 136905641074869) (lf 900827138461597726)) (node (node (lf 15944730714125) (lf 81367216193556) (lf 15944730714125) (lf 15944730714125)) (node (lf 59928551661581) (lf 6979878962) (lf 59928551661581) (lf 59928551661581)) (lf 140204243271870) (lf 1135017068199903304)) (node (node (lf 90673421238059478307602444) (lf 82467935780886) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 103367511432038939215052822) (lf 909835983359918150) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326251) (lf 9298140900131284402234))) (node (node (node (lf 13624254603) (lf 675616914483101708) (lf 13624254603) (lf 13624254603)) (node (lf 12416639145) (lf 111057654333466) (lf 12416639145) (lf 12416639145)) (lf 8389500973) (lf 3539325)) (node (node (lf 83418980732527781374738436) (lf 945833992576598030) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515697) (lf 129749620686884) (lf 1515697) (lf 1515697)) (lf 140204310192311) (lf 810742501865848876)) (node (node (lf 270367) (lf 1062930883167961108) (lf 270367) (lf 270367)) (node (lf 131405532717199) (lf 1126010965704917042) (lf 131405532717199) (lf 131405532717199)) (lf 3449251) (lf 1135023665269669972)) (node (node (lf 130854635831471) (lf 82470351814678) (lf 130854635831471) (lf 130854635831471)) (node (lf 67626341195859) (lf 8781596046065551425610) (lf 67626341195859) (lf 67626341195859)) (lf 3547567) (lf 8657453094)))) (node (node (node (node (lf 2483101701) (lf 9224047651573859532808) (lf 2483101701) (lf 2483101701)) (node (lf 11289668611578937106450) (lf 1071939182069088278) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 2072781) (lf 1126035154961088616) (lf 2072781) (lf 2072781)) (lf 3227987)) (node (node (lf 43433863553039) (lf 76970377658380) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 130849265991716) (lf 137451705696443) (lf 137451705696443)) (lf 1144046262788341966) (lf 918823944382414872)) (node (node (lf 963870386419851410) (lf 1107963581578117134) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1035941177416278210) (lf 134148203626534) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 140204578660539) (lf 900818892459933748)) (node (node (lf 1324083581899038726) (lf 1125981278890917908) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 120410953392339) (lf 1126008766681628740) (lf 120410953392339) (lf 120410953392339)) (lf 3424537) (lf 6715389547731715719196))) (node (node (node (lf 4765048839) (lf 891787497708077064) (lf 4765048839) (lf 4765048839)) (node (lf 134152768102548) (lf 137447141048346) (lf 134152768102548) (lf 134152768102548)) (lf 1990851) (lf 3211631)) (node (node (lf 82209907429036952849055752) (lf 7453376395475658784780) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 115454224400420) (lf 12685058221) (lf 12685058221)) (lf 16846348531) (lf 954852741669879836)) (node (node (lf 32437673615379) (lf 7453160227091591118868) (lf 32437673615379) (lf 32437673615379)) (node (lf 1486230763086635018) (lf 1126010965704917030) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 139104664527037) (lf 918836589504331834)) (node (node (lf 3959808011) (lf 9003074038853966594068) (lf 3959808011) (lf 3959808011)) (node (lf 134704470319253) (lf 134148204068932) (lf 134704470319253) (lf 134704470319253)) (lf 3309861) (lf 7822230229749414133804))) (node (node (node (lf 1138699) (lf 1125974681821446152) (lf 1138699) (lf 1138699)) (node (lf 135252279746710) (lf 111055641018394) (lf 135252279746710) (lf 135252279746710)) (lf 135255904018630) (lf 3187075)) (node (node (lf 14161191059) (lf 675618013994729486) (lf 14161191059) (lf 14161191059)) (node (lf 12819292335) (lf 111057654333476) (lf 12819292335) (lf 12819292335)) (lf 1135043461982617780) (lf 963877533244899358)) (node (node (lf 10478020867438799962124) (lf 945837291111481364) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13758980237) (lf 135247849619506) (lf 13758980237) (lf 13758980237)) (lf 1056881) (lf 981896879892283468)) (node (node (lf 129754989985965) (lf 82470351699990) (lf 129754989985965) (lf 129754989985965)) (node (lf 135804116066455) (lf 945864780378947654) (lf 135804116066455) (lf 135804116066455)) (lf 3277107) (lf 945837291111456788))) (node (node (node (lf 24740957921293) (lf 76970377560076) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622745) (lf 1098993765584617498) (lf 12416622745) (lf 12416622745)) (lf 132507057627309) (lf 734170311808974864)) (node (node (lf 810733705035423890) (lf 1107963581577854990) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1728707) (lf 137447141605412) (lf 1728707) (lf 1728707)) (lf 113643749955258445950812216) (lf 927836092177694764)) (node (node (lf 29140078370853) (lf 909808493555761172) (lf 29140078370853) (lf 29140078370853)) (node (lf 130855776895118) (lf 1108000964973576242) (lf 130855776895118) (lf 130855776895118)) (lf 3211529) (lf 1135024764781297750)) (node (node (lf 7583703087) (lf 909809593067536406) (lf 7583703087) (lf 7583703087)) (node (lf 67626072694811) (lf 1098989367538286666) (lf 67626072694811) (lf 67626072694811)) (lf 3211591) (lf 111057654333473))))))
set_option maxRecDepth 524288 in
private def p24089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184e33786128bcf19bc2f3462d8cf618b22d2c6430b49164632185908aff19842bf44378c7a10da2f9c639086d17c631b84368ae718d421b42eb8be60baa2b0c5f105d500362b0800c8ac715cc006438d8ac600320b6c17702d902f60be80bc82df05dc0b74207871a081a68ec2b11a3902ee0be80ba99e7157c679463385fe18ca2f7c27d19910d2617e8348874b0bfc1d243a385fe0e8a190c2fb06410c7e17d831e874f0bfc1d343a985fe0ea21a2c2fd06890d3617e834c868f0bf41a3434b85fa0d2a2e5c2eb0bde196c2e54659844a177c0e245f585d610dc32c85f48bd717ac1754d6b85d617dc2fa4cc1844a071c2efccc10bbd35a622d83790645359e03a80c1012d35961fa839a9ac70d0c65d839c9ac311242258d5f888a2b0a63ac0db18e931660348c589abb036c1cc4cb78986110a622c0391889183e28d8cb70c1d15ae2b5800c9ab730dc2ed4d5987fe0e6a6abc3ff073916262f485889aab32bc0d145878c62161a6a9c3ff1849159e2b3800c89fb13f427546658c8619926a8c3191a8330dc2e746539a821802320c6530c81353e62d83429a9b150c28d4c7780c631da6a5c0711a9310041a14d47834615be006856f0b8d339614b8ce49a5f00fc6974d458c02350e2a18d418ca619042494d3f839e0712644c073191134f628d8c9d0739175e2eb851b0bd219a269dc1c9038934e618c85ff801a17fc330856299bf198466f4d3784a2170269ac543092534ce30484930c7f198431f4d3186ca0d0a697cc87034534b61e283188f8f04dc3e34d2b86aa074c626cc4d03893166068816b006a1616052800d18b21612694c17901da09bc09442078abe081c23284ae9a4f124419f8c4b0c8907fe0ff84aa9a4b0adc2984d23822e348613c812e8c5f0c041c3835a8b1b10dc2c6816e8b7705e4155813d02b910160b684050c5e16ea68fc179056601fc0b04d1d8ab61344299497d845e08d44be4c8d801a32340a64d1b897a0bfc06f83bf074d34660f484ac9a2f03b468040bb84120e4405d4d159a0618ec2994d13856e14cc0ae863b8cea16ce31d85b29a2312e42214d0f85f60dd41a64c3385f6038425e8c328afb15f42dd4c9f993e12ba686c299038916b61f7817904e603b409485ad02b9342e136817907e603ac0924d0182f63402684c2eb024e17bc2cfc65b0b3d336e22d849e8bcb19ec2f2465d82f204dc2158cdb02bd168632e863b0b41341e03c80189a0b045c0984d03856e0582319c0df074916362db86328af315e42c6462f8afa18ba324c6490b6f19ec2db4cf199e218a2680c1290b5a058267fc4ed19fb176c328c6610ca133ee2e28c5f044133e609580dd023933de1fd8cec99eb0ffc67645ad8b5a19bc2ce464d8af21932303c64f0c0d33ce1048391095d19b6337866c8c4f131c1f78503076e189c32b45fb8c6217ea678c65b0ce133be036833e99db0a54635c0db18d533ae1ce8621801a1884321856a99d3116c1914ce7838e30d430f47d5852a1f523e8c4010fa1339612785c099c70f6c191450185d614042bb85ee86470bec1914cd9886e33641dc42d785ae0be2670c4bb0885337e2ff83168bdb17b41754cd599aa0baa66ec295044919662be863c8aef15dc32c4cdb886e16b4337863482b715ec0ad4cd98c6a189e337862699af1764327867299ab17ac33cc67b0cf11656330859499a72bd41fe8ae899a3054c667c61f0b47194c2d14ccd84260afc0ee4ccb897e110a664c2bf047915ee2d982eb0af617ca663c15319860712662c2d70539197e32f859499871694660c6430ba532fe1b58b948b07160c3308608997b0d0465dc60b0c3d32e62d38cb78c62199a65ac0a5196732ac3004cb188b6110a651c2b7194532be0528cad8b8632ae32985849953116422145658bfe1594304833e994f153c22c84f8994b116c57c454d8ab21532651c55b05d605842f68ca18cde16b2256c55f095a327e175864d0c9e17c22b6c0050006054c2d2856d0c1a0d0a64ec61f0cc7194c3314c9b80260c8a315c67b0c55186633d8618989b31346284c9998a6173a64bc5c50b2f190c2cb4c8199020c52301c6310c0532561a18c93989a071a648c06b03d6071a647c0cb004631dc0068c8d98b2168a63bc0cb18ed15d62ba85d6991717542b8c00d0adf15c42b74c898686313461d4c4198820c522e4c5750b91321e2e483190aea1812642c6610b0517062e081a299070f6c08f4c818c0618c42e34c7f873a31f663c831898f70f2c18c8c2518f317fc32fc6610c39182e329860a8ba3094411245698ba215a430f839a8b1f197c2c74c7782ae054263ac251079631aa639c22318d20e6a311c6310c4531c6321862098df00fc0d04c6d83da070a635c39d044a31a631186310bc1319e01b81f1034531960d085c18b8215942ed822498c730ac2ed45bd8cbe16f2630c22f0445160632f858098bf190c2ef4c5d8682316e006860b18b3194c2b34c578182315603a80b498a730ac0cf4c5180e60d02627cc4b068531362ea8c4b8c62183a624c0710685311e1b48c458686310e18c8c41986e182261fc075003130f661681c6987701bc0e34c398baa071a61bc6610bfd30d632985d098670f6c1d44c3183da309c617c1a3185b173c615c6610b8130a61b48318984f01bc0f681c6984b03641ce4c23807e068a18dc31b0665) (q (ReplayFast.packedGroup 6 0x18841cd4e4d81b63932139c17b04e508260be82088a0305ec280458780d6161a70cc03b1c31166e01e859a9b0f01bc6c34d0982fa34226a4c06f1a910fae1c283ea9c5b01c47164cd181b23342621c06d188518f615b863c989b01cc6264e4781ba006231bc0cf1c8d06ee2ad8636837306ec17b81b89c770fcc71d4e4380f2390a6fac0e11be9384613c8e10994f12fc6534e81807e067a73fc2e90aa539f6143812e9cf70bc417b825a9cf30a042854e77841607d273ac2df03e939ce17b82f50475342615482031ad509ce1f982731a11327e33a8532841308241c88c9e9ce312e465484b49cdf01c41fe8e568f4f04d43d34e6d88b23442735c4c107b20ea2734c3770699399e2a184ec9ccb01dc1b0834a9cc7034c2b84d8f86da07bc6c7450184e60fcc2804dff886a37fa32bc6570a0535260f68d868c1f01c414b84011a92150c3074e619ca600fc30283149cbf0fd41a64e5d8826337a72dce5b12ce0ebc5634e5b875a0ec44ac4d7580d635d2086c0d1021910de0f7849087d70fac21684369cb301a406b85629caf036c6754e5580de158a729c03f0ac5344e0388d129aaf0afc11d45878b0e071a668cd5707fe3342728c4bb0a6a1492695c0651a55125624a84b48b2315ac2c88c5f01f204f41114e4f8c220d0a726c5dd0c3e088c1cd82270756040a725c1e10df939262618e049c8f0ebc1cd4c9d8736327428c4d378016001c69b4e45879a093c6354e4386ea02ca720c2b70a5d38fe6d8822483c70afc161848483c3078417a81e29c7b0bfc17d83e09c7709cc27f4d5981b2356271cc07906ea0d2271bc377069138d61e683989c670ba40ba40ad841e02b406142e385c6154a24fc49f094a084610884b69b3b0fec6ce4e3196c60cac5ab4e2f87f60e72716c3cb1a2538ae2068d9e9c530db41a1458386da0d0c2c180a49c4f084c15d82f89c4b100428d4e0988ba3822711c6250731388603585629c3f12d4241459b82220c642cd86049c3b11244b04e1b881a0d2a70cc24f01a6385e2b781a09c2b03841ee84c10749384e142850a9c23044c0974e0f84da132427f44f785c613dc2a94e0d850e04ca705c21b018938261ef83229c0f12fc6544e05882610641d342a380ee0d7c1a442a1852a0a644a3424185420bb4151423f84820bcc11f4e0380720c52700c3f506ca0d326ffc2d50a951eb633c854a8f571e5c3d6813d0f5537f606080589bf7093c01d85c09bf30a640e34df781a6093c1104df587b60ea2644c401053232226f9c3fd073537c603580a29bdf30dc18a4ded82d2079405b45878b0e0292677c36b007231046774c9380e6324c6f04deb835a067a64ac073192931ce06d8c729b1f01cc6c7833e9bd305ac0524de786ea37722ebc5d7038d37960d68db89bc707c401b819e989f313c2ea4de180e60cfa6efc0650cb10cf61b2833c9bbb01dc1b083489bb701940e14dd98066374a6ebc2e502e9375602a82830265374e2ff83149b0f035c6c34dd186d20cfa617c009185d361e1498d869b83036c6e04dcf855a14bc6e6c66d0bd9372e64581c49b93094c06982249b8f15ac2d2814e9b8b09440ce4dc3889e11342228bbe9b8309441104dbf875a25e26dec2210bbe070a6ddc44f088a2eba6dcc03b0341364e06a83cf04ae364a6dbc3cb1afd36d61fe8db3852631aa6c7cd8f0c2111e61498cc088db0084412446b80e611b423584790922070c2ba86469b63317c2b54daf9b5e008400e89589b5f20a4015881484f709ec2834dad838a09862ef822284bf0984177825e9b57035c14985d09b5300ac4ab4da787ea0d3c6284d2983ca34a2202c42b0809181e06f83bd074d17ce1fa83c51b3d0cc619886070be5369600a84429b4700a44b74da1964a07ac48a4d9f89860ea22b2c3690aca30a26cec3431b3732ec1cd4d998a8213b2689c3fd1a25161e2c385d49b2f18841cc446d80e611b26cac4451581364e01d81109b23095c01d81a288db0cfc693861108da363e2ba81c29b1b07bc0e14d8b8c3a36262ca81109b0f09446604d8586ca05a405b4d8383d600dc0d14d81985e070a6bfc03f062d35f6095805c9af700b400f88389af308bc1104d7789d6119c0d04d7583d6070a621c03906d6310c19f4d73805e15c26b8c5710bc2088232bc6570cda14ba6b7c03d062d34962228d249adb206c01089d69ab70f2c1e789d89a63036c5534d298a821292692c451089e2b0268bc3431a2b0f141b283229a270d0c65d864e9a070ff43278cbb18a1337e25d85370a49198606d80730cc1328e09581008cf7356c18b466f99be0e32321c0390c8519861fe8293068608942f186108cb712941fa8d308c9f0ff4612464386d60c62202c1770809056e0bc815a8c7b05e468a463987e2345a31bc1791a25189e2ad86268c6b05e4651463187e234a20ffc55f03fd17de2ad8d248bd305e468145038aba140a0afc17902bd05760bc815c82c305e40b045498ab215222a5c5590a9513fe2ae84fe817f05f405f44a98abe12a2257c55f095d04a60bd8128824705ec091412582f60492093c17b024d14be2ad852e8a67156c299452d8ab614b2298c55b0a6112ae2af84aa8b6b17dc2da45638bd2158a2f1c5e90bc516a62f485a88b3717a42cd45a78c62169a2ccc6310b31164e31885928c2f193c30b45d98c9e1762314c65b0c51) (ReplayFast.packedGroup 6 0x1124512829707fe356464e861f0ab618f42d1815091d70fec14a8c948cfb115c33e47d5845a0ebc741467d8cfa117400b8015018e3e1c70483650faa110c25f84b917f230244758f391f0a114c49548eb818e23aa604c453182d2fe62298f1691d723ac2298bf891d7352c30885751ef5236e0f68c888fab11747c38e0906ca037433e8017002a110c25f84b90faa3ce4475894b07fe114c46d86370c4a396447e48db818e3e1446d494b88a62c42475cf39018e3e2c2298f8511d51f5606e83c3081e1f544a583ff18120ebc31b8e830c3e08c43058d4b15c930262298eac9297252c65d84531811252e22989c28fab3e2c3ea8f7f1f111f5606e894b1d7e0fec1d682410fa93e2e2298a8e9f13114c53d4f878892277a7c2c037052a01ac7a54f8381ca038a7c0c4531d7d3dee2f18073052a158c112819b038d2a0e2248a828cfb3dcc2248f7b1f022a6c22e80dd09c2005c00a844309723e0c1d78b4b1d0608c433e4f8388a625e27c0c45d002e0054688845314913dfe1fd86370c3e182c7bec07306853dee22489ee9ef301cc53b4f7787fa2cfa7bac2311d053dce22e8f71802e00546654f6f889e2a0a7b6c2151d4d37e60378df89ed70a646484f6780d200d40b58f670ad53afe75f89ce9db301ac76c4f3580d200d40b58f350ad53ae65858aa318623d924fdc98b01ba27ea4fcceb913f13da651180dd13793d9e2cb81109ecb25a406e89e49ec730d40e48ec29ec3238c06e88d88f5f0f3c3d78dc88cfb2a8c25c8aa08a9b15340b7857d8afa19f219ec3fb052a0cf27afc00f1d26259219ec0c7044a31ac2f083c518960cf41914b0f89762c3a760cec113893d7620083409eb7095c0d04f5985ba155a7abc4dd09b23d5614085088a5314a411384dc986300ec149824f1861351e01d824f1a8d3d4e0378c270076322a7a8c23115ad3d3e1ef8d689e9b06b401b8f409db300dc76c4f4b9916324272cc0371cb13d261278d709a1309946844f4782d60a4c2c34f4583a2070a7a1c40907760e8a7a0c56f1bc53cfe77782249e7b0ff431286110c9e0f141918365189132ee1fe8c49197618da79dc63b0bed3b662b88ed89e73003c7934f3781820252797c40b1e5d3cd62d281529e67188c32a4f318526309a797c35f06953c9e71c83751e4d3cb61278c669e5707ac2e04f2983da1702793c41306993c964f880dd12f53c8e0d7819e96d72dac06f897e9d2b01c474a4f21955a03844ea4ec593ee03845bc4e4f80e20dac7628e4e93e727cc06e897e9e0f0b6c0b9498396f2037c4c1493b9e0e038406f893a988b0dac6224f1f946603844e24f1d957e03844eb4f1b869e359a789cf1301c2037c4a14f199352037450a4f1794fe03844e74d8583ca36126c4cd890449177e0e882931d86177c6304f158222051c1124f13943a03744d94f11852a071a761c06f1d853c3e06e8a129db701bc76d4df39be6037c06e89dc9be724e4070895e92c3258406f8aea876f18a41db4c4192ba03744ed45ff807a17fc6b7433f98820cfa65ec07107fa32f41d68df29e1b00b4013888e9e17257406f8adc9e133c0c4454f01804e3c02772c16b1dc93c1e4fa80dd130134b61b28d2c9e0b153c2934f03804a008c4ac4b8b846a2e2a780c02b10d53bfe031856298f335bc63c8e349db7398c1498eda9dfb3bf40138023133d3bf645e802b10e53bee06180569df30ebc1d689be9dbb0c9476e4ef780c215c277acdf718c63792779cb5501be3baa778ca2d00522522777c1530b4e178265ac039196a0c52776c3d104a6166a775caa7005225ea774c36f03e23162773c03d13a536a60168da89dcb0f440884ee3805a00ac4aa4ee1805a00ac4b34edf807a0dbc0f7816b0b0d3b7605c805a9db717540e24ed98baa35d276bccab01493b5601f85709da700e403485709da329b41498b609bcb093c6f24d899b12176a767cc971b253b3614b8cd09d97030402b4ec580723b12764c0c101253b1e4b080dd13bd3b1603485629d870a4c0e24ec181ba2512756cead12cd3afe06e89509c0318143128e009d7b06b46374ebb93ee03744c14eb981ba261a75bc3cb062d3ad655781af15253ace50f80dd137125964b289e09d630ebc40a496581ba2592757c03306560c52756c0dd13c5050e30e8c6b0b2a050c0884cff84a633fa755c5e30cd116462b185910c4a0e6a172c03d05c93aa61d98c128c430ff40388620825f04bc02b4c7d803e00a440b40b3801e02ca411c06f1045315e1e6803d06310b961e68c7d1c6902ce0608c5701660b940b94d6f879a35ba04bc0930842025a753c2bf03bd3a9606a8ea3879a00f463f4e63807a398a3e7c27f02011ec60b181008f5f31a41cc47a786c61e960b180988f331e943d38799027a1ec23d3c1470f4d1e963d287cf026e1eba750c0d704453a7e14982229d3b153c2904e9b874a10441d44e9782c6040a487ce9711b608b448741d983b6076417c4e99819a088a74bc22f046a2352639c3fd052631ca74ac3fd068138d606a8e349d270dcc1a6841306913a460f68dea9c03309470083189d1f0a646134e8d882210641a54df7845e37da745c3291afd392618c8e010739386e7248e1a98bb0ff40388c5c9d130f7c1904e8780de0a4c6d88c609d0b089428d82430a8213e2741c29707fe31ca711c0d5007a0f3472a8e228c43))) (q (ReplayFast.packedGroup 6 0x3e3456f8c9b80ee3a4a63cc449112131ae010802d105f11244174beb85fa332a5f4c5d9005a3eba5f3c1eb19812f961498b4b83d637ea599c2bb0539291e29a85208bb317647d0490788922d2a470c449120d1f662248b328bb3036c6da44eb82aa17620a5c37319d105161498c90828700f41e680db049e13ac0a1814b028a3622275c24f007a0f3406d856b1cae13ac71f47af85f600622fec07108f117d601d8f488bb3089c081459186e6036c1cd8d5d07ea0f1464d834c8b1f008441b458180f23c9a27dc2fd1a0d0f2629a8484878f09446c1400d889200346b741e788922db20acc4571f0d00360068f2a81ef00dc470408b8a6a120a02cc4bb19cd00367608159075e115c006844915a200ac0638fa1007e188456f400d88ae112454e829300de11242278fb308ae05641d7802b018e003c01f8e5315ee16442b8800d1b2e18942fe8229045617542c0858f07920f1c31b8c3b1c460fd40f381e9069639941a788910622055c045832506560c9c07b80b90bea048402c87d8860f115c7d7415988ae056463541bf89763e5a0acc1bf02b2294a0dfc44902b2291c27d80c7049e0c1c0eb85c70bc206fc61145978ca2366227dcc7902b3031c123815883af176401e83cd03ae365a275c597028e04420a1c03d079a050c612415982b23b04063844f08a6112427d87af07562fac1e78be917ca2d8c25d82530a6a13aa3d7cec102b2112427d8b63018e2fac14987ae89f7005c00a8e0716662f9c6188b6289d7137426c822709f6088467e84ea892307b40cf84650921388e0bc8e229d0706946374e2382f603da6b7c4571469042e0bb817b02150566224845702b228d228bc5590ab6145a676c3fb06d23a8a183c6030c4635bc1838e3498f33b042248a7282b3056422b8fa4848f091c2ecc30f061231e2123c06f1c46075e18385fe82b3031c7d9824703ae112475d8453089e115c1d7815883af0a6403783ff018e0e4c08283cd007a038c6a980e50c3e18942d18c350cc6395477f81511876327428c802d03f60acc2f485b10bb2113c0eb4247818e115c1238c6b075e3a0c1188cec848f091c7d94ced889e0562294c66d0a65092e294856a848f01bc14b83ff018e0e4c08283cd007a038c6128ced1cae039430f82470496009c2d18c350cc6054461d8c9d0a3207ec31a4eff804e3bfa7d9c4571d823ebe2248ad09a1b0eac294cc5f0cca088c294851899af009c4464c9d80de34320acc06f07fe356414c861f193a168c61a8c7702a237e40e2815903f614cc66b81d697bb0ffc5ee4ec187263b027c8c5c71bc53d9629a84809ebf114c22b8ab49c3f114c52b4c4987fa31222abc5350a46387c17885568baf150c2eb4f3988922732795c44908ae2aba763c1e51bf1294e2248a529d83115c0cd8eb988922aba755ceab0a35339e29a8fae968336c42e8496588922d022fdcc3115dd066e22b819b0fa50cf62248f1283373e8419e819b08ae3ea460b84491a9232920cdc9651f420cf40cd4321820a038a0cdc4570336305c2298ce7064217846d54321875e188c1908d590bf5339e1288f8c833700ac0638a3d03362b9c7c88f391c4223fa0cdc29300de0ebc01580c707fa3e3431086370336339a4b2c45712c9397e13b825c9b6b01bc1498e3e92cb3e8419e89651ebd31ae2248ec692cb116c4b2803b049e3ae41e78c171b6a30c4063800f15c63cac14983751cbe31aa6dac3cf1b693ae675c8a3c92cb3b047b28d4912c93ec601088349ebf3e8419e8f5f049e3ec41e78fb319ea114c7c685fb049e00ec063800f1d263ce46188f2b91f60a4c7954fb39f420cf47d88f5f079e093c063800f08a628ec7d18a3f144a33dc51c8e9314613ec67af824f001e28f46188f8d16163a4c5734f5f9d823d941498dab04a217747c68c351882309c7af4faf9d1a13727d6c61d1ab93eae22b8fa988922bf27d3c1ef1bf13e962248afe8bf72ba47d18ae486430ebc015800f0bf6188c1904fa3802e00546704fa188ae3e7e2248a9c9f3b14842928f9b85ba0a727ccc03700d2319e2b78c66999f333c63b4b4788922d1a7cbc53509b93e561288c669c4300dc71041bf837e08927c9c5e31b553e461d7802b001e18942fe83218c6e35741fa83c506960c841a7832506212cde2248b369f1f11245234c6998d217427c6c3fd0526198468a8c6a9f13114c57dc44915f53e0622488f89eff112456f4f7b8892114c5ff4f2980e201a44924f1782d6054a770c45715b90cf619e8e9588ae1f4e2248aea8cfb115c519433d9976117400b80151dc20c3c186833d199619f4007829304823ab420984110fa519f622484571d7d0cf665d8ee1061a11242298457067a19f26cdc3fd1b363a5219ec45d1ee23c5c5728b11153a093c19e4f1788ba3dc400b80151cda2a741278c3115c60cf45864c198892114c2278c189dc3112422b8cbb0cfa031c03782931c7e2a7275fc44f15ed3ab61ae834a9c7f00ec1278e3e9be707bc0e34cbb88ae305e2248a3498130d4c0e78c4c944b00ec1278a2497f301cc14a8e3e94ef112453b448d891a146a512c2951e5124ae2248a888cfb19f4016802b1be619f422e8017002a110c25c892b01ba114c770492b944a19f400a845d002e110c25f892a944b19f4015801508ba005c22184b91f0124ae01580270006113c063830f08a6) (q (ReplayFast.packedGroup 6 0x44c3bf80b10dc60e5404e88e881fb110400a8e05053a39747f340bd8d8a1b2c35486810d5a1b1c7ee83910a5a19cc2bc864d0956081c243848b0d6a1af419b837f0082026c05e40ad8832106c07e807d015a078415f817b8902085c0ee40fd88ea10440bd841d083610640088e8d165203f424284c50782135c6ab82bf05de098c13e827f04ea0aac36286cb0d261aa436486b11fba0fcc29686710aee167c71d850309c2139c23386c30d6a0f9419b81050082049a155c4c50bde13943c8855d053a1cec379878902f2337c3a78fe719a6290c15582cb02be069c2bd44e5898a0adc29986710cea15dc2d9815f053a337c7f387370f0e38ec27084e50aa61e2a7f3ca451fc7115c75145ef802a004435186a5056e14cc33a85b302be04f414e869a88eb107420c846908ea041e7b681e081fb08fc07e80e5082205ec20e841b0832004474680151652121415f8cc90bde0bbc131828104ea3f8c68081070d461a942f485b30cea17dc2868513053e1a6a680c7870f2217a42d986750bee1434289829f0e99041e22083f3020e1bcc680829d0a4934063c4829f0e9e334c52182ab03563402083c2b70bd234042d785b30b3e19d409285f7020a143414f81731fca1cdc08386e09fcb14342898cd3148606ac3754fe38d8a1b2c34986a90d923f747f186710a620ab414e86b29fc70fcc2cf81290082012c19b86b49fbb1434289829f0d65126e24d81f69653107420c8b291edb004404a8f6d01312ca6208817b00223a341d58fdc82f7110400a86071e9208fa056c17b083a1aac20c86fd01021a1423a84110e0a106c242801101323f8c1a9833b16521bfc05686f503d6246405586cf026e29927f1c0111d1a106c20c848508ea05ec37e8fdf08ae2e9223ac17b0836106437e84750e153f562288abc82f7004420e84190132104420d8e8d075605ec11f83bd1faa074c0e88fdb889e222a7eac485002202641138fd50d723f6c7f0c1cf1fbf2b0c1a98ae09fab08fc0728485002202641598fd51fba02243af81cf15da2b841fe83fb1e7605727eec2271fb7230c46288a918e6220a7eac7650112224c231c455119505ee20d8419090a004420e809908223a341d58227098a0eec7ea817b054a0ae466f84631fb61d943c4874f011204f44414fdb8a6619d42d98fcd01123f4e3af8fd1839e334a231c6c504ab334c126c4571d1105ee7ea84d70782131420d8419090a107411d826304fa09fc13a84630d961b2435486930d62156c15a8533040205ec33886771ad615dc71d8255049a2c72231c3c1047609f47ea8e730776135c262841b08321214008841d0132104474683ab044e0acc7ed85330cea16cc7e680890ebe1d8c7e886ed08c63f4a7edc76501123f6645b845711253f561e08e73083610642428fd50eca11cc7ebc4b70f1d3f5620c841b078239cc242847b08e23f4e25b87609fa308ec177826304fe1a7c1f986570a1a144c14f873e9f9f1b2c23d86b89f9b230c46288a918e6057a7e5c013002232c2657c0371b2205ac6574fc98076068c64b81109d0f0db4743834282370374095811a9807300c1178ae09e0b12fc7824fc78a7a13727e2ca81052a29427e1c03703d6161a7e0cc871d0137b66c98ded1b2139a603c8e689f7f07b461c4fbd8ae23eee2f08dc89f730a5461c4fb789860e8a7dac3691a953ece12b8c6e9c6f01e471b4c398ae230e26e3c03502d6371a042c0850ae13e5e1498ede9f1b073c0e141c1852607027bbc36d18913cd6065802b0ac536666cc8c909d3b07ac6c3433f86d20cfa738cdb1044531361a78c4c9b3330b46c14c4f989e070a68bc0d11e692f8e25f8e9c97bb03546cc4bd583d63a0253ac0d30be929c600180011b0129be3118c4b018e345c1ce450b9ce2142a400c299052a28aa3fec2e1023a05c23e2c2b305561f123fdc11d02e51f863f08a6f17ba2f523f0c7e117c6100453847e187fa0fec53a469d80ee006234dc69b0d3a00623efc21503b90b1616281dc8dab1b4c36a8018829f0ff40a747dd8fba1fec3ef83b310011f763f087dd07621ff23f0c3ad075e1f8272fc2e11cbd3bde01b8ef69eeb01dc7234f498776388a682c2791a0907fe32681ed03fd1e9603b835f0f490b5e13a82d684c30a4c1308ec29e8703642b8419f83da067a793c4111ca13c5e14985d50bc23b0c6bbc18d044519463288c2b186e00fc1e582511aee36da781cdab00de36c277fc3b11ee93b0603480d11e2d3a267448ea39d460ff41ff8bac9d472ee42008ba09d1329b453083fb14bd334e5228a3f14660fec5184a4599a610041ff8adc9487290c5a28a4508022cd2521ce8907fe0fec5214e899eee292a743c6091a6b18fc69a4e57946e14ac51d4dbf9b7e2c9459683b112dd36fe72b8dbf12e5395e1d983af168539260b980b08bd70a9c13485ea9c4712f41d34dd9865a37621a0c06706a60d026fdc1630849366e14385089b330ffc79a4d9782d202926c4c07710f5075e06a81d69adf117457e4d5d8c0a18947244d0789863d0a67ec0d71d0d17f606b85fc8b23116c2c84ce981b2366a65ec0d9197931160368c448413157c1044ce785fa32da2efc0d70bbd18f62ad863c9997009c78145d988ba3a22247c55f0ab2123a123c5d901b6091a5f4c2fb187d17665f485d9005a009c63c8449153a093c6188ca515f2) (ReplayFast.packedGroup 6 0x8f415c83f50882011c29282f505da0124098817d02721c043bb8743027a144c138413984fe141c11e82b90882011c1fa8525015a00541d3804902721c2c3a7813d1f8a09c41ca85150efe13bc3c9413984fe141c11e82b90882011c1fa8525015a00541d382f505da08fc0248011087a081437c8267027604dc09c86d502e605d40958115022606d427c872f0dd615547348cd3148606040ca81991871099e138850f1cae1d4405e84ef0a561d141ca8a7c840b1334103417d802a0fd42208525074e040435586cb0d7e1acc2898271028e1a9c0b9812b022a06d436186a9072a2d1457a81ab10b504c600a80ad047e040413f823d01ca011c098817d0d921b2c26386be82fb02b402382b902f611041fa8525002a0e9c15282f5009205e409e85bb0b6605f438587910eee157413885150f263f141ca877f09ee1cec13382cb05d608147eb4271951a074451f417d8a262a3451f81d10e02131c384417b8e9e1d34263874282630054056823f020209fc11e82b907ea11040238525084a0a9417a82ed009204c41af817d040e1be43a7874d0e86156c1f782370ea2143c0bd423780220fd41a6855506ee125c06181750e961a24369839100fe1972103c13d151e0a5452b417d88820fd429286ab0d961acc289817b98422c440ea88ce826300541fa84410a4a0e9c0808cd31486041c07e86ab0d961acc28981d1184103f60728015002204dc09e86d502e604ac08a8113036a03f2083ca7b14fe0fec54740fd8e9e1d343a187450e5e1bac1ca8267035a189a05ec1d11515011e05680150586108c023823f0f9e08f2048c6bf06021ae2023c441015a005420a83a7083e14dc02482c30846131426a853d008e08ec0728101012200441a582548177073c0e8888281231c143c387710ebe1b1415983ef011205e40b085af0b6615dc31483b906021d5405d829f01221d1a05dc55d05920bc402a86f1040209c4175405580aa06d2048c2f903f2024413886f100aa06e2048c55d05d613fc16584e104ba1cda023c01101320d2c2208015074e0bbc17b826304fa09fc13a8237053e011c38286a30ee21d7c36280ed011221bc438835110d9011e008809919a6290c02386ab0d921aa434986b10d66157410081ab035a0b2c154850104ae09ca023ce89008e03140208091017602f43b1869f0f8a1cfc09e85ac817b02241a983570d2e03b44d540bb8e0202243ad4091812202ec3a1813d089e220a05dc015002203b41d7869b027a2202023ca4319a6015c02386850d161a3433f8683056602240d58638808f3a245218cd3013e024405d87430d421bbc09e8047100502ee07683af0d2a06ac404409f80fe020437e409190de21cc200886880930244024841f084614f40834091857e02b400a823f19920bdc13f87b103b9012615f80ad08821364140823b01760fd40248dfb022d012615f80491d4e016e1b181dc809302440bc817b015a0afc22084d9050208ec00a8421020202ec07284c501fa10f417881f9042a082c10980bd06c60d7c0be831b040e016c09885090bb201243bb878f013e157c1c8837b05561284277877e809317a42d885b30af219d4720850d0a260a7c375874b0e7a0e4402480be86371a442f485b30cea39042868513053e1a22103c0ad01fa0afc22084d9050208ec07280bb02f6024410a820b042602f41b1817d06be07e41788179002a0fd41d384c5040e17a42d885b30af219d4720850d0a260a7c3a583911fca02fa103c0ad098a1ddc3c7855f07220aac3bf831b013f1c643c7843d09461db462a809f0916114447d417d82f2131421e863d0eee1e3c34887190abe0e44155877f02fa0c6c251876d18aa027c245893482fb1bcc348878f0eae016c024846510b902f6109820b042a05e426281e108d218f43bb878f0d221bcc2af839105561dfc05e831b0eae016c0248465101502f638c86910f1e004421e84a30eda02d404f848b10cd02460bd842101760fd426282bf012211a41b1835d199a1f7c0ee82f103f2082c05e4091884205ec36386cb0ab602b435f82bf08821364140823b002a040405d83f501ca13140f08ea701220bc410582130d023f7435686a902fa0e4415586c3040e1ad435686810882142418d84f309de1af462a86b10a42027c0ca8908840f1aa434086c7064a0124232805b107634140ca86b082f7085c23f8ea6817702ec0bd842108261b120bdc2bf088202b426c82810476039426280fd002a004408b81631eda025408086bf0d7211a40bd82070d6902ee15f8441015a1364140823b01ca131407e80150022055408080bb0f121ddc2098765022e3db404a846902f61d5c103c3ed060218bc1dc86290c2905ee0288336822f05ec0f040bb82aa03f431e85e908d216c40f08ea70af23db417882150416085c209868f0e2e1e1405d809b013a05d437040fd857e01f466681e10fbe077423482f103f20bdc1058217047a131429e84810842104c1ae80bd01fa1e143c4868f0e2e0adc1c885330ce60a743268e5d0956121c24485550f1503f615f807d199a1f7c0f0846903ba0bc40fc820b042e0bdc11e84c50a7a1204210841306ba02f40568e73002a04042208e0501ca03f40dd86f30eee1c6408b873b032a081a155c427072a0fa41db85f0840f110400a8e05053a397452141178e321a440088e7b022e)))) (q (q (ReplayFast.packedGroup 6 0x4e605d887a81fb05bc041409f817a04e439f80550d72089c056804700a2131400880490132121421283f501fa11dc04181350db238cc0b7809f0d1602a40de871282df0a4c45441398092011c242801100aa0264056842508f604e42058fe11fb104e602884c5056a11ec29986750b66089c056804700aa00440248099090a10941fa80bd01fa150408981390d661d0c0448161115203a4755822282730a6404140fd856a110429180fd02d204e423d85330cea16cc089816f0d9a1d44044809c82df11ec15a85110d661d0c044816102be22a4074822300de3bba089c113119a022435941398e7e1da4288811303a6099a089c09d039e2c1a07ec0fd0d721cfc3b486d90a2204d413840fd856a11ec04185330cd619d433c85b70b6603f436686a70d6610d416785111bfe15245a78d49171903f6044809d02c222a445088cd0e861d4436980f101d236d421a82d51f0a05ba05ec241057201240238485015a01542128051098a143428f829d05e20b6c16c80bd0e161aac38686cf0dea390433586791bfe121c24484b30e0d02f615c8047015a0154212829d05b20bc41648cc50816143400a844100a21364140823b020201242428011013202f40e98fe10d721d94398871302f20acc2fb809f0ab607ec33b868b1ad60314132804f0dd902f615c8047015a0154212829d05b60bc4164851f0a1a110402884d9050208ec0728049090a004404c84c51fb23f3c15981610b5616cc33c8675017a39043b240bd88e611ec3c787930dc612cc21a84870a9501562208047015a014426c828100920b0421084170476058c02a8091853a090416e852080ab00441a584850882149402a87470df21cfc14f80831fc2230c20088cc80ab110400a83a7090a015438581130179015624280110696110400a83a700aa02f40488fe11fa50156008834b088200541d382550e0901460238049015a110400a8011047e039402882c10842105c0b180fb047a12141d3834b05de098c140827d053a149402a870b0e0a1a5c38086f90e121b9c5218cd30a260fc415684c7035a195a02ac4410a4a00441a58015074e03f405e811300aa02443388fe10b3e1d6c3af869f0dda290c66983f1035604a2089c01106961d943c48fe103aa334a05ec0110696027413380bd0f12114466940bd88f602f207ec73f053e05ec7f088ca80ab00441a582a900aa02447f08531017b144c3af409180220d2c0ea847b19a61d7a02ac2a9013a0814295826680a308fc0238049015a110400a8011020209fc11e82f50572014429285230826026424280550e161ddc3b2874f012211cc3c784b3093206f438c405580220124056823f002a040413f823d0572110402380510a4a104c04c8055054a0bd417680e5017a19d42d985e902ba027c08980890e7e1a2c09a80c501fa1b62089c6f90d0a04d406286cf01fb04ac0b940bd8092011c056823f002a040413f823d05721104028852508261214291850d00aa0bd42fb8e4101fa1bf4380846f098e1c1c38480bd096503f623d84710eb61d8426384b30ec602f62a7850680a301540bc80fd015a08fc00a810104fe08f415c82a505ea0bb407280470092110400880511c0a104c3c487050ee21d1c2ad811300fa0d8c04981610b6a04e437081351f8a09c472b80bd075a14ac5324139887a05cc0ba80ab02560454191876b0ef60cd41f587548227156c07281390d1e01fc1018d1f0b6619d4102825b026a1b840b9812b022606d439b86f10596099431a425b90fe0eb4440413982f20394062812b009e096c0b986f10e6e1b8410082cb04ca04d417585b302b90146056823f002a040413f823d0572011c02480110132014409c829f03a609cc133429f8e9e11ec39f427383a20a54444426783a2226a102c52f052a22aa09cc0510092011c24280ad047e0054080827f047a0bd437e870b08de04c625b870681871bf4040835706aa1a140618e371fa901460248047090a004404c8055015a08fc00a810104fe08f415c82f502621bf438086f9013a020434280c500a21bec1808bc9052a2d62098c049008e12140088099015a015411f8015020209fc11e82b905ea0bb4098873f0e86022446588b7115222840bd83ad0a0e231470a825b10f2093c3974131813a01fc044868b018a020c095813502e61b6204ec8cd052a22a202ac0fd015a08fc00a810104fe08f415c82a505ea0bb4023804900221aac36286cb0d7e1acc209855b0132121435c8fcf0122015404140918812102c7f088cb116e0eb44624083817628da02ac6b9002a040404180910d6a01547f088cd052e22a2041cbc9052e2d6202ac3390d720154354820102621a9c0bb82cd013a04ac028825b0d021ac41c5808304ca0d6430b8560813b1a9c06283350d02390c04181f510ca0274356413182e605d40958e39066903f6056823f002a040413f823d05720a9417a82ed008e0124220801107ea0e9c292813108d21e9c7568cd31d1203f435586cb0d7e1acc102855b0a26051c29886a70cee05cc0958113036a031435886a90d020b2c68440fd888202b400a83f5074e09fc11e82b9008e14940088ead1486334c024823f0f4e11a417a82ed01ca04e40be86f9040a39e407e4205820e0eb40e7888082fb04f410383ad1f8904e63bb87430b76144c79d4131802a02b411f810104fe) (q (ReplayFast.packedGroup 6 0x25b2040c455010202b405e84190822030c11684571629030e02384410e5a1abc39382b70a6619d42d9815f00fa073c37b81170576149438e8513149502f6023844109ba2922056c08101ca011c22080ad045a0a4c357871d02ae090405e84dd0e462d344518363084a10246df40bd8482110400884190822148416e829d0576026424288a0815b0394023844100221fdc58f8b1d0fea137426d83bb1d1a10642088b19162e121424083fd042e1b143c48727055e055c11980eb0a662274351866b0cee025473e8e0d050e179408280c103b20b246b5825903fa1cdc73a87168157110400a84dd020625e2028c0d705261154028801107563a3420c8485039202a44bc8971077625cc76183fd0ad102a620880111d1a11541e083bd165a2d0c59d83fd0d8a1e24604863c81031154040845712dd0206023801502060f0422b8b2c80a3011c00a8977169a0f0408140498576045a023c441008e01440408413017a012204fc6f303761aa203fc0db044501567cf8a94809303a403f82990102104c05680c301d201fc289877100aa1b140248015013e11047028051098a3f14054846903760ebc0e78a2c815301f4055407f81d201540408413013e090402480c30246031403e80150882381402380ad00a213643a386b300fe1a240548fd106ba02ae0e9808281531d1c03e8015002210f420083ff02ae04dc36a8e331cfe0ba405480ab09de13c40b98555069a128c3fd89a70256382a062c6cd0f161d4409e85130189048e06180810826090407485110a1e1d1a074c09f0092005404084130482110470280c501d21d1c0e981cf19a60d7458340e9839e0a4c55c40c38092015404084130482027c02386cb0e9e1e2409e80c30f261454062c1cf147d030e02380ad0eee02042098789002a015412084411c0a1d3c365813d1f8a0e543bf809f009201fc348807d00a2136414084ef09ee154c73f83e505da0bc408c823b02560312024c01500aa02042098241013e11047028047015a014426c80490d961ddc3a78789056604f40af8fc5018616ac1fb83950a2a16dc3bf879309de0f942a98e7f020a0b240b686e2809302042098241015a03a402487430ee204f428980c281d3005402a80810826090404f84411c0a1acc3628513018603f41b1835f19a60a4c0e88b8c8187020404f827106c62212024c09f056a02042098441008e02b402884d90502030c074804904760bb409185130a221b843c582cd026a154c0af84ef09e216ac3bd87370b6e10c4084816c8247110402380ad00a2136414080c301d2012411d82ed013e0ad4040841304821d1c369850f085604dc3a8815f0aa616ac27084ef09e218ac3a2872f072a04241f483d48093005402a80810826090404f84411c0a011c056805109b20a04262804901ca08e431e846908e2048c3a386d3026e04e43d281d119a5048e00885130a221e14370878b026a04e4049821b05f20b9c0de871681d3030c00880810826027c2208047015a014426c8281098a03a407282390c7a11a423881250a2614443c281230f1504960088081082609042208047015a014426c82810e8e1d2c2878751024738cc17482f90aaa084410d8497016903a6061809f056a004400a80550102104c12084411c0a011c056805109b20a0426280491ce608ec176817502e60414074812306be04ec0da81250b3a32840b0412582de144c35181250de105be00a80110e8e1a6c3758fe50c61048e15a8015002205bc2d785b30246167c33a80410a6606d4234813905321a6c375812581da0fc4137812482df0054008816182be058414c80ed0d35048e15a8015002216bc2d9859f0cea14cc234813905321a6c07683f1024503a602a8441008e02b402884d9050208ec176817302ea027c15a84c5009204cc08a813b01d2057c09c85b308d2327a074c441008e02b402884d9050208ec1768e730186027c15a855b002a020420982411c0a0a643a387450a1e10041ff83e90ea208dc46040c3813e0ad42ad801500aa020420982410882381402380ad00a2136414084c50092390433586710cea19b4315862d0c5216cc0af816101ca03c407680e904760bb406187470d4604d409986e102ea03f409dc0111d91030e0bc8015002204ec09e81370d361b5473e8115020a1d14213839507d215cc1e98403168a0ed41b383271cc1027e040841308820054702805500a213140238049015a1c2c35587050e020adc061809f04821be409e85130263057c31d8e408187011c04084130882014405ece5d0a420ae47cd409f844e027c12086f8813f1c14355813d0a26390452d8a4b150228fc3358675051a0e541cb8065004a16dc2d987030bea16ec4e880ed0d2e0454367842b02d9020602a8047009202b400884250132121405e809f0dfa1c2c35586f902620204342816f08de1c1c10d80c3096505be0b78203171a0a6452a4203852a0a4c546416f881605bc0fd829314ca0d4c53c41fb96b20d4c5b7416f86ae0d545a9829314bd04c60248047013e1c2c02a86ab056e02f437c86fd090a004404c8051098a03f42868e410cea16cc0af816102de03942378e73026103f607e88ad0526221207ec299052a21f204fc0bd0092011c242801100aa02640568425013e1b2c3b2874f011203f40ea840b02720a6413341d583a205ee4458351111d) (ReplayFast.packedGroup 6 0x1f408b40918092027404880ef08221b1420c80470d5e1b2c15880c30432110400a8011036e06e425b82ef04c609dc1428283008212147ee86b10d92136c07f8693022e14c426483f3012a030433881f5121e15dc2cf86ad1c1e049c0f58253163d03be3658219008e1abc22084dd0d7e384c68e86c90ce209b41f7859f036e06e414180410d2603bc09440c3843202f204ec0470d5e0124220801501221b2c04e848109061064702841306ba0d8c10984dd0d7e1b140ee84d10576149435981070a260a4c5c7409d808e1abc04880490156106404e82f5017b0bcc0db40ab8882005426e81030245027602386af01221b2c15886c70092005404e80ff02060f0414184110d8a02ac12086b30a262e341178c2081571ae41c486cb0882004428685250a4214c416e80ab0ce5027636386b90712011c35780910d960ac402484410022048c26284dd09b614cc20882850ce60274292852105ba02ae71382f901321aac10681cf0d5a07fc450409d882200447468241017a027a048c0470d5e005420d8103024a106c20f8015082a1b14008834b08820e9c1264049808e110400a80110092105420d841f074e0d2c08180510d5e1afc35486b90d8a04940bf82690d560b1c12086b314860a9c0d381ad012202ac363855f04120274340864d042a15840ef853d0fb902ae163847d042e077a04ec389095d024614680c280a302ac02882f105ea027414e80908273265c77c89b481231054023872708361c8c00a81030e3a04f4048409d882a011c393841b0e46107c00a810300220d2c22083a704821c74744813d013902ae02380150836040c0928241008e005420d81030156049629b85390247048c1168b8a8247261411789be8157106c20f8011082a0d2c2208015074e02ac29e80ad01d20a8406287430e8e041c4a483ad129903a64c6822f13850316150874708020ffc4d340ad845a08d40798b73171e295c20087708157027c11680f3171a295414c8742813f253c4d589c108020a843a340518836107c02380150206004420a834b08820e9c391872700a21c7409e80911d1202767e2817d075e14f44a740918a6e14e45458a650766253a028c04708361c8c00a8103088210541d3841f00220af412085370a72077c04c86f7039e21c446583b1118901260238051013e104404e80490e5a1abc37482b702f2069c0d481ad01220904023872d0ab6110428685210a620b7433986770c9a35ac0f4870f03ee121c24c84a90e51024617880ac8093027404f84110832004474680510092069c0d481ad02fe0204242870b0d561bf4382817901560b7404880ad85ea0a72055c4410a420902048c2b10ab60b74048848701561c1c24c84970dea1bfc0f581e908520e0c19d8d6b0c360dc2055c48705620e2425484ad0c9607a433686f50a66127411786ff06762dba048c4b303ee1c1c37a838903da3462040c441012101262208081009202ac048c2bb012102ae0088485013222a2024c07d039e0124373409d813e104402880470882149404e86e90de61aa437586f1027a144c52d8081845a08bc040409d8022104422085250832011c0d381a90156121404c809d02fe1c2c35586f90e0a03a409e8513045a296a04ec71d0dee073c04e40ab8352069c20880470156061c39686af0e3a0adc062828d015903a620884410a4a0a9c056822f05260a5454783c112a502b62208525018602b42ad80c50d8a144c29887f91b9903162ad81790bda19b465085f705320572056c6cb0f1205e409e85bb0fc615ea055c4190822069c0d480ad002211042928e8d008e02ac39686cb0e9e1e241168235027a293c52d820707f60eec52840ab8352069c2088419008e156c05e8179056e02ac38e8727027a144c2fb8a5b0cee0a346b540ab8ab606b40d481a7045a08d4299866b0ce619dc30c864d1ad607a406187470e7e1c440558e770416121c04d84a90e96126c3a0842907060cec1b840c3851e0a4452d40bd8022104474680470d5e1acc362822d046a144c5bb8a5b171e0ff41dd8b80815b1104292804705920bb408b807d015a02f42ad80c30d5e1acc36282b1045a08d428987f91b9a14ca061c55b008e05e415b85ed0cda328429985f702be08d414c871c817b011c39686cb0e9e1e24157822d02f204f43f1857b02bd02b62208525008e02b439686cb0e9e1e24157813d02b61fa414a87e2815b011c2ad86350d5e1acc36282b10a2614c433b8d6b0ff20a4c3f3409f88aa027a054ccc5053a1ccc16c81950e29027e0288047013e02a437486a901e61bba054c047002a040c0d381a9035a02a4056872d01e61dda056c179008e156c15b85330cd619dc3158d6b059207a4056822d019a092414687230e36087c07685db0d3230ac69182791c223484611872504ba1b44082843107d213841eb40ad888213745c340ab841607da054c1ad008e110426e86af045a2e1a04fc047002a040c22084dd00a226240408047088213740d689ba81031bcc354809f0c7a0a4c03e81cf0dd61b9c15d829d05e20772028c04701021ba437986a900a21bbc07984d10155014602380810dd21bcc15886a900223a3420c84110dda1bc422a85330cea16cc028822d163e2c5c1dd8b1516320d4c1fe815e80a3011c04086e90de60ac422a85330cea16cc20886f10d52027c02885bb0152))) (q (ReplayFast.packedGroup 6 0x1dcc0778701156a0054055810312ce0334047822904561fc43f78aa1160614cc240835d0cee104c702836315ca1dc403980ad0512027c32c81f9049235aa077c1c908e2120c58140ed88a62a9a062c0c5011e01242208015074e102412080bd0e9e13443a140c5808e005405581030882137404780c5099e1dda073c2311561031602480be8157110402384dd011e012400a80110842105c1a583a7018a2afc5538ac7157a08c44ac80ab02ca222c516811705260ff4242875f1a563f7a062c441002a105c1d38421008e137402480e701da03bc05f875b0ee20d4c0628107820e225a062c011082e10841a580490882059c0624107811e01244358231111103be07380ed0882005420b83a7002210841a5804709ba01240558165022e12145768b03112628dc7ef8cbc81db004420b84210696110402384dd011e01245558ae515c208c4240848512ba085c05582c481cf110400a8417074e0044210834b008e1374047804901ce2aac5728add04620eb44ae875b01560d5c0bd40e78882005420b83a70842011c26e808f00920d443b2875f0eb61344578809d87fa28ea047c08f0092011c22080150022107c20a841b08460d2c39383a70e46040c05f853719a5023e024804708820054008808f09ba1c8c04e8421082e0d2c39383a7017e0594062cf9d19a50276023808f0e46110426e8049002a040c04e8241018a102405f40c5811e011c00a81030e46110426e8049074e02fa061c96303a621aa04ec047002a023c081872308821374024871d013a02fc20480bd900202f205fce5b157e2bc41d9895e817b2ae41498a3e813b011c38e86af0e5a012422087270a4a04f42898a3e811f0124023844108221074047871d013a14941498295147d023e023841908221cb404780810909023e023841d0d5e106439080490022023c37b809908f60224449408f8022078415d808e815b11042928cd28157011c00a8e96813b1c74357872d08821c9c292813d0a26296a048c4010121014e008842301320254163805281230a643a3404988a20122047c09500a708540ef404f808e11047e34049808e110400a80110092055420e8421082e108c26e83a70696013c2408485042e0724162807d02c6023c02987230e4e024404e80ab075e26bc1fe895081572ea41fe8a68813b2df44db8a7f019a0982048c0490842011c0aa841d082e108c22084dd009e12140e48481042e0b1403e8163011e014c3908687071600541d387231b7e1cb4263872b1c261ba40d381ab035a02fc2c5861306b60eb41d989b280a700441a58441002a0e9c0298235045e26044bd897f128e0ff41d6877080a700441a58441002a0e9c048809d00a62df411689b680a70ff4029409d92a208b452b4091935e08b45b940538f121dc43af868f056214cc1c586730c2e0d641ad8073075e26244a880db1d860a4c028c5d50b4e0542027c0490842004420b834b0882107400a83a7008e108c26e804f0246058c0f080ef045e300c60988cb1516073c1fe8704809f01242108011082e0d2c220841d002a0e9c023842309ba1c8c393804f00a204e477c8ea880a30124023816303c21bdc0e78fd8809f2ec45d283fd14c901260238015002201240488051013a02ac05e81030e46013c10981e103be0bcc15d81b5015a104c390809501d2014c34c871f01da0c044cb404f808e027402780bd815602440288047013a1cb40088419082202b404086f70132073c23180111d1a0eac15b84c5077614cc33a85b31f9902b6393872d08821c74292813d0a262a32055c09100a201240238441015610642088481090a086404080ad09b60a140db40ad808e027404880510156104439384410e3a149422a820681570244028809d009202b410980ab017a0772055c0470e46110426e872d00fa0d8c0748e13015502b6023809d009f1c8c220809100a2137439680490dee013c70981cf01571a6439580ed098e18f2027c047013a012400a81031baa1c7c1418133009e1a1c1c780410e461104048805109ba1cb415b86f71c26073c0e5872b017e131c294858a813f0aec0ee409d8122014402480470882027404f848109061064209836306ba084c0ee84dd0576031429280ac813f005402380c301fe024402880490882004405581231d1a106420884db050a041c04c80950392084c0ef81b50576030466f809f005208b40738b1d1db22432083c0ef045a041a061c09d01220144024804708820044061812509ba0f047468419090203a4083c9971356041c43841258186027404880510092011c00880c501563a3420c80e901de08bc6018bc51196041e0e783531c9503a6141801101320254109804f036903160238441002a120424184191c0a104c1b1835d0426077408182bb0a4a03a415080c50e9e1d0c3a384d1020d030e04e822d018503be45481cf03f6392a061c0490506024402881b70426120c22b8b58813b012410c809d050606da04ec049043206dc048809d00a21a94075826b002a011c07f8049088209dc142873b0f22136c1f98455131225e412782511a16168427f409d809208640488051008e110400a81b7096e0bbc17982850506136c07f80c301de1324268877508321044242809d1a0103be31e81bb131201f40e7829303ba0a7437c40c3846a03ac07986a10832104424285ef013b) (q (ReplayFast.packedGroup 6 0x311a12cc06f01b600fc7a18f16842f01ac5f341bf8812367a040c08113c9045e5518457165d03ee50f844b13c1016e25d825901f6016c10b8117092a0ab208bc25900b606fc15f84bb0a6a1364140821705f20ae416e829d04c2045a15cc53509760b0214ec2e705b2148a130c4a508b2142208bc259022e016a0dcc0d704c1016e29a8481037e096415f81b900b509ae489800d124906e629a84811cba0a7412c40fb837e096415f84bb0a6a1364140843b05f60ccc13580fb078a06e414ec2f1166506e614084bb05f206e416e84f90a1109ae292852308261424240854f022f085c25a40fb84b203ec16d8b3281f712ec29a81bf09b2096407d82811aad03ee25d8535037e136412c82ff002e0bec21d82bf08d21314286829d198a0bc416e81dd00fa03ec2108101057213e46cd40fb81ca0bfc00b82fb058a0b0c0bb83e3023203ec13582bd0ef21e543b38559086a045a15ec63d0d820af435d42c58dba1b9436d86d7057b0fb418082bc85871b7c3ae87810ede1d4c3c18177086a156c08b42c18a46154425a42b9882608e427783e084b30f242098535090612ec26c81bf050208e472882b905ba0be42588258857b0ee4678852c857727c422489f6856f115c4fe42b5982211245db42b3959e0ac62258bde855f27742258a1c855b011c221425984b212d2155c269109206b441c42a783e232ba152ceab1b910a8603c8e92853f05f40f78d350b9d0a6e26083a885230ffc6678d58851b327414c8050850f00cc19583691ba50a164f7844913d10a0e7718da3152909fe005800903da30f40cf427d80ea0304724427983d635d401b8c9884eb09440d0427380d63d12138c2ff098232a2137c3cb18fd09b600f8d7284d71adc31e875884d320a456081af1529045e1c3811684cf2e5c2258aba84c703447a9425b91e206ac407425985e20a7212acafb158d09362ac82cf0f5a17aa11eceb9154d08ee5ce803f165d078e29f81e309bd08e625d8a46846f10441a2423581aa33b2119c0791c3508ae0318c8e82f304ac08c414f82f205dc0a7422987960e6210dc0050006093c23c421587be052a109c29319290846186830f19d1081e0028003040b0a546d6420384ae3f220ffc02b0042112440c41fd819603444a041fb9a6607de0368e2883bf094c06b83cf1b1630920edc169078a047a0ecc0791a1d07561ec8e9a839710441d241bd8bce0a6a0ddc0771e5d06e615c82d6836f01dc70d41b588922d220bec06b1be505ee1b58e0282eb0bf47ba417386de05be6a08e0282cf07b46ed416584ea0974176823c82c7153c24f416184863a0a0afc15f14360f6c5ed415f87b20f74507415d997e24520adc40d074d04f61748172820f10bc083413b8ab60b346e7413985ce154a099c2f10aa504c61288d708253112c53941279f963a4a092cde100e6316a091c4bd077e18ca08bc3ed06023362089c295173d02ee05d887b03a628da083c4e90a91040e1b480ef83da3252076c0731b0103ae06c8cea81d3035c0658956818b00840138804817b33fc6e440ad8a3634a40e340ab88b6338a054c3fb01b60a546ce839b0c3e30d4331848d038d027e0768ab4813b3ad40d581b11635026641e883f06522102048ce31065a0cbc5a8408f964e112c54a4083851a10d4149829502da15f42a4408188aa289a029c9e50896288a027c1cf004a322c6ed40498ffa05d2023c0110092011c20c841b083a3a3402780530132121404180810eca1c2c044817b1125020e023841b0832013c02984850022107404c8e8d00921ae43558fcf1fbe224a040c0910102011c20d8419009e014c242808f0092020c2678b028123011c1e08081083610640278053090a01240418963008e106c20c804f00a61214024808102ae28da041c04f00a600440238e8d083201240e986fd06ae0d5455e4081808e106c20c804f00a61214008841d013201247ed8892809f011c208804f0102020c0488015008e10447a483bd00223a340478049155625741188ae4810700540238411009e3d241de8441083614940478049157225ac1188b10810300540238411009e3d241de808f009228ac51d82311289014e023841b08220202027c011008e3a3420d84110092110429280ad017a1d1a023c049008e110400a8011013a107c20a842306960e9c081804f017e1dc4041870119a614e402981e08107027420f8049008e00542118103088210541d3804f017e1d6c35f80110392022404c8106809f110400a809d082a0e9c008841f0696108c0248537009e014c12081e119a61b143af87050e8e02240ea80830532044a04ec049008e110400a84dd0156040c04e80bf011e011c00a80ab0206110426e8049018a259c04e80f3074e102412080bd0d65027604780490882011c26e80c5156a0054055810312ce08ac3bb86bf013e027458181d308f6225c3ad84131c0a0d7c3b88af115ca0fec1fe8130813b027c0e48047002a110426e8049018a12142098e0506ba1dc4578809d15c9027e04f808f008e005405581030882137402480c512ce1afc07586a10eee2ad41158aa10e0203bc581853308fe19d42d980a9112e055c51d40a98d7e01f40ed80e902be1bbc14980a90e8503be023844109ba012406280ee813f011c22084dd0092031404f80ef889e2b1a04fc0490882011c26e80c50eee) (ReplayFast.packedGroup 6 0x53412087b90f76131c3db4101941a07844e4406188260184042839306e60d24008814b06ae0f92030c3f50156021405d837308b60a840a583c500c204840618139184a2484506861d02d600d42ca810c8187119c534406187ea02ac0428393017611ec1b9845b05420f1420b84110202030c1ce8c7100c204e445e899f1dfa07e2030c8e710fe252403089c9006a239a0fcc13902ae24841d28a0c83eb112c4eb41d381b603544e340ab99760dcc22d80bb010a052c1e280ab03a607861ff813883a7009c22488c88273036414c8d531a7a187c2a08c351d8e1292055c08501760a8422b844913be2bfc47c829917b9021604280ab1d2904de05d837308b6128c09c8cda8157101c0554127912e111c44840ab86e60d1423d812706ba388c60c4085810a074c093840706e602ac4e480bb141a11ec15083451c4605c4120814d06ba2824502852b0842107c3dd87a9026e1f5a0e9c085017611ec1b9845b03a60d241a2805f00ee0fd418f841708220cdc5008bb91166298414c8ca31326078463b41d386ba36ec5d84085810a0d7404281d301760dcc22d82a106920d1402f83f514c224545dc80d102d60a640a981e18b4a169c2e986670159074e1b9835d03a5049e1b9814b073e10641a24085824e0dcc04281d3880e0d12042c14b06be0f6408282a102e202ec23d841308323a4c711805f084202140a6ced1026b0a6414a8a4c810b09046e1891914ca2f1c45b8b59006a03440b582531b921e6c6ef80850bc1049e05d847b06e60a845d88127026a0d3402f807702960f145308915177222cc068816b006a0a64210841903a607142e785d50b2a169c086814d0242055c080899282770a540698b4a826b104c093cbb101760dcc1508349068a017c03b83f514c224545dc88b301a205ac14c81d3198d039e12b837a8177011c22d82fd19c20dcc205834506ba02ea061c0cf03fa035449b40bb86e6102c1a28c9b03c2049c1b9845b093e14741508e330aa2326c20f8421082611f40238ce708f611bc1e182fd1c0e141428681f5094612dc0fc82f7043209741068135077a02ec3cc80c303a6073c0734135862204ec09a8cbb14d104d63d581350f8d0c460e981cf160507d664d81f5041b083445c887f114a222c2ef847e841b358420141f588f611bc23e845b083e011c67383c305fa381c28281f5041a074c22783bd176908366098aed039e0ef20fac37308f611bc22d831f064a052c1e2804719ce049c1a7847d093e15441508e3305fa381c20f84210a3a332c0fa82f704ba08340fc83c30a0a1434240844f1df20c442fc8c710b220e640678984890311fc0e983bd0276266c0ab8a6888ff2eec2238bc488fb11ec237823e88f7003c749446f86e611bc205834482771e843cf87970f461e74132813a803711ec012801b105111ee445801f100d11e6035806f11cd11de035806f11d111d6035806f11c911ce0168021105911c60d5826888df11bc1b9845b066e0c7a237c373029610640ad835d0842058c080812b07c911a62228a6488cf111c53144659c6e104c734446382d607ac7e444438796190a220caab14622b7412389da887b0f14715443580da15c2218c2510526085a217c03906de35440be442784a20a546cc420382d6080a212c3cb1ab9108e0f88f2d083b32b41dc440388a6231a1fbc3cd02210fce0238e06874b03441d243f1805600b44b143ef86c238da1f5c2fd0d39025603581eb18a60e32049c093012a072462643e386da07bc64a43d7807a0ca46e94015802a2b021eac033007e209200aca35001a0054575896115a203840158aaf13be00f41ea8af908b22a741c88afc87ab003457580e113be2abc6188a9c802b003c749801515f22abc51a8d4915390f06564844f160900566b783c1002e00545758afd0982110a1e9c299053d0f060068ac0877b0ef41e087c909a21f321e0c4cb09921f2a1dec7c30f82131c3df43b980d200d46f443b58b320ed21dbc1ef0765018603080230ad50ed61e7825302210ece01a8f468763009443142f1849e0bc21d6cc3502f90e9e0398f1085af0e9c16b8902874f07ac0f78b2a85eb011c22d82fb19c10bce1ef811b02560122107c2f305ea142c284420b8416083c04b413b82ee04ea054c0730151013e032804e874b01a46e343979e4e016a1cac03d1dc90e4606b8f02871f034c6a3438b81a236d2146c06f05190a9e03482a682c711640b1438980da160a0fdc36d03f50e1e0368e8686f703447b3437181aa17fa1b3c0d918b90d8e06c8620843f035c10f414f80e2053a1adc0711eb90d660338f8c86af0bf4736435581a6289216cc0db0441039607282d8867700ec7ad41fd81b207f20adc4c302b50b4e0358d8c818b00b4062410785a6041a19ac0171b49070e03981c2865f035c78a432781ae3cfa18dc0d117c90c3e0698e3e860301cc6a7421f8526087a178c253165d0bb60378f7885d70f8c27c42e9801a2e8a173c00d16ad0b760188f2280a301bc06b829300a230ea16dc0d7052630e216cc02900563c2216bc1ed12350b5622b891a859307b447642c780e6313a162c03f1f810b0e22b884885030a045b3897d15510b0655b845716bd0afe58584571795030e06181cf03a221c215ec25105750ae622589f6853b07b454e4281850208b411789a485033d444ad426187ea))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c03780d900ee00fc72a84d507223d0c70085e1078a01fc112822d0486077428e8ca7133107760068372813300b463e4091810a09cc1e681c100ee142c17e81dd08ee036401f806f012200b400f8b57107a06b4059836506ee0b140f68b5a81230f3418983711a7202441b280b3013109ce0e0850b00ee0bf423b82b883bb0704042851f0a4600b403b81dd007e0bf429485c90a5609cc48b8e9107e6246a139c5750b9216240f583b91bd609cc1b28ddd177507761e684ff03ba06b448b452381b200fc72a85288a3f0704285851f005a148a28fc51f010914ae2ba858900de247c0b581eb014a09cc1b28ddd178d14a603b83cd007e3802291c17513e1142e291850b0052115c29440b385fa02cc23d452981b2070403b8085007e01bc72a838d09ea30ac281816316b63a445ab416387de058a291c0850a1600a428fc45709de036401f8ed30b8e07ac6f58b568a3b2f0426c891e8a2b112c4ca45138892229a288c45708a22f1a287c45716ad142e22584571329142622789848a0f03444fa4505845a04c227dc3f31379058e1bb81628383070422b84fa83830704042803f0a0a115c28380c701ae08cc5aa4507839e018c01285710baa059c7618b5516b6103473440b583ca02d2282c1c100f2021401f802500c6036472984f51e86175417e84570a06112c0e7816707e62ef2281c44b178113fe01f84f50b923eca0e0c45709de115c04284ff00de070445288b301ae10c4149840d1176085c27c829b049e0f7443b41c18896070406b8b5689ff115c27f450187e62e2227fc0d900de13ec0e0c1eb004a112c0e78ef716ae17540e044fb889622d2073c3d101cd13e6206831305fa003c1a683f3070113de22c849689eb0f2c70040eb879603aa279c45709e3112c2288bba89df112c48b44e780d23d02042c1bb010913962258bbc89bf01bc7a185c7033d137622b84551239021626385810109136e228892c810b021406c8457089622d448b802509b512de01284b689b7073c76c44d9835a025226bc457172d0a0601d89fc844f00c44224059844e016414044d59e86171c268c5d5033e060c63644cf806e3b640c18094810b021421c44cd805a3bca265cc0d1a923042264c44b16f110e622583a388ae2eba158c44b175d021615884c7010a003c21c840d069a0c7474683a2898f115c2258b96898b10e429b8d0709ea148225bc457115d11fe0d5826d1f2102160ad8e2b0986103404242b1896e1204158858108fe12ee225892888ff11fc17e82ad0976112c6088b79181e09447ca80d718c635e225bc2fd011a120425b801108aa305225bc2fd011a11545f0408588361494042852083bb03440ee438783e20e1a25ac00d145912ce1df805a89630ca40158e60895f112451642619a360984091413384a204ca256c073095707b41c744a981b6034c4e54261878a0982251c9cd088e273a1e1c4c3078512861fd8d4e8807115c201449f839207940e1449d9a7217cc6a7449b8812181a24cc253006a35c224bcc2b186e153c01f8c6f1d02090c0f28ca71a5a129224ac0db019e251a246c1ed00e63ee2023c047196d122e0238cb084e3011c1384175808e05d21abc04706ad12260238be8890b011c3d74483808e13ea240c04719cd11fe0238bea88fb011c736447b808e30fa23bc0471c8d11be0238d108033011c00c44678cfa2982226c0db0796194430e8e2e886b061c6b844199a86170a205ccbb05ed100e2258a6287d7305c51643e5878a33e21e1c3db1bea03840e542f794c6112c5164165806e10d208cc44f14a903fe1d5805a814f375c08c408d808e338202bc047023604ac7238cf905c2015c0b2825d014e03fc17b808d1df50ef653b8a5e874b00dc63340af87be382417980af02350e7e61483690ca50e662048f4886e7011c1f5435f9a2a33aa1a5c44b17450d2614a8c64868b115c5ae4337819a0c7e1168e7086230fd414a8c74840f063c0c88206859b00fc6438c6e8557115c0a642a188962a22134c45716a508fe01f832d19020b7211bc1ef1871086623b8c38842b01cc0e3420f87be047a106c297044507f60708c8283f305ac127832683c7101c1a541e182ae0a320dacd491645021604281b483bb095c23141bd853237e46618ec0836b0f647ac41379bea0f6c21c8322826700dc03681eb01da360c6cc8d550552171c1668c4b0ae23df4215816d080a16e406d81bc8177036c6b14061879a3112008c3730176018410a81370022116c25b8133093d00461b9845b00c20c8c18f83c51d26017c04280bb08f60d741a2823707ea105c20a8337194600440da80cf073a187c61a8485029a34ea0dac99f03c22522008c37308b601841918215026e0d741a28237082a12c464d83c51d26004404280bb05fa114c0da81dd08ae28ec0f08b1083bb137c242820f03b906d61b98061042a04dc1ae8345082a08dc2588c9b1eaa06d424281e303b906d623d837308b6018418f835d068a105c11b8337194608fa0d8c4530369052e22488e28273112c424410d855609a423881b1164d01861b982a300c102ae06c806f187101861b98061068a0d7405541019786112c56540ab810a116c1b980bb015601841a6814b078a04041a2801107260a8420f841907ca0d5c08681e114d21134532410d88b60f940b88bd114da24840b5849f09de) (q (ReplayFast.packedGroup 6 0x140a26cc02d01210df6014802d07fa263c5a881eb052601446488155186a393218dc059010a0df4002802d0052007c5a988471322069c179831b13fd0df60168b9284330214016805904320df400f8029005a2d4c5d38b93108e264461882f313fd0866042802d04320df60a084e4843300b40028059034f2d4c2188baa82833ddc3048c2b0312378a042c085097602140a081d900b202140d3836b007e0862180cca70486308c0f2814986fa12920a0c0d7099102960f58149190a029409f8141192905262e786090292324210cc1eb060213540a38218810b0764042805908be112c26d803f09f102160ec850f0109125e5ad851f16ad021606c806900b2021426c803f071a0b4422c8497035a131228fc1ad09ed136601f8069071a32141b781f11dd23d347cc8d39014a076c50a43f989b22ff2042c50d04d20fe406c803f00d20e3432887ff01090fe622b8baa83b7090c0ed408581b23b4c32a85e10b8e01a401f83cb01d60fe4042450f81b20ff472741d98a1e076425d414982923df2287c05903b23ca401b81eb05b61322245c2fb091513e622a836301fe24c20ecc27303b201a401b8f430b8e1144034803703d637ac16d8b8289db0a4c7a541d980b2131c276844b03b2115422b8bbe83b300dc0ec44ed80d200dc7a185d50b8e00dc0f58deb16da3cc467e8bfd05ea2ffa262c4571745117e2258926880711545ff8c07066b06b413a42d188962ff2126c44b17ad08ce2258bbe83b3016c1d58362834f112c5fa408584a23e5413a85d11b8213b40d3824c80c7256c0158aba80b306ec02c808505a208cc19a8059081a0b4411984811cd20764042845f098a037c29e80e10412222c5538ac713ae2564031823114e90e066c4802714590cd61048a2c85a30b440428a2d010a305a168c059010a0b4419a80df0a790cd6168840300b2130c206808507520a4c06b85490862085c29f824f07ba21d401389d685a3100c168803f01ae021428f83910526016419a84f904122b2219ac0590986103404283a9066a23c456481eb07ba0e3c4eb4335807e15c42ea80850892324447c42d18806035c02c840d010a0b442a4853d066a10c406f8e6b0a7d0b46201808500b2103426182d105fa0e4428e8403010a222c2968aba863b0c741c04403810a2a9c0428eb88413130c10443a5889e2c0219accd715750b4601b803b11e637d446e420988920cd20e8c02b157d07362248abe8353066c2424059810a016455f80590fa602160428402812b3b641b781d103da00dc0358ed909aa388404a838d1e9a0e940e682d10c8e06a46428437041237c21b8c0db01aa275202cc05906e20faa27ac45712151356035803703d616121b8c059080508de035823680b306ec02c40779ac22bda02cc37100b201dc03c850f010a0bf427a853f0a7a11dc26a8875048e222a26ac07905fa11dc042802713ae30c42a9437180b200fc28780d9010a01bc1c885710baa3cc426a83708aab15542248ebe8a973e1c4eb4059810a01dc02c854b0a1e160407c454b80f20bf423b853d9e023c2202cc0770a1e02141c580590b02276207ccabb048e276202cc077010a0bf402c84e1097e160428e8aba80b301dc03c82fd08ee160403b80790a1e035c042888d1576256c56c815704a203e402c82d881f32aec4ad83af0bc2164c07c8059889e0164569452393be111c4f1449191fa077622388f8828b0dbc21781db1f8501de0a2850f010a148c03b853d0ab60a4c27a854b092215640ee8ac48ab70774478455985fa0fca2aacd951585152e0ee8ac88a7b01dc01f80d7010a01bc14984f51caa3d0c70085d50bc20f1479882250486324429e4523828a143c06b808505fa0a4c2918549086214fc248854b0aa70fcc562454b804e0fcc44a4491807e309c1b785cf186e30ac31f8e0306121244560454991e2009c43045238a1e0a4c042851f028a00fc06b8e531e860e4430285d50bc23cc411282430a4623c447d88ff0a9223e2291c03f1e86148a2a4cca7078a3a2a29fcac9004e226229ec8fb194e23fa29ccac508922be229bcfa9159114ce7c088f0828b06ec0a2453181ae01bc297c2931f7d051628780d7010a05144788abb111614b4784801b0a5e275c06e82f308622b22297c01118622b12296c08511e2004456280d71dee175479841458a1e021417e800d048e051406280271e02223443a852908ee02bc6a488988a4717546484145810a143c06b85230a5214ac77b85d5028914ae479801111f514a644680111129148e042851f0a1e035c17e829303da352461c80370a3a12fc47f451f80c601a4430451d88920ab428acd6f15a1143e042823c817f0eac02d80be86e30bf41b844d588920bf426a8af88a17114c56b44ff878a05a408d44d587e62bf21b8cac507e62b2219ac01506690b3656081c1888e2b1a042c1c1010a103473284f28573095c1e882cc84e7115c2774085810a10e20b1cc1107e630320a1c44b0a1d02462258b56810b0704042809102c601dc17e847702860dc20b1c2b9010a070403b8091028609cc27a829300de00fc26a8f430bc201fc11681dd133a058c4cc44f5807e3e4c27a414381b200fc0a1824f079a35742e485e31b72061416c4273838209cc048808502ea0dc612c802d058b112c5014273812207040428273057300b4014851484e7) (ReplayFast.packedGroup 6 0xcfe038840a86770ff420540af815e121219ac9a10336264a168c38d0ae230ac26842c78052353a15cc3cf0c9e344c30e83650b2a30ac6f642798356007c70c426b9c32061c53a4195806201cc2b885d50b8e06ac0e7826b032a07120d0c36903da34ba0cac21d0341064e2e685d30b7a317c0ca819284d7073c027419583320b62027c5711ae216fc02781950325086e01f81a6843300fc6e8833f0aca182419283c5185604c20efc0710385076603a84768387035c0d3c5711e2d05862908f590a49057e79e80310ac505760e481c2829307ac128818f14e1050622584c4826335f40b08cf881d711642a7865b1e09022e1e4808b069e129c69340e79ca2369c1e4406180c2102a04ac45506890216253843680c30164042801700c20e4c07080df01d6039c04a802d005204c446b802908960dac00b8f130a1e057427d89b8826300a422f8279127e26c41f981a71359025601f80c7012a01c42b885c70bc213b42ac844b045a238c127821e81cf005c073802916d623544c1893b06d606b416882b9130e0fcc4c540e784d213d40af844b002e3b145c280e70a0103ae042806101be01640758131005a00a44c888d701be147a098c0df01c213b422f80710896005c06388d911c608b401d813118620862075c08500c20e4c02c84cd09ea005c134815f08962d8c23f8b8480c3021402c814903b201840758141097600a41fe821b0896005c7b0821902c70da4752414181d600a4030814108960dac00b8f130a1e05740b1414187fa0b1a075c061007e01c400b80c71ca61844075844b125239bc2b983cb043103ae276806181d613d40148017018e0dac030893b130605ac0d6839505a22dec1f98b7e80c30dac014803f07fa05040308c7b0ac103ae0ef84bb018e01c401f8e530c22005c1fe857301d6112c10cc92f07e624ca0efc4c9018e057c0388e530c0a005c006844316b60fcc28141d983be08640ec41df83b200a40168059010a052413583350676143c5d78ef503be2ecc22d8fa31769077e01681de8677112c789433588960ff40388335049e05ac1498326866b05040148017018e3acc1f984311ed109ae0ec802d010a09ac77942d186da07c420e8de284d70764014802d00b202140a4814104d606b4792816b06760b447b98b5e85a3005c5b283f316d109ae0ec8059010a05240a08029005a3aec0b5826b079e364c32f864e84d7021400b85011779084e22d8fa282bf031c03880370ac618447bb8f4d06da07c462c8ec48293057c168826b0052005c0638149076a0cd45fa89a717ee03741f98a1317f6093c109433580520cd40a443b5805205241b78423076a3c3c4d343b580520cd601684628293005c0a48b6d16d627cc1f981ad02d6100a168c15f04d2025622f803f002e031c034809505a20fcc26d80dd07f1025601f80690ace32ac04a84e706de07c40d28e611dba028a0afc15f005a2d4c135802d00522e840008017018e15dc297816b066a2e9c1f9845b1f462e8c6f28ef50b8e0ed46034335820a2f6419a83f30b8e0ed45ed4577805214bc1278f2d0b8a317c0c882d88a5f112c78c440396ea0cee767833a82bf09a422f8017018e00dc03485710b8e14bc16883f302be116c7d184028a5f00dc034852e8ae70da46244569941603744ce4561802e27e41f989fa88c7031c4c880dd13fe0f34127846282932dc45b589f306de05222afc5630c2231220efc029006e005c5ca898f07fa050406e8b9b13fa0fcc0b581df1739021604282728abb0da424e455b924e1124489455991a223546f288d88a7b115422b8ba88587112c161452d96b611245c2447f88b6011a04ac47f1e9a2152042c08505e60252282c455141110d61c68c2b04a210d413a4095812a050c2828029005a147e01b81eb052608542e78c2b1bd626520aec0d702b9143e1b684228a0b13b40a144f9845a29d2276c0d700d200dc27644db80d2035c01b838d1856136c0738de51801136e50a8a1b04a23af226cca171bca2ff21fcc44b135214146004335941e37945eb415f97b60cd45eb4095812a0bcc04240958286021402c815f0936035c01b809507f2136417f83f289b301a406b8037071a30ac0f584311bd630020afc05902be126e01680291321057e0a180d7010a130c02c8e9b08620e2c0af449783ce2d4a1dcc44b00b213121cac3d104ae166a0a3c069006e051a1bec3db02350c6e22589a2828f07ac05284d51872051c6a742f38986126a10dc3cb0636193a053c18f032206e2042c0a7010a086601684ee82bb05ac77640a7814e021400f800100b208640ae885303d60a4c10a85cf185637ac42c415d8432029c0428029005a0164002800300022e846d0899308620a4c10d8bb7042e085450082430b9e0bcc0bc8c8502ba365a10cc0a7010a00b45aa40a7810a01640538218858f0dac0f582c684f309440148005135224fc109cde5192e0e520d3c36f084505260f883b91966315a0a2c18f031209e2053c37d014e0dac1fe81eb0425029e1be801f005200b4002884713220c4c0d38293042e090c12789ff025605140bc80a7174e38cc22c814886fb00b40008b5306d60ff40a08c7b16be125c3048c48858f0b1c7be81810c1230ac5ea431b8c4a178c30e8c2b000209d40c28dc084330c6c10c808506fa136417d83f289b3136401680050862))) (q (ReplayFast.packedGroup 6 0xec62a4802d076112c6258880d005a203a258c01f004223c2088cf8f148103ae0a3811101d6275401689f084eb001400082510312064467d827481d703ac2a544a99f622b22088c111028e12a425a8ab3157212c455b44b5805a2d6c5af8b6109630db41e9840a895304440a380eb09522c341b683b7081512a6001840b02d60a5c200827b0ada094c1b68b0a88db11b454a42e3880206f20a4c0df003104460a3811105c605240a28aa68293052409d8aca829304ec0a48bd285c7044412f8147005a0b8c55c8ab704ae102c120817102d60a643d942e3805a116c17d84430276252a13dc16b052e12a2088c49108b60bec2588443028e00140888ac917a62f3c14a8c610bc2169c20584011d8104461298147000a0004205824102e205340b58dc90f66176c171827b0b2a1ef43dc84e3022112c60a3802d04be2a94551829504a605c4205824102d61eca254c401064d052e0a588de894f114c2248c1c893f30ac7ca449981ae272224ac365081110665ae844716ad051e1d1841900ce051c29942a786da0a9c20541478746125420c8067081613b4559836d028d12560238418819303244ab404788b6011a1e0c5110781106620c846388ba118a03bcd2509e601da20cc41909233cac5ab847788962a9a20cc41904e614ca20cc3a308ee106223fc0cd127111de22584491596109c564441988620e8c189846308b611dc65284190a2911de03684bd08ae09ac23b8df507ea2ef45e18387178111de01b8a2305da10d2231c2fb0862110e25e82ac88332bfc1b681f108323e52218c23304ab09542238453158108ce22a84570465027e29184570a09025604a809e88471374248438983de0e2220ec9f101a229320fac44903e910262008d4b052e183462f86651d0902b61b280ac8807112440743f98892112c47843b991c2240a1dacb1b08922c521d1cfa1011d0e5e7d0839588962c9a1acc22d09310d1614a83e2867f12d478f40af81ba02ba190ca8314c9075626081d485e7036424a42ef81ae12a20e9c0d903a503160168f00808f0bfc023401b818a006a0bcc0dd02f1053e06c814e82ef05dc2c642db80de0b6a143c021050d0bb606b840a83bf077c54a42e99596113c58342b9958a0a7c564421388ae2f320efc4551659071622d8f3c838301c406c855e82c7112455d40bf80ce01640e0800f00ce071405f80dd08160734006816313ae093c0ef8ac50a1e3dcc47882b91591077e006801707e6084c5648ac7079e13f4799864e82c702fc20581cd07fa003406e806703be2aec4eb81631589077e0e6800d017e102c06e81c5002e019c1f98ac907fa09446ad8db2817f071405f819b03be031c0338f731592111c56384b507fa0bcc6af41df838a02fc0cd80ef80ce2afa05fc06701de077c00680c7096a2aec56283fd0ae618346b08c71017e0e6a0efc067038a03bc00681df096a2aec32883cb05d1077e00b83f3001a077a174c61d0c9d07463288fac81df03bc03381d112bd077e0338ac8838b019c0978067155903be077805900ce070656e800d157903be03380ef01ba102c0e0800d038a0e2c4eb41c5801a019c55341c181de102c06e8067155a277401d82e90bf503be03381df038a0c8417682ef001a031c03389d7096a0ff40e08ac5088e2b1c0778ac91ac20bce03380bf072e0e6c1448c6881df38241b2829301dd0706006806704260702177c2ed05de0cfc01f800d002e031c0338e53071a184432884b5159215cc2a942ef801a019c55d42ed80ce3c7c1768acf03362afa176c071018e019c01f82e915de0da42588abe85d3005c03383f304370e4457941c580ce0c840e241cd80ce07320efc95f001a25620e2cf21025f00345534067889604bc012802d00ce01840e282ff01fe0714014802d01be26520e2c02d175d050e22b8bc0825f04bc02c844b0286102c17680d7043504be0338059089604bc5fa84c3028601845eb81c5007628541ed80e11ad207542058bfd1a9230020e2c12f089601645eb806717ea130c0a181c501be0754600839108150716097844b00b22f5c0338bf50986050c4d480cd038a03840ea82ed07f107160a1844b00b204bc4d4822d019a2854127840b05da059e6d8821e825f050c097803f03be102a097c12f0896019c17983a2825f04bc225814300ce102c22a81670986135c0c9c4091be9059e5ef8c0f05f6023417a845d099504be039844b028604bc17f81670076284420584551442023417a845d143e352451141678286112c205807301ae0a4c2b885d5038a059c116817f1c32250a0b3c07301ae15c42f08e9e825f112c0a18067143a13e44d94097818204bc1778e49093e025a07fc47b1169019e20580ff0326059c0338061001e093c168c3fd00e20a4c2fe86611b0a0c9a07fc44b0326059c033840b001a280c06e8995045a11542288c73177e03fc5dd419380ce112c17341678896019c02c82e880cf019c0a180eb814e102a033c44b0772019c0a180db00c2115c45a807309122e5c01f8e53086a0b44312845509e22f045de8bbf00b614d41d58d6517c5019e22583b900ce050c06d8193007e15c42ea8e530c22115c0e7835902ce071421a81e5177a0a240758bc083270ee40a1844b00ce036c22b81cf172e115417d8bbf011a0bd422e8bbd178207b463682d10b9e064c61581871b89) (q (ReplayFast.packedGroup 6 0x4460888351057e057401d83590346112454289b9036300ac1c841a3869a2ef20aecb471655044608881171862102a08bc1b103bd04460ae8111022e30c41aa8a90822304446188355125629b2088c111052637242ee866306f6064c13185431c4905760ae81171862019c51e415d897a034c12983a3007630c40f6830f034617042e1828906f630d42ab815d07790dee2c0805686b312f468d83bf082a3d5a1a3c4bd00ae01e41ba840707760d1c20f8f5686a308cc29c434d88962b12187c30f1ede298a187c44908d107d60fa8a0308ae277a16acfab0a062b22134cf391391098e4838b3080fb035c14b807c84272b2c013889a80fb00dc5a0405780ae01f41098011037d084e03e8057002214f4101c4bd0915055e22b84e4826f3e9456540618532098a02bc49104d201841898057026e14ac5868a9f02ae278407081d5084e2c2a0abc313027614aa09bc53304260b5409b8203018e03847c381f1006e055a101c1f1040607542138a3c840700dc06b82970b8209441b981d50a7e3e120abc24f0b820a5c65d413785aa0bec09b80df01c2113c51489d306b2055a09bc2d5061e080c4e981d5145201bc551829503de0f4c09b85d6861f009c1b9888685ab0e4c54a803703e20b5406380df01c23c74516837b061d0b560ea8a2d1d3a2b22136c2971459084e5658aa503e2084c06f80e112d628fc4f3802b04d9084e0ea8a3f1d3a2c4a02bc06100ae0d3416a80e101be084c22b8b2b1332299c5038029061d0d3616a845706990c3e0348297061d0d365338b2b03aa3a745e5405784e6015c07080df00c20d3422b835086b3117426082ac86a3031c1ac835086f73bc467283d886b307c401b80c7029a170412789c907b20c721a8ca4113d20a0c4b78069052e00d418f434d81c2037c22b8b31141a29b44cf81f100d200a41c7405780ae09ca118c3f9122d015e22b823104d2018402b426d80d20e3a02bc35905f6075400c814d069a017c0be85d50ba6317c02b80d706a2290202bcf8504da088c41c89e9045a015c4b7435986e60514191423180c2115c118431d81ae0c72152c2511f3108c659881d514da3a745e94157806a034c034816b052e0a9468b8231191a0fd44b48b0502ae399444c42a581ca0b5c1f885431cca0fd4152434d806a034c0a68236863b0a4c11b426980c201f413480c701be03842058497098a156c18e8a9902762ba218ec03500d2126c1c6856b1856317c18e8297061e088c1168970863b2cfc7968c0484d301f41348ae315562a640ea84cb081509a603e826900fa0c741a6845f00fa115c17d8b23006e075400c840b1756017c06b8434869b00b400f849b13fe211c0578056863b018403e831d08ae034c5d68b231f0a244a18ec4c9005a2e9c1aa8bac846300d47de420381a600d40b0c295046d0186030840d02c2003c1a68481063a3a347db416180c2130c206815b1cd601ee20d816080c3018403d4193966e2c8a03dc2fb0032064c03d41bf9efe2af20ddcf0d1162009455e41938376064c030cf73072601f406f81bf0816018403480c701c2080c01a85710b8e0dec1188aab1e5a2a62118c067167a2c5c1ac89708407276c03389ec837f0a0c0338f0b00562af20c9c1d50986064c03e81bb037e0186482806111e906fe11881bb081601f42668203078a06fa266c9db00c227b21bdcb3916e21364571420381a20dec1018b3d04a62c5a118c23109991346010882a899b06ec03e840b0992019c5718aab0997352457344c9953200b4591420380ce2b8c57389db03e2080a262ca15089227fa25dca19088e2852171c2e30815051e06f80e480fb01f41188146896b2b140108832846311747b881d4845f08c455041dd92aa08bc4bc4147828e077425a8da9096a07747758146804725bc011889e87b30f64016802b12710b5e16b802d005625a225ac14700fa102c0ee828300ce12d425d88f0896b12d40158e9d12d112d674e82d687b3275c014893c85af2b24014899c854f2f042238bce83bb01f40ee8047028e0b5c1d9805707b200b455b8a9315660a9c4ea43d9954e018458a43b391de00b448542d783ba01f4023814700ae0b5c25a8067081623fc6a488fa85af051c20583d9005a018416b89e916560db41d943d987b20a1474e89e487b30f642878e9d16150f6654f83b786da0eda191ca95004a227a0eec14703ba12c203ec14700fa11741ec81d506460d9406f84c1000a0e4c20584c51de610245658029133d1316002802d005636a4204896a83ff07fc41e801d12f511b60ff8839003a25ba0fec0991b5d01f603e846d03fa051c02b84bb11e200a446b44bb805a00ac469446d83fa12c40a3437d889225d21a8ca6d084e29aa0fec14700fa0d441be8057081607f46d48eea83fb07ac002800300020a4c66081c7048617540fe85a702d2054c2c3813787ea0d9409b40e599960394062886c80af03841ed82fb00ad0df607083db05f60a0c02bc37d19f2048c72f805686a3051c0eec40b01d607740a5c14b005a008441341dd83ba3a74564801f109d077601680211d3a20d20a5caa7003e20f2075cd7b08d901f6075814b028e03ac1d8840b00fa001400184bb11e223bc48088ff00560a5c2008dc90bc217742d38c4b0cc605441ad851906a2077431e44bb81d6051c01680a7121512d6476802d1205) (ReplayFast.packedGroup 6 0x11cc519832b06de07bc7018cb502c6180409f83ac82df0bc4153830f059a209c406882105260dbc18e817d061205ba187c0d901b628aa166c02108ea0b32178c2a7105223c45168aa7008707bc1b7831d052605f42e78c37190a010a166c567186a0b345158a9300b23a3c55c42cd8ace30d47d0805903da3cc451f880118710b1e03c8018847f0dc455680d313b9033e11f8aad019e255a14dcd31157d08c6476890110c207b414a8230851f2a9c565816111e10a2e1fa826587ba0a6a083c07306d21fac549803f03da040c107819f1d1e31b4623849305160a3c132820119aa041a162c3fb07c5010e18a80431be10afe01c803d11b90aee01c803f11d90a9e01c803310190a96574842715cd0a4614983fd0205092600e8248850b0194447427b85260ff464a42699c5a102a131c01d12d5091e06b824684930b6c61c8247819a251211fc0cd01b6257a118c065187108be032887a842b34346ac420f83da308a106c36f07a5080e01f8ee683cf0dbc21b41e386ba078a0efc47b1119058e1b780691ba502e60b18ad0816b0d9405c80b483bb0dbc0f8823e83ab073c6d6413988ae140c1cb833900ae020406d8139006201cc0e541cd86be353a0e5c275086903be00680ee838b00dc2b783c683470bec18984530a3a12fc587417184a233da02bc057081505ae12183e482230a5c14840578222015c55e80571efd044622b8057069504067988ae281eb07340338aea811301d420984171e6d015e248808100ae011c07a84871ad20f14044819b0912091c6b483c50c9e18942f1861f0c160ff41a08fa108ae21d46d58f4f11310226327861f186a168c1fe80d7013601c40238d03011e04040338ac105263b0c05f81510112122444541019a26193c31285e30c3e198c1fe80d700e204040a68cf50a363b342e88249049e10cc2a640f5810203d4088845d1f42115c2248fab1a922be2088cf3d0aea3e8422b84491e622be207ac08101ea11740d1808f01fa352428140f585263cf42ba85e31d8601fc0d1818d1e622a52077c44916f101f6185836680af1244077805700e2011c06b819b01ea0ff4123807d08ba044414b8f3d0b52178c0a9822502d2090c10781588223091c1fe807108ae2a944f38901015e00dc4b586371e6a189203ec05701de03d408884570a6608440388fa100fa3eaa088c0ef00ae115c5528b131d3a240207ac0d700e2011c22b8cd3153623dc57a81cb006e277474e8af31c1202bc1b2895f0056353a077c04700ae103c751849103aa036403880ef159623c454a82970396275c0888ac908ba38240578f3d06ca25642f18e591b3a03d474c4111852e03641c385d1158a178c0e240ef83aa03bc118845d01b23cf42d485e302020a5c0da8ec118c208b41628e09015e0f7c1b2899b09721022077c4ef03aa03bc22d80d900e23cf42d485e302d6040414b81b502a608941168169048605e44ce811112dd05ae0b8825f058a0bc40b587b483ab01c40238bb9157e24545aa8b2501ae00dc0888bb70396280470480af06ca0b1c4c941cb80e2093c13d411184ea01f2077c1010346112c5e0891706da183a02bc0ef05f60fcc088805701de072c1bf8e08839712441238158822303bc22e82fb0221015e0238057028f1f4c55f4057808e115c02b40ef8102051c0e5845b01de0bec0468f888397020422b80ee828f02040778457092203647d084491f56084457c82a511f103be24882fb01de116c088c08d018503be0778ac911e22b147bb8609093e2a52077c0670729020604080471d2902060238baf08962afa02bc0ef1649011e040837b077a015c02380e103aa072c04083db1ad20dec24b8f7b0221020604081cb1ebe072c02b804707b603840ea83a3010235a4229844906a2129c6a48a868103072c20c8057008e03840ea83db03960a9c6b483510746051c1288d4914da07b404041cb808e03841ed84bd039630ca0dac0d7041905260168027110d051e1e1804682232eac0da8ba681fb2b146a48ac8808f118c02340fb82920b5a076c45308ae225a061c233059902f60a38018810301cc14a83a7185e3302030c1dd045a08ba023c0810576020416080610022020424b80610102011c1da825704be080c02b8d6909160e847af8241018605343e88b608103018407d80fd017a015c6b483c50022116c1bc80810976094425185fd1b5607942ed8597094902f605e80fb094e0a9a05ec0fd01a603ec076805700c235a41e2845b06f202f414982951f16053207ec11701f7080c03040ed808e018205ec24f007602f469485c080c303ec15d80fb0a5a03ec08880610832129c076806f1c3d03b60f6803b1b22171c07680fd0ae10466039806f077903f602b83930056009c28984890892260a076c0d114a5018608880fb068e03b407e8a5916be2dd45c88e8f00c21754016802b1896098c4c540fd83da36442e18c350232079c0f68d910b8630d42e38c4b00e6085407e8a530076034474785710056263207ec05701be346c24483f5068203f208cc14d184e2932076c1ed00ce2adc033834704ae36442e385c3185630d45538aab1896019c25e803b00ae01cc076821503920a242ab81df023203441c6802b0a11098e02b81df81be346c24483f506822222088c3b501f704440ef80fa84a700c424641df8222014c1428d4904d1)))) (q (q (ReplayFast.packedGroup 6 0xe7c14485410a4d02960008033057e010c29981ef014a27541718ab8814b0da403980a503de030c14a83a719260c0c2e78c3702f5030e0b189e6814b07bc4eb8aa71596040c14a814e806702ec0218001020a00cc0528f8108163ae405182930342367a052c50d00e60da41c98aa711e200e40f780a31b3e0f142178c4718520e7c16782930c02101476b40a387ea0f8c024c293081500ce021800101760aec1b480ed009209941fa8f7d0c1230dc18a830906d20aec024826507ea3df43048c37062a0c9430885750c7e30ac642844907ba030c0828073024a113c01980a503de07ec1c480a303ce3e9c2a3854502da192467940a5857601cc1178261084500ce55281310065012606182bb00e602940248261084606cc400894a814b030c15d810500e60da409280e9014a098421181b3052a3d7a061c10506d2030c13283f51efa182461b8eaf101a20dc1a288268187030c0a580eb0962008441b84271069030e15d807306d2049405280c304c2108c0f78c890815030e11780c303de0322052c07312022ae45898aa5014a04ca024c02b1b5201244b540ed954e2b2c478829505720a2c1f140c9904e2adc6a28eae81870334024c29503ad00ce55c80cd12d5000602180bb006603b417f847b00e60124061800100e603242ae40c3809203b417f847b00e60da44eb803d01861272076c20305fe11ec0398049020e03b40924001800203b6072802704c203b2064c03d1f0d0126205804901ae275204fc0c904c23d7c069809e81930324069847e820f275c5538acb06aa2a52081c9d701a62a9a064c0c913a9025623d801a8067041c021807301760bfc019847b020602545498889007e009c1a9855d043203a204ac2ff08f6102c1498109012a2a8c29f807a8213352422983991541040e05d82ff08f6041c02183690816040c55c88db1525040e205836902063224224829c8207084c106409584ca0fd42248103153900ce08380430176102c0398109104e00cc14380e904c20252084c07301ae0a1c4174107808602ec068800100e60bfc00c80750187039413080c281a32a9c205807b1529010e0838f7f0086041c05d80d10906009c08481b71c360e041d888891f2e21d2084c483000a000c000816106de07bc7c38163100210bc2c38edf021233045154163947e3e5c55c416191ba24041d9835511d9056e1aa849081a3010c08380bb09060afc23a80d1046a38ac1e2815b009205bc337832911f1056e4ea89c5063a2372068c80101a2012411b8f8081a327544e288dd01ae0582024c0d101a628aa021c10701760bfc0218001004200ac024882b0376257423d840b11ea06cc1498aaa809302ec17f82c7004e31ac1b980e50762222443d8049052622640b1842f087a084a03dc03f0a61010e0218f7f020d010e021848301760dcc15d807b009205cc0ad823500b22a4c514831d11d9012609583dd0092046a0b9cab7147a0c7447f415b900213840b1817311de3524472407b857605f4074807b046a083c0b0823080f7130c206815b04ca01ea11acab9147e240401c831c845f23bc06688d2841f2ae45158a931d1e00fc645420d954a00fc10741dd85fe110c7af4043820e010c7bf4173945223b41068aa28087041c05d822f008620040ee8827145623bc549832b02e63a3a0eec47507aa08d406b8a29104223940ee8a34846b05841648c388087010c55c80591525010e1ea820f00b22094514804311d908be17f82c6841f2a942988a3e83af25a4469816386de0a7a074c0e9048e28aa083cabd020e275c5538a9506aa0164565414f885e161c0848cc0820f053c1b9888b00ca2a9c0b1810701ca120c4788a2d03de0a4c660816b085d06861e2842e82c70dcc4458065154e041c54a803f02c5053e0a783730035053e553814f00de28b20a7c82900662a540f6805915960a5461c847104fd041e06b8a2c817714e405d81468203275c5538a95079a093c1aa81a11596016455e40bb8176041c039810106d2275c11a82e515960eac061805b00ed041e05d814f020e11020a7c9d7027f04fc516410786e631e4032810183ae056205dc14702020da4039830f081615cc1fe86090c1a1844615863f0b4a15d40a781070526198405d81db83b6054a0cfc369154e2a540f6827b145905f6035806510c105be01c836f1a7104060df849102020c3c0cf816f0072120c7c0416f86e608040b78027090621ec430829306de05f42e783091bdd0806037822e833f0dcc1878aa7145a222c149819f0002332c24188f103670dbc0f7858709fe10ba0cfc29300de2a5401f8fbe82df01042b3838d089230d43208c2b1f4201640f68c6d041e067c2478c3905520b2c1228201052a06cc3f985ca82c701640f68fb9159504060808ac515de12d40b18833006605ba10ac30b06c505be51c807d80fa0d8a0b1c10115c6040441984b515de2acc51c8ac5065600cc06d8e550c0a3adc5858453161212e4312806f0ad60a4c54f8059161a0ffc10a41018202058c205807302de20b44138291104905be010836900660a1c0e080d7155904961b480731ba60c0c092416382020da455f88290066102c2b981c10c1230dc6158315008a067c54a413f954e30c454a4101827e2af456e882b0816046401980211e86175454c8101155504fe24182a708ea0bc40b7882d11ee) (q (ReplayFast.packedGroup 6 0x50c109408182920c8a03ec001026501a6023819a808700940ca401d842201f2002c5330116051c02a81b301720074002825500b2015c03481f10086020c1b6808508d606da021c05900d6010c5558abd01b607140d1406980b201ac01b8ab315c62b1425a81eb01b6159c61c8ed90c160a240e480e70749010e040840a803b00140d98043015601a400e40ab81e22b8a034c043026e01a404180ab025e04ec0d480af0a9504be553812f004e2222078c1b5156502ae0a5801b027605d46b64083957a015c268406980d204dc036cf85092101a604580db1e560a6a021c0050672015c021830f00d9010e0a58043052a01a2036c06d006e158c308808307f607dc7c28ab281072c340418ab880d3010c16284b4800b095417a801100d600dc045800515d207ac2058cd301b23dac14c81bd015617542e985a70c46317c0a88d5901e20eac4ae8c4102f62aaa002c01108b6095404581650816334c02b8005029606ec02184b900d20f7c24a8e0882cb0954205803706ce01ac06c8165042a070a0b2c2fb08f9020e1b681eb00da00dc11b84ad02ca071426a86450106124a0e1cac9038a2a9a0ddc14b1d3a12a2034c14b1ada0a4c03441b79586008441841b581b606d40088ac5161a00347c2802706e614a20dac0db15b62aec7c2800d004e0dcc44641b38116051c02a81b3036a06dc55b836b04d106de06d806d06d600e419d826f1a9e2b24186830919dd06d60d981b5000209542a781b707ea08e42aa41b78a9e1164036836b06720c4c1a18c450c120f146158300836b12441b5813703d623aa0d9c1b300b206fa0d9c1b309220a940da80db007206dc7328ddd07ea0d941378536836f01ac0db81c50a6d06de10984270a7d06ce0df800106ae0952034c06903f1022e02381b300022a5c55d8001008e04cc0db8adb00b22b34554808b0a1506de0238393036e2b642298ad702462aa41ee813b033d06de0238427155106ce13881b2836b0f0421382e88367124429b80551d3a102a0d4c491026e14dc21380548343011c55d419f93ba011c4ec417d87a219ec6e4417b85260544275822282e701bc0e1412f808e2ab4097837282c7169462f816282df15c46e585e11aed05b619a800d131d058e63880db052e0ffc6a981db0449028e1e28cf481172b5409980a31a3502161b681ef00d6022c0e482d31b1e173c1a7863f010a3d920b0c0f9159d05660168029131d053e491800d122102a601280a8828700b401288bc827f000456a4133803a2b52098c3611acd04960008acc82230ff406d805b075633a41cd834f0c3e3d8c1e44109849a2b32083c29301a1040e00e8aee8203007456240fd9e363142079c06f01ae322c76140a980ca322c05440ed80022aea074c001159d035606a83f681c7032411940d180ca0752067c4c70171030e06580c281930bf423740c3839e078205dc44b028502a60328d3e813f08b40da409d8896115c03288b4811b003454a408186da00dc0e0407f80e60a1200ec487003900ce12b83cf0066354a028c031039900ce7998e66805f0384132401d805e02a402880570066007203dc3fd04550186018803b103501460288aad104e07fc5158a930062027426f4051803a02a404080510816018422e85371a920152030c29305f63cf42ba85e31e6201fc046806080a306fc019c05900a900be000802e803b000400e802f808e02e200ec49101520fac09b802f003a015c06781470066066c1b98e1d075e044402888608067256402888f0805f02a400e805706ea01e41f581a9020e2a5470480fc803b033c03d801d155a255c55c882703fe23bc515802f00d20ffc2b186250c6e2a9a00ec07b0066257c41688f71466007404f403380f6033c01980bb07fe032403781fd018603442b186250c6e0a3a068c02f006223b2064c81500a22032061c09f11a502ee4728821128a200423a81ef005e0922019c837006628fc480809f805e0c7203dc13700f62ab441381ff145620040528a9280f702a404081370176102c14b81fd019e000404f807a817702a403c80bb03522afa05dc0a906ea04dc05d83ff05460a5c1ba8079090a038c0cd8e0912b2222c5648c771972353205dc079035228b203dc07b1056029454c405187fe3e9c0f785d50ba601443118c5f073603cc0da40a9800202e2052c1ed006202aa04fc0a9013e094c7588828813f25541d78a9480f72b344ae8057003a20aa021c58f159500ce1318836802b118456040018002005401980430a72037c1c980c700f63c845158da900de0824555836907ae2aba03dc0e101be0e4c03d840b186208241418c31007a031c0928a9880f73c7c1ec807b13a5010e000803307262b1409f8f1c806700040218001006600340a34033802a00cc55e819f157d00ce02c8a94802b00040198539013e038406f80c7014a275455c8a2b1b5200f472a86111f6a2aac224801503b9029606f80a500563872052c0e1041a05641aa8fa0813f03840834033800200cc021cac5001a2bba019c00100662afc5658001154e0a540688101152a03740f68a2d12b230ec1ff85d500a2188c0788d588067003474a40018a7202ec021800100660afc05285330186027c75c80a31b3e0f141868c42813f02ec021800100660afc0528533018601cc1b4809f0939030e0f784c3154e028c6cf83c5085e) (ReplayFast.packedGroup 6 0x37402b81fd001a102c07080c7011e040455e882900b6057a047c00d0816015c06e80e100ce023c744813908ba024a008c1f5001a023402c814d01ba01ec0088101018e02644a48ef1045a114426780d10642239c6f3887e813307d406e800d00f60044080844b177a07d406e800d011a01ec008810100b2053422a8d491e62174c62f8ea1045a15a4064899a8127015c04c8067001a031c0478a6f039a17840188817013e2142047c09900ce26444238bad045a0a5c01880f0811b0034047407b818601ec1cb80c3011a01ee00681f505ee124400680dd00f625640338259040e267a03dc491052601bc01f800d01ba05c4002800100f6119455e407b892201bc01f829302e20004002800d002e031c1fe807b18ea222c56483f315963bfc0498ac703fa12e40a140c3801a07d406e80e1018e124452e806f0526032c069816d157605545c9815902e2030c7c28175115e024c0a740d3801a2c82065c00d1642003452e849103ea0374070816d052601bc00680dd01c2031c55d815502b208b4228831f1f0a041c0dc8b9902ea053c45781c90261030601f81ca8163034c20e40af9536011c54b40a3952a02a444f4089828206fa038c07102d205e408d8243014501c6668816b064d004e009847a80a70064009c3a30922004c17f82fb05fa103c205824105261d2452287e11d4600b401f817280270bfc07a801304860bf420580db037a046414986590392359c210817c80270bf4205806700e206f4060805305f6004c05780e9019604b408a80b103e6082c04482f90a762f8a065c0cb1bf903a6033850d000204940b2815508a6044456b40cb85f60cca057ccf9194e01f2038c1bd0182014c17f82fb05fa02bc074812d01f204741f080710196019c0cf8acd15ce0f2c12887348197032c17f82fd1dc2032c17e840b023e26c460587d515cd047e17e82ff081e0bec12887350e720f2c3f040cb85fe0bec17e8abd17262e845d580670796103c744877c80e30bfc06582fd0816005c17d8071023e04ac73f840f1d121df43c6873909d20b5c11d8bb702662f4a095c2ff05f61434033815515922afc14983fd18e9047e20582ff05f6047c033812b159e2bcc4af803f036104ae17d8013003a0b441288ad8823f0bf420582ff05f6103c22b8cd30e72094456c801d15e5047617f801705f60f8408f40e98182005c7658e3d023a03a407cc1bb04b902be17f82fb02563b2c1f080ae81d3005c0968277023902be67c8e5f0235014e17f82fb027a0f9c12f80af01d2014c15a82ff05f60bf407c8b6917e62f6c12783fb081e1ce207cc3cd0e6a093c16040e985fe04f412f82fb07ce03a407c8161056e27620b0c3cb057a1cd207cc2ff055d03a617f82fb04ae1cd41e883cf056502be09e82ff05fa06cc033823f081603a413e81e5092204641498cc11b0e02ba074c40b00ce06cc17f82fb0922058400080f901d10586060843f002607cc2a880b11e0e0224293413d82c204f40dec005036606f209ec2ff087e0bec009843b018209f405881bb027a0baa0dec2fd05fe103c2058241055606f43a4416185fe0584177840b03a6141a0dec2ff05fa3f8a0b0c1e505fe0bec17e840b0922046414981c70b9e17540de806702c2019c61582ff087e0bec21d8c230002090c2a782ea837b0bf420582ff05f6103c1208749148a3a8c3f0802d1da906ee00982df05c202c20dbc01100ad06d620188108367019c00241af85263eea0cfcb3500ce2b720b8c029066d05960338ad30a1a11140d7412f95960044002823d00ae20dc0238af501b62ba40398d69078a04bc010819e825f0044018812f00ae20da097c1650022015c09741658062004402b885702ca210c7a7813882ab2aec0338b9e82a300b40aa405b8746116c22c82d500b60c1c22b84491d2a05c40a88ade82e3115c0028e950892116c18380591cd212441888afe80b70e8c03b845905aa06cc02d80670872112c5e181710282124406d8427052a09d40b7891707de02720b8c06708962f0c22d826708b20b541e581710921016e22d83a304ce01dc22c82d508622b0455f83cb036a06dc02d83ab03a212420dbcabd08b6099c22c82d515822b2c2268490836b0e8c0028abf00b239a42488311159506ce1d1845b007e033a0d7cad100ce2fb20d4c7d91641069e4b28b24807301bc0d34035807200d44f541a380222ef2049c0c100ea100414c809282ab001401381de82a3007420540c588f6031207ec145099d024e049815502a20a342d281c90c1a03f20cfccd319d5052e039814a81871004061419b807e00ec0cf40b386ee02ca0cac851103a0d5442640b580e60812026c03f071a30ac01f838d0afe0cb40d78dd905ba02d4026417d80ea3b220a9c3fd02a505ee01f828082eb00fc1134165806200ec40f414b80ca22fa064c45d0191052660d8271183d02b62b885d50ac619a414a83fb015a12820a1c5630c4a0a5c6ac83ff0756092a09dc06f00ca21fa065c2f3019503361288cdc819704ec06680cb14a104ee4c080d7129904ce0b1856a805f00bc2088e1481a7034c24c412f806e00c440940f78076039a078c0d71ce1039e1278c64803b00fc00e40bd86e6015a035c06b00ca218a022c0451afd02e601f803b01ed021e043835a815f093c4f240ab85fe02f2045c4570345021601e817c8107))) (q (q (ReplayFast.packedGroup 6 0x22401f80730031007e224803f000209c4176800300fe31e401380198ae2178457e80cd15fd005e00282ed05fe2af45658ac900e60a5412885d117f219642f080931896004c2058087111500562488015072e005c01f8003003209d401a82a08033005c243800304e205242248bd2802f0bb400b827305da00fc14a80a908960bfc22b8090802b00541cb4017828a01b2001c047000600642058017152a03b455d803f158209c45648035088e332c2598ac6802f0e8c00c8047060e10c425980168007000c00cc0670745000e001804705fe001454a888b157628b4248801300ea01bc1768ac11052024c02640038032000c248401988ae3e840238faf000a0bfc00b84b303b2049a00bc2ff000200fc002840b01361124138803515f9005600a800105da0bfc00c805f018202ea00ac02f000707d400f8003002a005c019802a802f005c0294015808e0bfc517803301322aea001c077003e00540fa8023007a000c016845708f100b6011803d00b2093c176803b04d600b40a68d99124100ee1358457026a062407b4003802a007c0fa8023007a016400983ef0006010c22b81948007008c009803d00b200ec17680030096115c0478a6c8097008c01e82ed08ae04d441181ab01ed00f600283ef0001008e0118201013a008e011803d040e09aa01ec00500f2078a011c05900760bb40418023007a01940478884807b019444d402380b2020c1358136803f07d4176808d007a007c02a845714820a4c051401f80fa0056011808d004607d4127803b002a012c00b8457008e05541768bf90101005e033824f008e0bfc04c801f108a004c17680470226005a025c04700463ebc0d0401583ea00ec127802305da011c0a580530ae2012c2f08cdd002a37dc22981a0802b011c034806715ae005409f4069808e2fc400a8bee80a7011c17f8099096e0682011c02303ea10c400a800100ce115c225815702b62f0a011c117032601cc03481f5007a0bb425e801500a600f40c98073010a2cac41c82610046004c1dc83b714810216016800080d307d401e82ed011210c400a8073008601a4020802108da09845954069807a12f4029c05302b9010e13c80008057011c0944015881600542488047005601bc00280d70526029c0b7402b805602e41dc40179642010c488401581420054205845702320e4c00b8069015e274c5498aa31cc606ba00bc119072612440cd80d7010a276c4f2809f002d02161498119008e02ac5668ae7006a0c2404240ab849e0a4c06b8225013f011c17f85db0bc230dc62585710132026c0918d1b078a0fd418b830518a1005620580470162027c55d8aa7152a275c14980a11592021400a80f681430bfc23e409f8162102c023806f013e01a44f48b21162a398c14985e11b9209c4597409f808e12440bd82930152027a047c49101e601bc127808e813f0bfc22580908103011c084406981d6004c040405386d2353c69c83c507ea01a2006c00d00a5026e00680c4813300340a84097801a02f204ac00d02c5024e00680948123003407f407d801a0dca03dc00d0911004e006801280d300341d44019801a0062031c00d0905017606c8152809712ac2484043842e124201ac391092100ce1c58490805700dc01a40299a92124200bcdab0921004604d8004801f010c248400d874600a4008800f002e00341c9802b021a00cc5608abb017e06dc5658355158900ce00b800d00560434008800f035a019c5cb8bc3036e015c5de8a6300662f0422e80e2805700a4008803b002e0034063802b00ce112c5e18a63052e039a015c0110076005c014800d0726031c56080bf159609b4073400f802e0e4c008810507463e0c0148011049e005c00680c70056308c637800f0bc20b641128187052628b2007c1a503ca004400b83cd0052093c01d800d018e003c30185991afe315c06a810f064a0d940b480a10242012c05b805d101d00ae0088017079a00a4127803b001a031c2e385c50c0616643118c5f1afe315c08580d51c6a0e7416c832f07da0e1421584d30fca3362014c02905ce005a014c017001a11da00bc49100d2037c023801700560c6c014802b802e004403d806901be011c51780630715005e008807b007601a406f80c7005602444a2806f002e17840498570802f01a403d802b01be02444a2804700fa00441278017018e36ac66e896907e625aa049c07b00560244008824f0bb617746158c3518de0694002806901be011c03e8011020a003c0fe80ab0166025c4ae409180f60044127840b0122024c10f85db0bba30ac61a8c6f03023b0a049c24f031606147618c2d1b7102460378011049e00ec0638edb011f023c0bf8e18805700a4015408f80de059a015c06901be011c03e8271011e01ec03480110076037c00b80c7001e024407d802b1de20a4c07384610109024603d8011071612ba047c07b00222b0451a802b071501ee03d8054811b011c0d4407b80d2037c014837d12dd00a622b80288073029c01c4069834e051c23380690022093c063806708ae05341c5806f031e1962034c0ef16a900a604883970052112c531838b002307d4070801100d210e478e406980220cf403d801103ea037407080170056115c19f8aad020601a402d8acf055a00fc2298af10972086a03dc1f501c2069c008c07b03ea023424880110232) (ReplayFast.packedGroup 5 0x112c01f80cf006200242e785d31856317c0ce8cdd03da2144008c1a300ad00361d18001000e12440048199032e060c0c38dbc8017115c00040078002115c24880010746000c006800b0022112c003801304a200640d58859092200041d1844b00220a540098d3703da002c00380150346033c2e885e300be109200ac0010922000c1d18011052a002c00985d10bba198c28b85e1000e094400c81ab02760034228844b00e6214c3ed8017002a033a009c00f00de29aa006c05f002600340354013802604ea008c00108ae00140378a6c801f0004001844b08ae2ebc00780110746000401f80cf08ba006c071805680370e8c000844b007e033c01b8031036a160442a401989220d241d14017892200041d180db01fa00041d181ab108e096c6f3884a801f003c008c4910002036c01c840a801f0e8c007803f019e025c1d1800100620b0a007c3a30002003c19c8011007e00c4067844b00ae202a008c4910002004403980db002e0a5405a818f02dd005e000800508ae003c45e401180021244002800f00e6004422b8017052a22f200bc4910002036c0c8816e80230e8c0008339007e00c406780570585003e2488001074601cc19c80db0896003c0088017007e033c22b80571091005e24880010746009406d816f043a061c70b4011800212441d1800501b601cc007844b039e0ce405a8011007e033c02b885e802312441d18001004a073c06d804e800b0e8c033800180aa000c0a38001002e0222000c33900020014205801d019e015c417400580020ce400887ed1052015c067803f000a008420540058816001400088290026039419c8057019e222c039849105260ff47228d2b13ae2b0c0388acb022210c2000c0010922004400280410062102c14983fd0032007c3f68021003601ec03a80cf18ea2b241688243194e0f14327861d186e011427b402189220a4c03980db0ad600cc1b381c106c639bc16d85a507060fa421681e902ee017200fc031003a0084067803501150066001833908160ff42488293081e09043a480310082000402d807301b6001400c8acb012602b200cc0030062016c039849101b6007401080cf015a04ba000c4910092000406782fb000a0ce402b809300e6124420583fd003211240118c270a62029400f85d300c2025441b402386720004067805700e6124406d8833194a014200fc0290115006600080cf05f600140498ac5014a20a200ac3cb007e180c3118db7063208a41ce83ed070a10a4198400380ee000c02382670006011c1834003802a000c00bc0630009000e248801507460004138800505da000c17f803f002e112400f80130126)) (q (ReplayFast.packedGroup 2 0x1412882d4800b003c1d184910002002c006844b007e033c09c8031000a176c615819d03da00240d1884680130e8c000800b001a00142ed8c2b033a07b4225803f0022033a002c0050922000400383a30016004c225803f019e00c40048cdd044221440c6805718da068a009c00109220e8c002800b001a) (ReplayFast.packedGroup 1 0x3a300021244001800b000e001400481cb01b60ac2004c00f05a9001624883a3001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24089 : (runProg 6 (evenMask 217) (s24089,get4 s24089 0) p24089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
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
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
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
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h77 h82 h83 h85 h89 h98 h110 h116 h117
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have good : Claims4 f s24089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1212 32),(R Z7355 u98 98),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2315,(R Z7806 u116 116),Z2315,Z2315⟩,Z3645⟩,⟨⟨Z262,(R Z6939 u77 77),Z262,Z262⟩,⟨(R u96 Z1452 96),(R Z7473 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2781 u114 114) u117 117),Z3978⟩,⟨⟨(R Z507 u66 66),(R Z7094 u82 82),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1723,(R Z7557 u82 82),Z1723,Z1723⟩,Z3077,Z4342⟩,⟨⟨Z895,(R Z7241 u89 89),Z895,Z895⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7717 u89 89),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3372,Z4688⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6779 u77 77) u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1278 u17 17) u57 57),(R Z7385 u116 116),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 (R u110 Z2389 110) 112),Z7847,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3703⟩,⟨⟨Z320,(R Z6966 u83 83),Z320,Z320⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z7498 u82 82) u83 83),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R Z2835 u117 117),Z4094⟩,⟨⟨Z565,(R Z7136 u98 98),Z565,Z565⟩,⟨(R Z1815 u67 67),(R (R Z7588 u83 83) u98 98),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R Z3152 u117 117),Z4434⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z7258,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z2121,(R Z7741 u98 98),Z2121,Z2121⟩,Z3437,Z5091⟩⟩,⟨⟨⟨Z141,(R (R Z6833 u89 89) u116 116),Z141,Z141⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R (R Z7413 u77 77) u83 83) u98 98),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u113 Z2519 113),Z3821⟩,⟨⟨Z380,Z7009,Z380,Z380⟩,⟨(R u96 Z1557 96),(R (R (R Z7525 u82 82) u98 98) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2933 113),Z4164⟩,⟨⟨Z631,Z7181,Z631,Z631⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7612 u83 83) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3211,Z4522⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z7286,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u110 Z2181 110),(R (R Z7757 u98 98) u116 116),(R u110 Z2181 110),(R u110 Z2181 110)⟩,Z3500,Z5440⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6887 u82 82),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7446 u77 77) u98 98),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u50 Z2644 50),Z3868⟩,⟨⟨(R u65 Z447 65),Z7059,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1604 96),(R Z7541 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2999,Z4234⟩,⟨⟨(R Z697 u46 46),(R (R Z7209 u82 82) u116 116),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1960,(R (R Z7696 u89 89) u98 98),Z1960,Z1960⟩,Z3317,Z4606⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z7316 u82 82),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7779,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3560,Z6221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1221 32),(R Z7359 u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u110 Z2327 110),Z7816,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3663⟩,⟨⟨Z267,(R (R Z6948 u82 82) u89 89),Z267,Z267⟩,⟨Z1466,(R (R Z7478 u77 77) u116 116),Z1466,Z1466⟩,Z2796,Z4006⟩,⟨⟨Z531,(R Z7106 u83 83),Z531,Z531⟩,⟨(R u50 Z1728 50),(R Z7561 u82 82),(R u50 Z1728 50),(R u50 Z1728 50)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4358⟩,⟨⟨(R u50 Z899 50),(R Z7245 u89 89),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u48 Z2044 48),(R (R Z7721 u89 89) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3390,Z4702⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6796 u82 82) u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1310,(R (R (R Z7398 u77 77) u82 82) u83 83),Z1310,Z1310⟩,(R u48 Z2403 48),Z3710⟩,⟨⟨Z334,(R Z6987 u89 89),Z334,Z334⟩,⟨(R u32 Z1521 32),(R (R Z7513 u82 82) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2862,Z4126⟩,⟨⟨Z591,(R Z7152 u116 116),Z591,Z591⟩,⟨Z1821,(R (R Z7592 u83 83) u98 98),Z1821,Z1821⟩,Z3158,Z4454⟩,⟨⟨Z991,(R Z7266 u116 116),Z991,Z991⟩,⟨Z2135,(R Z7745 u98 98),Z2135,Z2135⟩,Z3449,Z5146⟩⟩,⟨⟨⟨Z160,(R (R Z6842 u98 98) u116 116),Z160,Z160⟩,⟨Z1371,(R (R Z7420 u77 77) u83 83),Z1371,Z1371⟩,(R u50 (R u49 Z2525 49) 50),Z3826⟩,⟨⟨(R u1 Z408 1),(R Z7026 u116 116),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1572,(R (R Z7529 u82 82) u98 98),Z1572,Z1572⟩,Z2959,Z4178⟩,⟨⟨Z637,(R (R Z7192 u77 77) u98 98),Z637,Z637⟩,⟨(R Z1920 u117 117),(R (R Z7620 u83 83) u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3234,Z4536⟩,⟨⟨Z1095,(R (R Z7297 u77 77) u98 98),Z1095,Z1095⟩,⟨Z2200,(R Z7762 u98 98),Z2200,Z2200⟩,Z3506,Z5491⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6902 u77 77),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1424 32),(R (R Z7450 u77 77) u98 98),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2734,Z3872⟩,⟨⟨Z466,(R Z7075 u77 77),Z466,Z466⟩,⟨(R u96 Z1608 96),(R Z7545 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3018,Z4262⟩,⟨⟨Z724,(R Z7213 u82 82),Z724,Z724⟩,⟨Z1989,(R Z7703 u89 89),Z1989,Z1989⟩,Z3322,Z4618⟩,⟨⟨(R u21 Z1159 21),(R (R Z7322 u83 83) u98 98),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2243 48),(R Z7784 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3613,(R Z6347 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6742 u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1236 96),(R Z7364 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 (R u110 Z2375 110) 112),(R Z7821 u116 116),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3670⟩,⟨⟨Z289,(R (R Z6953 u82 82) u116 116),Z289,Z289⟩,⟨(R u21 Z1481 21),(R Z7488 u77 77),(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R (R Z2810 u51 51) u53 53),Z4042⟩,⟨⟨Z538,(R Z7128 u98 98),Z538,Z538⟩,⟨(R Z1734 u33 33),(R Z7565 u82 82),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z3109,Z4378⟩,⟨⟨(R u50 Z903 50),(R Z7249 u98 98),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u48 Z2050 48),(R Z7732 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3417,Z4722⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6801 u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,(R (R Z7403 u77 77) u82 82),Z1317,Z1317⟩,(R u48 Z2408 48),Z3756⟩,⟨⟨(R Z347 u67 67),(R Z6993 u98 98),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1532 32),(R (R Z7517 u82 82) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2870,Z4142⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7160 u116 116),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1844,(R (R Z7596 u83 83) u98 98),Z1844,Z1844⟩,(R Z3182 u46 46),Z4478⟩,⟨⟨Z1005,Z7270,Z1005,Z1005⟩,⟨Z2146,(R Z7749 u98 98),Z2146,Z2146⟩,Z3455,Z5242⟩⟩,⟨⟨⟨Z185,(R Z6847 u98 98),Z185,Z185⟩,⟨Z1375,(R (R Z7437 u77 77) u89 89),Z1375,Z1375⟩,(R u50 (R u49 Z2529 49) 50),Z3852⟩,⟨⟨(R u1 Z417 1),Z7037,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1578 32),(R (R Z7533 u82 82) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2965,Z4202⟩,⟨⟨Z643,(R Z7199 u77 77),Z643,Z643⟩,⟨Z1930,(R (R Z7688 u89 89) u98 98),Z1930,Z1930⟩,Z3252,Z4550⟩,⟨⟨(R u21 Z1102 21),(R Z7306 u77 77),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2209,(R Z7767 u98 98),Z2209,Z2209⟩,Z3521,Z5658⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6912,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1431 32),(R Z7454 u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2749,Z3876⟩,⟨⟨Z477,(R (R Z7085 u82 82) u98 98),Z477,Z477⟩,⟨(R u96 Z1645 96),(R Z7549 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3032,Z4294⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R Z7219 u83 83),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z2001,(R Z7708 u89 89),Z2001,Z2001⟩,Z3326,Z4654⟩,⟨⟨Z1167,(R (R Z7343 u89 89) u98 98),Z1167,Z1167⟩,⟨(R u48 Z2255 48),Z7795,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3617,(R Z6391 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6758 u116 116),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z7374,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u110 Z2385 110) 112),(R Z7834 u116 116),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3680⟩,⟨⟨(R Z298 u66 66),(R Z6957 u82 82),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u21 Z1486 21),(R (R Z7493 u82 82) u83 83),(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2822,Z4070⟩,⟨⟨(R Z559 u67 67),(R Z7132 u98 98),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z7581 u83 83) u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R (R Z3130 u53 53) u57 57),Z4414⟩,⟨⟨Z944,(R Z7253 u98 98),Z944,Z944⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7736 u98 98),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3428,Z5060⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6808 u83 83) u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1352,(R (R Z7407 u77 77) u82 82),Z1352,Z1352⟩,(R u113 Z2512 113),Z3761⟩,⟨⟨Z353,(R Z6998 u98 98),Z353,Z353⟩,⟨(R u96 Z1546 96),(R (R Z7521 u82 82) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2921 113),Z4154⟩,⟨⟨Z625,(R Z7174 u82 82),Z625,Z625⟩,⟨Z1871,(R Z7608 u83 83),Z1871,Z1871⟩,(R u110 Z3192 110),Z4496⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R Z7279 u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R Z2162 u46 46),(R Z7753 u98 98),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3462,Z5265⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6863 u116 116),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1381,(R (R Z7442 u77 77) u89 89),Z1381,Z1381⟩,(R u113 Z2612 113),Z3860⟩,⟨⟨(R u1 Z424 1),(R Z7047 u116 116),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1600 96),(R Z7537 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2993 u114 114),Z4218⟩,⟨⟨Z677,(R (R Z7205 u82 82) u98 98),Z677,Z677⟩,⟨(R Z1948 u46 46),(R (R Z7692 u89 89) u98 98),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u48 (R u32 Z3274 32) 48),Z4584⟩,⟨⟨Z1137,(R Z7311 u82 82),Z1137,Z1137⟩,⟨Z2229,Z7772,Z2229,Z2229⟩,Z3531,(R Z5975 u82 82)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6927,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1445 96),(R Z7463 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u50 Z2753 50),Z3880⟩,⟨⟨Z484,(R (R Z7089 u82 82) u116 116),Z484,Z484⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7553 u82 82) u116 116),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3051,Z4326⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7224 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2022,(R (R Z7712 u89 89) u116 116),Z2022,Z2022⟩,Z3335,Z4668⟩,⟨⟨Z1201,(R Z7349 u89 89),Z1201,Z1201⟩,⟨Z2308,Z7800,Z2308,Z2308⟩,Z3637,(R Z6529 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6716 u77 77),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1215 32),(R (R Z7356 u98 98) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2316 u46 46),Z7809,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3649⟩,⟨⟨Z263,(R Z6941 u77 77),Z263,Z263⟩,⟨(R u96 Z1456 96),(R (R Z7474 u77 77) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2782 u114 114) u117 117),Z3986⟩,⟨⟨(R Z510 u66 66),(R (R Z7097 u83 83) u98 98),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u50 Z1724 50),(R Z7558 u82 82),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z3078,Z4346⟩,⟨⟨(R u50 Z896 50),(R (R Z7242 u89 89) u116 116),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u48 Z2032 48),(R (R Z7718 u89 89) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3384,Z4692⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6783 u77 77) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z7386 u116 116),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u112 (R u110 Z2390 110) 112),Z3704⟩,⟨⟨Z323,(R Z6968 u83 83),Z323,Z323⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z7499 u82 82) u83 83),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R Z2836 u117 117),Z4102⟩,⟨⟨Z587,Z7138,Z587,Z587⟩,⟨(R Z1817 u67 67),(R (R Z7589 u83 83) u98 98),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z3153 u117 117),Z4442⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z7259 u116 116),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z2130,(R (R Z7742 u98 98) u116 116),Z2130,Z2130⟩,Z3445,Z5100⟩⟩,⟨⟨⟨Z154,(R Z6838 u89 89),Z154,Z154⟩,⟨Z1360,(R (R Z7415 u77 77) u83 83),Z1360,Z1360⟩,(R (R (R u113 Z2521 113) u114 114) u117 117),Z3823⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z7011,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1558 96),(R (R Z7526 u82 82) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2936 113),Z4166⟩,⟨⟨Z632,(R Z7182 u116 116),Z632,Z632⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7615 u83 83),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3222,Z4526⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z7291,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z7758 u98 98) u116 116),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3501,Z5441⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6891 u98 98),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1413,(R (R (R Z7447 u77 77) u98 98) u116 116),Z1413,Z1413⟩,Z2646,Z3869⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z7062 u116 116),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1605 96),(R Z7542 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3005,Z4246⟩,⟨⟨(R u110 Z715 110),(R Z7210 u82 82),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u110 Z1970 110),(R (R Z7699 u89 89) u116 116),(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3319,Z4610⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7317 u82 82),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7781,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3561,(R (R Z6307 u77 77) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6725 u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z1229 96),(R Z7360 u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u110 Z2329 110),Z7817,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3665⟩,⟨⟨Z269,(R (R Z6949 u82 82) u98 98),Z269,Z269⟩,⟨(R u21 Z1474 21),(R Z7480 u77 77),(R u21 Z1474 21),(R u21 Z1474 21)⟩,Z2797,Z4014⟩,⟨⟨Z533,(R (R Z7118 u89 89) u98 98),Z533,Z533⟩,⟨(R u50 Z1729 50),(R Z7562 u82 82),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R (R (R Z3104 u108 108) u116 116) u128 128),Z4362⟩,⟨⟨Z900,(R Z7246 u89 89),Z900,Z900⟩,⟨(R u48 Z2045 48),(R Z7724 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3393,Z4706⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6798 u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1313,(R (R (R Z7400 u77 77) u82 82) u89 89),Z1313,Z1313⟩,(R u48 Z2405 48),Z3716⟩,⟨⟨Z335,(R Z6989 u89 89),Z335,Z335⟩,⟨(R u32 Z1522 32),(R (R Z7514 u82 82) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2864,Z4130⟩,⟨⟨Z593,Z7155,Z593,Z593⟩,⟨Z1822,(R (R Z7593 u83 83) u98 98),Z1822,Z1822⟩,Z3163,Z4458⟩,⟨⟨Z992,Z7267,Z992,Z992⟩,⟨Z2136,(R Z7746 u98 98),Z2136,Z2136⟩,Z3451,Z5211⟩⟩,⟨⟨⟨Z161,(R Z6843 u98 98),Z161,Z161⟩,⟨Z1372,(R (R Z7422 u77 77) u83 83),Z1372,Z1372⟩,(R u50 (R u49 Z2526 49) 50),Z3827⟩,⟨⟨(R u1 Z411 1),Z7028,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1573 32),(R (R Z7530 u82 82) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2962,Z4182⟩,⟨⟨Z638,(R Z7194 u77 77),Z638,Z638⟩,⟨(R Z1922 u117 117),(R (R Z7622 u83 83) u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3235,Z4538⟩,⟨⟨(R u21 Z1096 21),(R Z7300 u77 77),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2203,(R Z7764 u98 98),Z2203,Z2203⟩,Z3510,Z5492⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z6903 u82 82),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1425 32),(R (R Z7451 u77 77) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u50 Z2746 50),Z3873⟩,⟨⟨Z471,(R Z7079 u77 77),Z471,Z471⟩,⟨(R u32 Z1642 32),(R (R Z7546 u82 82) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z3023 u51 51) u57 57),Z4270⟩,⟨⟨Z735,(R Z7214 u82 82),Z735,Z735⟩,⟨Z1990,(R Z7705 u89 89),Z1990,Z1990⟩,Z3323,Z4630⟩,⟨⟨(R u21 Z1160 21),(R Z7323 u83 83),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2247 48),(R Z7785 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3614,(R (R Z6359 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6747,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1238 96),Z7370,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 (R u110 Z2376 110) 112),Z7824,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3672⟩,⟨⟨(R Z294 u66 66),(R Z6954 u82 82),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u21 Z1483 21),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R (R Z2813 u51 51) u53 53),Z4050⟩,⟨⟨Z544,(R Z7129 u98 98),Z544,Z544⟩,⟨Z1765,(R Z7566 u82 82),Z1765,Z1765⟩,Z3115,Z4386⟩,⟨⟨(R Z904 u17 17),(R Z7250 u98 98),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z2083,(R Z7733 u98 98),Z2083,Z2083⟩,Z3418,Z4730⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6802 u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1321,(R (R Z7404 u77 77) u82 82),Z1321,Z1321⟩,(R u48 Z2409 48),Z3758⟩,⟨⟨(R Z348 u67 67),(R Z6994 u98 98),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1533 32),(R (R Z7518 u82 82) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2890 u104 104) u128 128),Z4146⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z7161 u116 116),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R Z7599 u83 83) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,(R Z3184 u46 46),Z4486⟩,⟨⟨Z1015,(R Z7272 u116 116),Z1015,Z1015⟩,⟨Z2156,(R Z7750 u98 98),Z2156,Z2156⟩,Z3456,Z5247⟩⟩,⟨⟨⟨Z186,Z6856,Z186,Z186⟩,⟨Z1376,(R (R (R Z7438 u77 77) u89 89) u116 116),Z1376,Z1376⟩,(R u50 (R u49 Z2530 49) 50),Z3854⟩,⟨⟨(R u1 Z420 1),(R Z7039 u82 82),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1579 32),(R Z7534 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u50 Z2966 50),Z4210⟩,⟨⟨Z644,(R Z7201 u77 77),Z644,Z644⟩,⟨Z1931,(R (R Z7689 u89 89) u98 98),Z1931,Z1931⟩,(R (R Z3260 u111 111) u128 128),Z4568⟩,⟨⟨(R u21 Z1105 21),(R (R Z7307 u82 82) u83 83),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2211,(R Z7768 u98 98),Z2211,Z2211⟩,Z3522,Z5718⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z6916,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1432 32),(R (R Z7455 u77 77) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2750,Z3877⟩,⟨⟨Z478,(R Z7086 u82 82),Z478,Z478⟩,⟨(R u96 Z1648 96),(R Z7550 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3035,Z4306⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z7220 u83 83),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨Z2015,(R Z7709 u89 89),Z2015,Z2015⟩,Z3327,Z4658⟩,⟨⟨Z1194,(R Z7345 u89 89),Z1194,Z1194⟩,⟨(R u48 Z2261 48),Z7796,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3618,(R Z6397 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6765 u82 82),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1247 96),Z7375,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 (R u110 Z2386 110) 112),(R Z7839 u116 116),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3688⟩,⟨⟨Z300,(R Z6958 u82 82),Z300,Z300⟩,⟨Z1489,(R (R Z7494 u82 82) u83 83),Z1489,Z1489⟩,Z2823,Z4078⟩,⟨⟨(R Z560 u67 67),(R Z7133 u98 98),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1796,(R (R (R Z7582 u83 83) u89 89) u116 116),Z1796,Z1796⟩,(R (R Z3131 u53 53) u57 57),Z4422⟩,⟨⟨Z953,(R Z7254 u98 98),Z953,Z953⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7737 u98 98),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3430,Z5062⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6812 u83 83) u116 116),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z7408 u77 77) u82 82),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u113 Z2513 113),Z3763⟩,⟨⟨Z377,(R Z6999 u98 98),Z377,Z377⟩,⟨(R u96 Z1547 96),(R (R Z7522 u82 82) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2924 113),Z4156⟩,⟨⟨Z627,(R Z7177 u89 89),Z627,Z627⟩,⟨Z1873,(R Z7609 u83 83),Z1873,Z1873⟩,(R u110 Z3194 110),Z4506⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z7280 u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u110 Z2168 110),(R (R Z7754 u98 98) u116 116),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3467,Z5266⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6868,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z7443 u77 77) u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u113 Z2613 113),Z3861⟩,⟨⟨(R u1 Z426 1),Z7050,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1601 96),(R Z7538 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2994 u114 114),Z4220⟩,⟨⟨Z692,(R Z7206 u82 82),Z692,Z692⟩,⟨(R Z1950 u46 46),(R (R Z7693 u89 89) u98 98),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u48 (R u32 Z3280 32) 48),Z4594⟩,⟨⟨Z1141,(R Z7312 u82 82),Z1141,Z1141⟩,⟨Z2230,Z7774,Z2230,Z2230⟩,Z3555,Z5997⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z6932 u77 77) u82 82),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1446 96),(R Z7465 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2754,Z3881⟩,⟨⟨Z497,(R Z7091 u82 82),Z497,Z497⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7554 u82 82) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3052,Z4330⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7238 u89 89) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7714 u89 89),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3337,Z4674⟩,⟨⟨(R u32 Z1203 32),(R Z7351 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2312,Z7801,Z2312,Z2312⟩,Z3639,(R Z6541 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6717 u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1216 32),(R Z7357 u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2318 u46 46),Z7814,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3651⟩,⟨⟨Z264,(R Z6945 u77 77),Z264,Z264⟩,⟨(R u96 Z1457 96),(R (R Z7475 u77 77) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R Z2785 u114 114) u117 117),Z3990⟩,⟨⟨Z512,(R Z7099 u83 83),Z512,Z512⟩,⟨Z1725,(R Z7559 u82 82),Z1725,Z1725⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4350⟩,⟨⟨Z897,(R Z7243 u89 89),Z897,Z897⟩,⟨(R u48 Z2035 48),(R (R Z7719 u89 89) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3385,Z4694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6793 u82 82) u83 83),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z7387 u116 116),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u110 Z2399 110),Z3706⟩,⟨⟨Z326,(R (R Z6982 u89 89) u98 98),Z326,Z326⟩,⟨Z1519,(R (R Z7500 u82 82) u83 83),Z1519,Z1519⟩,(R Z2839 u117 117),Z4114⟩,⟨⟨Z588,Z7145,Z588,Z588⟩,⟨Z1818,(R (R Z7590 u83 83) u98 98),Z1818,Z1818⟩,(R Z3156 u117 117),Z4446⟩,⟨⟨Z989,Z7262,Z989,Z989⟩,⟨Z2133,(R Z7743 u98 98),Z2133,Z2133⟩,Z3446,Z5116⟩⟩,⟨⟨⟨Z157,(R Z6839 u98 98),Z157,Z157⟩,⟨Z1362,(R (R Z7416 u77 77) u83 83),Z1362,Z1362⟩,(R u50 (R u49 Z2523 49) 50),Z3824⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z7017,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1559 96),(R (R Z7527 u82 82) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2946,Z4170⟩,⟨⟨Z633,(R (R Z7188 u77 77) u82 82),Z633,Z633⟩,⟨(R Z1918 u117 117),(R Z7617 u83 83),(R Z1918 u117 117),(R Z1918 u117 117)⟩,Z3225,Z4530⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R Z7293 u77 77) u82 82),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2189,(R Z7760 u98 98),Z2189,Z2189⟩,Z3503,Z5455⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z6896,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1418 32),(R (R Z7448 u77 77) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2647,Z3870⟩,⟨⟨Z459,(R (R Z7068 u77 77) u82 82),Z459,Z459⟩,⟨(R u96 Z1606 96),(R Z7543 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3006,Z4248⟩,⟨⟨(R u110 Z716 110),(R Z7211 u82 82),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1977,(R Z7701 u89 89),Z1977,Z1977⟩,Z3320,Z4614⟩,⟨⟨Z1148,(R Z7318 u82 82),Z1148,Z1148⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7782 u116 116),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3572,(R (R Z6311 u77 77) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6734 u82 82),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u96 Z1232 96),(R Z7361 u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2338,(R Z7819 u116 116),Z2338,Z2338⟩,Z3666⟩,⟨⟨Z275,(R Z6950 u82 82),Z275,Z275⟩,⟨(R u21 Z1477 21),(R Z7482 u77 77),(R u21 Z1477 21),(R u21 Z1477 21)⟩,Z2807,Z4022⟩,⟨⟨Z534,(R Z7123 u89 89),Z534,Z534⟩,⟨(R u50 Z1731 50),(R Z7563 u82 82),(R u50 Z1731 50),(R u50 Z1731 50)⟩,Z3105,Z4366⟩,⟨⟨(R u50 Z901 50),(R Z7247 u89 89),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u48 Z2047 48),(R Z7726 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3395,Z4708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6799 u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1315,(R (R (R Z7401 u77 77) u82 82) u98 98),Z1315,Z1315⟩,(R u48 Z2406 48),Z3733⟩,⟨⟨Z336,(R Z6991 u89 89),Z336,Z336⟩,⟨(R u32 Z1523 32),(R (R Z7515 u82 82) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2865,Z4134⟩,⟨⟨Z599,(R Z7158 u116 116),Z599,Z599⟩,⟨Z1828,(R (R Z7594 u83 83) u98 98),Z1828,Z1828⟩,(R Z3179 u46 46),Z4462⟩,⟨⟨Z993,Z7268,Z993,Z993⟩,⟨Z2144,(R Z7747 u98 98),Z2144,Z2144⟩,Z3452,Z5217⟩⟩,⟨⟨⟨Z164,(R Z6844 u98 98),Z164,Z164⟩,⟨Z1373,(R (R (R Z7434 u77 77) u89 89) u98 98),Z1373,Z1373⟩,(R u50 (R u49 Z2527 49) 50),Z3829⟩,⟨⟨(R u1 Z414 1),Z7030,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1575 32),(R Z7531 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u50 Z2963 50),Z4186⟩,⟨⟨Z639,(R Z7195 u77 77),Z639,Z639⟩,⟨(R Z1923 u117 117),(R Z7624 u83 83),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3236,Z4542⟩,⟨⟨(R u21 Z1100 21),(R (R Z7301 u77 77) u116 116),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2204,(R Z7765 u98 98),Z2204,Z2204⟩,Z3517,Z5506⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6907 u98 98),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1426 32),(R (R Z7452 u77 77) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u50 Z2747 50),Z3874⟩,⟨⟨Z472,(R (R Z7082 u82 82) u83 83),Z472,Z472⟩,⟨(R u96 Z1643 96),(R Z7547 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z3025 u51 51) u57 57),Z4278⟩,⟨⟨Z747,(R (R Z7216 u83 83) u89 89),Z747,Z747⟩,⟨Z1993,(R (R Z7706 u89 89) u116 116),Z1993,Z1993⟩,Z3324,Z4642⟩,⟨⟨(R u21 Z1161 21),(R Z7324 u83 83),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2253 48),(R Z7786 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3615,(R (R Z6363 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6750 u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1241 96),(R Z7371 u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 (R u110 Z2377 110) 112),Z7827,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3674⟩,⟨⟨(R Z295 u66 66),(R Z6955 u82 82),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u21 Z1484 21),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2819,Z4058⟩,⟨⟨Z545,(R Z7130 u98 98),Z545,Z545⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R (R Z7578 u83 83) u89 89) u98 98),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3121,Z4394⟩,⟨⟨Z941,(R (R Z7251 u98 98) u116 116),Z941,Z941⟩,⟨Z2084,(R Z7734 u98 98),Z2084,Z2084⟩,Z3424,Z4732⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6804 u82 82),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,(R (R (R Z7405 u77 77) u82 82) u116 116),Z1327,Z1327⟩,(R u48 Z2411 48),Z3759⟩,⟨⟨(R Z349 u67 67),(R (R Z6995 u98 98) u116 116),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1534 32),(R (R Z7519 u82 82) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R (R Z2891 u104 104) u116 116) u128 128),Z4150⟩,⟨⟨Z621,Z7163,Z621,Z621⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z7605 u83 83),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z3189,Z4492⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z7273,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z2157 u46 46),(R Z7751 u98 98),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3458,Z5253⟩⟩,⟨⟨⟨Z187,(R Z6857 u116 116),Z187,Z187⟩,⟨Z1378,(R (R Z7439 u77 77) u89 89),Z1378,Z1378⟩,(R u50 (R u49 Z2531 49) 50),Z3856⟩,⟨⟨(R u1 Z421 1),(R Z7042 u89 89),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1582 32),(R Z7535 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2985,Z4212⟩,⟨⟨Z671,(R (R Z7202 u82 82) u83 83),Z671,Z671⟩,⟨Z1934,(R (R Z7690 u89 89) u98 98),Z1934,Z1934⟩,(R (R Z3261 u111 111) u128 128),Z4570⟩,⟨⟨Z1114,(R (R Z7309 u82 82) u89 89),Z1114,Z1114⟩,⟨Z2212,Z7769,Z2212,Z2212⟩,Z3524,Z5733⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6918 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1440 96),(R Z7460 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u50 Z2751 50),Z3878⟩,⟨⟨Z479,(R Z7087 u82 82),Z479,Z479⟩,⟨(R u96 Z1649 96),(R Z7551 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3042,Z4314⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R (R Z7221 u83 83) u116 116),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z2016,(R Z7710 u89 89),Z2016,Z2016⟩,Z3328,Z4662⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7346 u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2295,(R Z7797 u116 116),Z2295,Z2295⟩,Z3619,(R (R Z6405 u83 83) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6769 u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1255,(R Z7377 u116 116),Z1255,Z1255⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z7840 u116 116),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3699⟩,⟨⟨Z308,(R (R Z6960 u83 83) u89 89),Z308,Z308⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z7495 u82 82) u83 83) u116 116),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z2833,Z4080⟩,⟨⟨(R Z562 u67 67),(R Z7134 u98 98),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1808,(R (R Z7583 u83 83) u89 89),Z1808,Z1808⟩,Z3144,Z4426⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7255 u98 98),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z7739 u98 98),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3433,Z5073⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6829 u89 89) u98 98),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z7409 u77 77) u82 82),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u113 Z2514 113),Z3764⟩,⟨⟨Z378,(R Z7000 u98 98),Z378,Z378⟩,⟨(R u96 Z1549 96),(R (R Z7523 u82 82) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2927 113),Z4158⟩,⟨⟨Z628,(R Z7178 u98 98),Z628,Z628⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7610 u83 83),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u110 Z3201 110),Z4514⟩,⟨⟨(R u21 Z1044 21),(R Z7281 u116 116),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u110 Z2169 110),(R (R Z7755 u98 98) u116 116),(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3488,Z5267⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6869 u116 116),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z7444 u77 77) u98 98),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u113 Z2615 113),Z3863⟩,⟨⟨(R u65 Z434 65),(R Z7054 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1602 96),(R Z7539 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2997 u114 114),Z4228⟩,⟨⟨(R Z694 u46 46),(R Z7207 u82 82),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u110 Z1958 110),(R (R Z7694 u89 89) u98 98),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u48 (R u32 Z3283 32) 48),Z4600⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7313 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2231,Z7775,Z2231,Z2231⟩,Z3557,(R Z6193 u98 98)⟩⟩,⟨⟨⟨Z247,(R (R Z6935 u77 77) u89 89),Z247,Z247⟩,⟨(R u96 Z1450 96),(R Z7469 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2775,Z3886⟩,⟨⟨Z501,(R Z7092 u82 82),Z501,Z501⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7555 u82 82) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3054,Z4334⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7239 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7715 u89 89),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3339,Z4676⟩,⟨⟨(R u32 Z1206 32),(R Z7353 u98 98),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2313,(R Z7804 u116 116),Z2313,Z2313⟩,Z3641,(R Z6557 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6721 u98 98),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1219 32),(R Z7358 u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u110 Z2326 110),Z7815,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3656⟩,⟨⟨Z266,(R (R Z6946 u82 82) u83 83),Z266,Z266⟩,⟨(R u96 Z1458 96),(R (R Z7476 u77 77) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2787,Z3998⟩,⟨⟨Z518,(R (R Z7101 u83 83) u116 116),Z518,Z518⟩,⟨(R u50 Z1726 50),(R Z7560 u82 82),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R (R Z3101 u108 108) u128 128),Z4354⟩,⟨⟨(R u50 Z898 50),(R Z7244 u89 89),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u48 Z2041 48),(R (R Z7720 u89 89) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3388,Z4698⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6795 u82 82) u89 89),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,Z7395,Z1307,Z1307⟩,(R u48 Z2402 48),Z3708⟩,⟨⟨Z328,(R (R Z6986 u89 89) u116 116),Z328,Z328⟩,⟨(R u32 Z1520 32),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2840,Z4122⟩,⟨⟨Z590,(R Z7146 u116 116),Z590,Z590⟩,⟨Z1819,(R (R (R Z7591 u83 83) u98 98) u116 116),Z1819,Z1819⟩,(R Z3157 u117 117),Z4450⟩,⟨⟨Z990,Z7265,Z990,Z990⟩,⟨Z2134,(R Z7744 u98 98),Z2134,Z2134⟩,Z3447,Z5122⟩⟩,⟨⟨⟨Z158,(R Z6840 u98 98),Z158,Z158⟩,⟨Z1363,(R (R (R Z7417 u77 77) u83 83) u116 116),Z1363,Z1363⟩,(R u50 (R u49 Z2524 49) 50),Z3825⟩,⟨⟨Z406,(R Z7024 u116 116),Z406,Z406⟩,⟨(R u96 Z1560 96),(R (R Z7528 u82 82) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2958,Z4174⟩,⟨⟨Z634,(R (R Z7191 u77 77) u89 89),Z634,Z634⟩,⟨Z1919,(R (R Z7619 u83 83) u116 116),Z1919,Z1919⟩,Z3226,Z4534⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z7296 u77 77) u89 89),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2191,(R Z7761 u98 98),Z2191,Z2191⟩,Z3505,Z5459⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6897,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1420 32),(R (R Z7449 u77 77) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2648,Z3871⟩,⟨⟨Z465,(R (R Z7072 u77 77) u98 98),Z465,Z465⟩,⟨(R u96 Z1607 96),(R Z7544 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3009,Z4254⟩,⟨⟨(R u110 Z717 110),(R Z7212 u82 82),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1978,(R Z7702 u89 89),Z1978,Z1978⟩,Z3321,Z4616⟩,⟨⟨(R u21 Z1149 21),(R Z7319 u82 82),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2241 u111 111),(R Z7783 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3591,(R Z6345 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6738 u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1235 96),Z7362,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z7820 u116 116),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,Z3668⟩,⟨⟨Z287,(R Z6951 u82 82),Z287,Z287⟩,⟨(R u21 Z1480 21),(R Z7487 u77 77),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R (R Z2809 u51 51) u53 53),Z4030⟩,⟨⟨Z536,(R Z7125 u89 89),Z536,Z536⟩,⟨(R u50 Z1732 50),(R Z7564 u82 82),(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z3108,Z4370⟩,⟨⟨(R u50 Z902 50),(R Z7248 u98 98),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u48 Z2048 48),(R Z7731 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3412,Z4714⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6800 u82 82) u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1316,(R (R Z7402 u77 77) u82 82),Z1316,Z1316⟩,(R u48 Z2407 48),Z3741⟩,⟨⟨Z341,(R Z6992 u98 98),Z341,Z341⟩,⟨(R u32 Z1531 32),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2866,Z4138⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z7159 u116 116),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1834,(R (R Z7595 u83 83) u98 98),Z1834,Z1834⟩,(R Z3181 u46 46),Z4470⟩,⟨⟨Z999,Z7269,Z999,Z999⟩,⟨Z2145,(R (R Z7748 u98 98) u116 116),Z2145,Z2145⟩,Z3454,Z5236⟩⟩,⟨⟨⟨Z184,(R Z6846 u98 98),Z184,Z184⟩,⟨Z1374,(R (R Z7436 u77 77) u89 89),Z1374,Z1374⟩,(R u50 (R u49 Z2528 49) 50),Z3830⟩,⟨⟨(R u1 Z415 1),Z7035,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1576 32),(R Z7532 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u50 Z2964 50),Z4194⟩,⟨⟨Z640,(R Z7197 u77 77),Z640,Z640⟩,⟨Z1924,(R Z7626 u83 83),Z1924,Z1924⟩,Z3248,Z4546⟩,⟨⟨(R u21 Z1101 21),(R Z7304 u77 77),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2205,(R Z7766 u98 98),Z2205,Z2205⟩,Z3519,Z5603⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z6909,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1430 32),(R Z7453 u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2748,Z3875⟩,⟨⟨Z475,(R (R Z7084 u82 82) u89 89),Z475,Z475⟩,⟨(R u96 Z1644 96),(R Z7548 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3031,Z4286⟩,⟨⟨Z749,(R (R Z7217 u83 83) u98 98),Z749,Z749⟩,⟨Z1996,(R Z7707 u89 89),Z1996,Z1996⟩,Z3325,Z4652⟩,⟨⟨(R u21 Z1164 21),(R (R Z7326 u83 83) u116 116),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2254 48),Z7793,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3616,(R Z6389 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6754 u98 98),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1242 96),Z7373,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 (R u110 Z2378 110) 112),Z7831,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3675⟩,⟨⟨(R Z296 u66 66),(R Z6956 u82 82),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1485,(R (R Z7492 u82 82) u83 83),Z1485,Z1485⟩,Z2821,Z4062⟩,⟨⟨Z548,(R (R Z7131 u98 98) u116 116),Z548,Z548⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7580 u83 83) u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R (R Z3127 u53 53) u57 57),Z4402⟩,⟨⟨Z942,(R Z7252 u98 98),Z942,Z942⟩,⟨Z2090,(R (R Z7735 u98 98) u116 116),Z2090,Z2090⟩,Z3427,Z5058⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6805 u82 82),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1349,(R (R Z7406 u77 77) u82 82),Z1349,Z1349⟩,(R u48 (R Z2471 u46 46) 48),Z3760⟩,⟨⟨(R Z352 u67 67),(R Z6996 u98 98),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1535 32),(R (R Z7520 u82 82) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),Z4152⟩,⟨⟨Z622,(R Z7173 u77 77),Z622,Z622⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R Z7606 u83 83) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,(R u110 Z3190 110),Z4494⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z7275,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R Z2159 u46 46),(R Z7752 u98 98),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3460,Z5261⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6862,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1380,(R (R Z7441 u77 77) u89 89),Z1380,Z1380⟩,(R u50 (R u49 Z2532 49) 50),Z3859⟩,⟨⟨(R u1 Z423 1),(R Z7043 u98 98),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1599 96),(R Z7536 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2988,Z4216⟩,⟨⟨Z676,(R (R Z7204 u82 82) u89 89),Z676,Z676⟩,⟨Z1943,(R (R (R Z7691 u89 89) u98 98) u116 116),Z1943,Z1943⟩,(R (R Z3262 u111 111) u128 128),Z4582⟩,⟨⟨Z1121,(R (R Z7310 u82 82) u98 98),Z1121,Z1121⟩,⟨Z2214,(R Z7770 u116 116),Z2214,Z2214⟩,Z3525,Z5745⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6922 u98 98),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1444 96),(R (R Z7462 u77 77) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u50 Z2752 50),Z3879⟩,⟨⟨Z481,(R Z7088 u82 82),Z481,Z481⟩,⟨(R u96 Z1652 96),(R (R Z7552 u82 82) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3044,Z4318⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7222 u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2019,(R Z7711 u89 89),Z2019,Z2019⟩,Z3333,Z4666⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z7347 u89 89) u116 116),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2307,Z7799,Z2307,Z2307⟩,Z3620,(R (R Z6407 u83 83) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1275 u17 17),(R Z7384 u116 116),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z7842 u116 116),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3701⟩,⟨⟨Z310,(R (R Z6961 u83 83) u98 98),Z310,Z310⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7497 u82 82) u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R Z2834 u117 117),Z4086⟩,⟨⟨(R Z564 u67 67),(R Z7135 u98 98),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1814 u67 67),(R (R Z7585 u83 83) u89 89),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z3147,Z4430⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z7256 u98 98),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z2110,(R Z7740 u98 98),Z2110,Z2110⟩,Z3434,Z5090⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6830 u89 89),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z7410 u77 77) u82 82),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u113 Z2518 113),Z3820⟩,⟨⟨Z379,Z7001,Z379,Z379⟩,⟨(R u96 Z1556 96),(R (R Z7524 u82 82) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2930 113),Z4162⟩,⟨⟨Z630,Z7180,Z630,Z630⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7611 u83 83),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3202,Z4518⟩,⟨⟨(R u21 Z1056 21),Z7284,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2172,(R (R Z7756 u98 98) u116 116),Z2172,Z2172⟩,Z3495,Z5436⟩⟩,⟨⟨⟨Z194,(R Z6873 u116 116),Z194,Z194⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z7445 u77 77) u98 98),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R (R Z2626 u83 83) u116 116),Z3866⟩,⟨⟨(R u65 Z441 65),(R Z7058 u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1603 96),(R (R Z7540 u82 82) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2998 u114 114),Z4232⟩,⟨⟨(R Z695 u46 46),(R Z7208 u82 82),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u110 Z1959 110),(R (R Z7695 u89 89) u98 98),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u48 (R u32 Z3284 32) 48),Z4602⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z7314 u82 82) u116 116),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2235,(R Z7776 u116 116),Z2235,Z2235⟩,Z3559,Z6205⟩⟩,⟨⟨⟨Z261,(R (R Z6936 u77 77) u98 98),Z261,Z261⟩,⟨(R u96 Z1451 96),(R Z7471 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2776,Z3974⟩,⟨⟨(R Z506 u66 66),(R Z7093 u82 82),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7556 u82 82) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3075,Z4338⟩,⟨⟨Z894,(R Z7240 u89 89),Z894,Z894⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7716 u89 89),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3352,Z4686⟩,⟨⟨(R u32 Z1210 32),(R Z7354 u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2314,(R Z7805 u116 116),Z2314,Z2314⟩,Z3644,(R Z6605 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24089 ok24089)
