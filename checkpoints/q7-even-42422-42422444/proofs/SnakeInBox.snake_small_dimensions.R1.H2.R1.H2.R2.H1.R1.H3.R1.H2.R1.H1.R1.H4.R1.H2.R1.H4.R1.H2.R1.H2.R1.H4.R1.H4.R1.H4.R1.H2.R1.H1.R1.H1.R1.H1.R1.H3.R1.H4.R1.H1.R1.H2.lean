import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37007 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3490079) (lf 9224119724561060380708) (lf 1138823)) (node (lf 10994736881380318609451) (lf 8043618169236979400728) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 57730333745223) (lf 891801247240732698) (lf 57730333745223) (lf 57730333745223)) (node (lf 14966972575) (lf 82472901722126) (lf 14966972575) (lf 14966972575))) (node (node (lf 43433863667727) (lf 3391829) (lf 9076743931454231822374) (lf 43433863667727)) (node (lf 3288670225) (lf 8043735265026314502172) (lf 3288670225) (lf 3288670225)) (node (lf 1062970472097464516) (lf 909801896485683208) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726059) (lf 8707908115977032499214) (lf 15906726059) (lf 15906726059))) (node (node (lf 84628054252200188107210760) (lf 1135014318145765392) (lf 8707809069770579001418) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 7896134297435675148328) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 9002758780282980319240) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675407239156768820) (lf 127556503011396) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 8191210140627843072142) (lf 7527172381168909221904) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 1056780) (lf 12819325103) (lf 12819325103)) (node (lf 51133398212635) (lf 909809593067159564) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732019261) (lf 8707754997987748134934) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 9076680879959936892964) (lf 13355786375)) (node (lf 24741897609229) (lf 6715326497336932417564) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 945847192018108454) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810593) (lf 7231799294908138962958) (lf 1810593) (lf 1810593))) (node (node (lf 9346855575561) (lf 3195235) (lf 9224254835848416624682) (lf 9346855575561)) (node (lf 12483739828) (lf 6862963501421172195358) (lf 12483739828) (lf 12483739828)) (node (lf 13893198023) (lf 82472499068936) (lf 13893198023) (lf 13893198023)) (node (lf 13429788191944845393964) (lf 134150485868566) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1270064576834289691) (lf 963877535123947578) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 67624193450011) (lf 7600977388355065577518) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003847) (lf 7748524298456525225992) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684412239320891446) (lf 135253487173706) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12080971941) (lf 7895909108658213191704) (lf 12080971941) (lf 12080971941)) (node (lf 1056817) (lf 725162012908371982) (lf 1056817) (lf 1056817)) (node (lf 122610245066907) (lf 882795691481792524) (lf 122610245066907) (lf 122610245066907)) (node (lf 1139544861982818492) (lf 8560027925209495666714) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 8707809048879858073636) (lf 40133852274697)) (node (lf 1062952877965025450) (lf 8043537106642709839900) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1486246157188972619) (lf 891820489163980868) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577781959) (lf 9076536752677232869390) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3506545) (lf 9002956957358282653738) (lf 14161207443)) (node (lf 1098981675520925860) (lf 8043618172535514284062) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448525) (lf 6124994647185017716744) (lf 14027448525) (lf 14027448525)) (node (lf 16175128783) (lf 93469494558756) (lf 16175128783) (lf 16175128783))) (node (node (lf 8043618172539877081226) (lf 7895909104260166680592) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001260044443) (lf 9150548940839411433544) (lf 138001260044443) (lf 138001260044443)) (node (lf 135804116164759) (lf 9076861008551869251592) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445145505848) (lf 6125012669280108625942) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1035927981531652230) (lf 9297870665461944008728) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728707) (lf 10805788698) (lf 1728707) (lf 1728707)) (node (lf 8389369947) (lf 882798990016725004) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 9002776804577094483994) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624500363) (lf 3457353) (lf 7453367402570055188518) (lf 13624500363)) (node (lf 96218744414351) (lf 7896026204447548293148) (lf 96218744414351) (lf 96218744414351)) (node (lf 59929625469003) (lf 1126010968322555978) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835670185) (lf 9076680867865308987406) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 118208171548823) (lf 3506553) (lf 9076707919149887209540) (lf 118208171548823)) (node (lf 16577454263) (lf 8855419026968287068190) (lf 16577454263) (lf 16577454263)) (node (lf 120410953392339) (lf 6125057697579801018376) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132188991536) (lf 129753513033766) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 34636696870935) (lf 7822176171160722800656) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091067) (lf 693629111620550664) (lf 16980091067) (lf 16980091067)) (node (lf 5973286937) (lf 11140382732) (lf 5973286937) (lf 5973286937)) (node (lf 13946297033705294348346) (lf 9224110709665224228886) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 128105521160359) (lf 9297942723055982067736) (lf 128105521160359) (lf 128105521160359)) (node (lf 118211393167559) (lf 16510099574) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832738461) (lf 1044943972181000204) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 9002956948562189631514) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597579) (lf 3227943) (lf 7748398213060121411620) (lf 1597579)) (node (lf 102816082665643) (lf 9150485864056349065240) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 765702107411333156) (lf 57729259970569) (lf 57729259970569)) (node (lf 778321) (lf 93468018163726) (lf 778321) (lf 778321))) (node (node (lf 1216014783430770703) (lf 3539287) (lf 9224416963235979001894) (lf 1216014783430770703)) (node (lf 11879702673) (lf 9298140883638609985564) (lf 11879702673) (lf 11879702673)) (node (lf 44535523139599) (lf 1107960283042775048) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846250187) (lf 9224434964440348983310) (lf 16846250187) (lf 16846250187))) (node (node (lf 972865490711134344) (lf 900827138058944536) (lf 9224471026222716846154) (lf 972865490711134344)) (node (lf 16711622839) (lf 8855401018067335692328) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 7305676339897124077576) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028021) (lf 137452107808836) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 270361) (lf 7600977371862391160848) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 90168610816012) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195803) (lf 747682203089190924) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672121417788) (lf 8560199059796312801302) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208417415) (lf 3506477) (lf 8560181053094384680996) (lf 11208417415)) (node (lf 59926403915789) (lf 7600770212876601507868) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 1107976778603741222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 999920078052524192) (lf 7305604285601620901902) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 44533509398537) (lf 3342691) (lf 8707755008982864412714) (lf 44533509398537)) (node (lf 1482805) (lf 7895990176750040891422) (lf 1482805) (lf 1482805)) (node (lf 13893197967) (lf 93467615510536) (lf 13893197967) (lf 13893197967)) (node (lf 139104127639725) (lf 91269800181786) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 120407060603019) (lf 1080981571400237142) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107355) (lf 8043618184630142189620) (lf 12685107355) (lf 12685107355)) (node (lf 65426780905495) (lf 9076689871766028861448) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130743) (lf 134154512400466) (lf 16712130743) (lf 16712130743))) (node (node (lf 1324087980348211239) (lf 6420178589958019465240) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564849) (lf 765700456868823054) (lf 1564849) (lf 1564849)) (node (lf 120410684874907) (lf 1062939679260966924) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 6272640667264605274138) (lf 2056383) (lf 2056383)))) (node (node (node (lf 110512261177481) (lf 3473729) (lf 9076843009546522525732) (lf 110512261177481)) (node (lf 26941189349391) (lf 7379472334386467536924) (lf 26941189349391) (lf 26941189349391)) (node (lf 120410282221707) (lf 1044942876494856260) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642313) (lf 7231889366900686536718) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1237015) (lf 3309941) (lf 9076897056040585953322) (lf 1237015)) (node (lf 34638307581975) (lf 7600959365160463040542) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432137) (lf 8559964864919107715080) (lf 14027432137) (lf 14027432137)) (node (lf 16174932143) (lf 115459727441956) (lf 16174932143) (lf 16174932143))) (node (node (lf 10478020867438799962124) (lf 6420178585559972954128) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124077) (lf 88519813898248) (lf 4094124077) (lf 4094124077)) (node (lf 8191327264458147414166) (lf 747675606019325964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456441) (lf 9002704744784033169430) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727112241161) (lf 7600833261072361553944) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459212463857270853) (lf 11408850977) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820701) (lf 1062942977795899404) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 7453367395972985421850) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5167521805) (lf 3260747) (lf 9076680881059448520742) (lf 5167521805)) (node (lf 105015105872015) (lf 7600896313666168111132) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 1098993766457311314) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129196200) (lf 8560181040999756775438) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 118208171532423) (lf 3244411) (lf 9224317900536851087428) (lf 118208171532423)) (node (lf 105015642742935) (lf 7379481348182792060968) (lf 105015642742935) (lf 105015642742935)) (node (lf 8043744303020015894674) (lf 7453223270889304653832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177961) (lf 107763548586026) (lf 16175177961) (lf 16175177961))) (node (node (lf 52231030431771) (lf 6420241635954756255760) (lf 52231030431771) (lf 52231030431771)) (node (lf 12684992669) (lf 765700456466169864) (lf 12684992669) (lf 12684992669)) (node (lf 16711885015) (lf 13556596748) (lf 16711885015) (lf 16711885015)) (node (lf 16980598971) (lf 9076545764274534137878) (lf 16980598971) (lf 16980598971))) (node (node (lf 101716168319113) (lf 7896017195049270280216) (lf 101716168319113) (lf 101716168319113)) (node (lf 127007083520135) (lf 891801246972297238) (lf 127007083520135) (lf 127007083520135)) (node (lf 6376087583) (lf 1062960569982205964) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 9003074042152501477402) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 303113) (lf 3424553) (lf 9076563786369625047076) (lf 303113)) (node (lf 102816082649227) (lf 8043708241229526974488) (lf 102816082649227) (lf 102816082649227)) (node (lf 119310502125765) (lf 891802896977936420) (lf 119310502125765) (lf 119310502125765)) (node (lf 1056857) (lf 115458251046926) (lf 1056857) (lf 1056857))) (node (node (lf 113811198828687) (lf 3375457) (lf 9076897053841562697766) (lf 113811198828687)) (node (lf 11879653521) (lf 6715371534432717832222) (lf 11879653521) (lf 11879653521)) (node (lf 12322848423588720623686) (lf 6051171642093026263048) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 68727060930667) (lf 90170020102166) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1269787) (lf 981891931620196380) (lf 9224435001823744327762) (lf 1269787)) (node (lf 12416524441) (lf 7895990184446622285868) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 8707628889501600137224) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138555110105268) (lf 129755660517446) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1319065) (lf 9150512881256066826256) (lf 1319065) (lf 1319065)) (node (lf 1564831) (lf 108862456250380) (lf 1564831) (lf 1564831)) (node (lf 67626072629275) (lf 945840589646282764) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245757) (lf 9224281846451064619030) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1122313) (lf 3391797) (lf 9224263839749136498724) (lf 1122313)) (node (lf 97318390292645) (lf 8855148809891132719132) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 909820594022334506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15705358530) (lf 6272631653468280750094) (lf 15705358530) (lf 15705358530))) (node (node (lf 97316511015049) (lf 3309929) (lf 7748542331546732412970) (lf 97316511015049)) (node (lf 11363716799950966136868) (lf 6863008537417445982238) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8191291231262545068174) (lf 115457848393736) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 111061009776666) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 102815008776331) (lf 6715299469142098378768) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325099) (lf 8043699252721969889338) (lf 12819325099) (lf 12819325099)) (node (lf 135804250415303) (lf 8707773004689676255240) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805189939383) (lf 135255500439656) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100617059377319) (lf 7379409281792660979736) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548449) (lf 945844441963970574) (lf 1548449) (lf 1548449)) (node (lf 8191345281055680184474) (lf 765703198936973324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 8560036932408750424090) (lf 1056893) (lf 1056893)))) (node (node (node (lf 900812294115631238) (lf 3293509) (lf 9224471005331995918372) (lf 900812294115631238)) (node (lf 11142112670088899674126) (lf 6862972507520915324956) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 8043708269824413548682) (lf 1044943972181000225) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361844068098088) (lf 8707628892800135020558) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 47832447049751) (lf 3277175) (lf 7748524331441874059332) (lf 47832447049751)) (node (lf 11437260579666835849238) (lf 7600977379558972555294) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14027399313) (lf 6125012661583527231496) (lf 14027399313) (lf 14027399313)) (node (lf 1892559) (lf 135250937036836) (lf 1892559) (lf 1892559))) (node (node (lf 10478164998020239958028) (lf 7600770206279531741200) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094074909) (lf 91270270689318) (lf 4094074909) (lf 4094074909)) (node (lf 9076798001593970114710) (lf 909805195020582924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 7231862349700968775702) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 89464347826477860678565896) (lf 6862972505321892069400) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 116561655931074) (lf 13154394180) (lf 116561655931074) (lf 116561655931074)) (node (lf 14832853205) (lf 909834881834975244) (lf 14832853205) (lf 14832853205)) (node (lf 3440913) (lf 9002893898167406329882) (lf 3440913) (lf 3440913)))) (node (node (node (lf 3020136461) (lf 3490125) (lf 8707755006783841157158) (lf 3020136461)) (node (lf 7010555477762724118670) (lf 8855274910680699322396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849541) (lf 1126029660020228204) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742795) (lf 9224263827654508593166) (lf 7315742795) (lf 7315742795))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 8707773038774536716358) (lf 7895918115861830975622)) (node (lf 1515577) (lf 7379517376979811090472) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 9002749773083725561864) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 127554758180906) (lf 16175145137) (lf 16175145137))) (node (node (lf 86441664369572614550765582) (lf 7379481334988652527632) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 909815644542287880) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 16375513100) (lf 14564368537) (lf 14564368537)) (node (lf 16846250203) (lf 7748398205363540017174) (lf 16846250203) (lf 16846250203))) (node (node (lf 6789194545579406164104) (lf 7822239225953552613400) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486430125394151096454) (lf 1098966829831716886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14967070935) (lf 1062964968028782604) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 6272640672762163413028) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 565285) (lf 3195179) (lf 7748515306650433257508) (lf 565285)) (node (lf 1053944578930204810) (lf 6198817663272125448220) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128107668906183) (lf 765703206922960934) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827025) (lf 135249460641806) (lf 1827025) (lf 1827025))) (node (node (lf 7600842271574581174410) (lf 3490145) (lf 7453367404769078444074) (lf 7600842271574581174410)) (node (lf 12282405011) (lf 7895963155152276619294) (lf 12282405011) (lf 12282405011)) (node (lf 114912858300559) (lf 7305550239107557474312) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 108861718052886) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 50031738740763) (lf 963877534184423468) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 9298077842039919706156) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 7748515291257270468616) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 115462277578826) (lf 2023543) (lf 2023543))) (node (node (lf 1315079681447624741) (lf 6420169582758764707864) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1056831) (lf 134148203487244) (lf 1056831) (lf 1056831)) (node (lf 121510733439131) (lf 1107970178647539724) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548161054703836) (lf 7231862351899992031258) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2751668233) (lf 3359035) (lf 9002920925262728740900) (lf 2751668233)) (node (lf 130304007577765) (lf 7379454319987958022172) (lf 130304007577765) (lf 130304007577765)) (node (lf 58829979639883) (lf 1098971778372239402) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 7748371179367729233934) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845490254913678) (lf 3285391) (lf 9076707904856236048426) (lf 936845490254913678)) (node (lf 16443220149) (lf 7527109338470707314718) (lf 16443220149) (lf 16443220149)) (node (lf 5436448785) (lf 135249057988616) (lf 5436448785) (lf 5436448785)) (node (lf 1080994218401956012) (lf 134150754304026) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 8043492070650799079562) (lf 6420169578360718196752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001528610971) (lf 8043744288718243676218) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068499) (lf 9002956938666584981512) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393817) (lf 137454792163436) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 819750800968704134) (lf 7895918115857467949080) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 855787295642878112) (lf 1107974028549603342) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9224371956382669815962) (lf 1062940778772611084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 9224119719063502241818) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11476787339) (lf 3260743) (lf 8707628905994274553894) (lf 11476787339)) (node (lf 97318524477583) (lf 8043564128240474112028) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 945866983227408458) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 7748515294555805351950) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1252047979033116695) (lf 3408249) (lf 7748542345840383574084) (lf 1252047979033116695)) (node (lf 101717107859607) (lf 9150512888952648220702) (lf 101717107859607) (lf 101717107859607)) (node (lf 1522266157846528083) (lf 8559982879317617229832) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1080992568866095278) (lf 108862791794726) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 990895282853224602) (lf 6420223621556246741008) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107741) (lf 88519812939784) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 1098956382188716044) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 8560027923010472411158) (lf 2056315) (lf 2056315))) (node (node (lf 128104447402149) (lf 7822203197156533583896) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468220762757857351) (lf 15570108449) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832804045) (lf 1107993268392067084) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 8560181047596826542106) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171471) (lf 3227987) (lf 9002920926362240368678) (lf 1171471)) (node (lf 3288719377) (lf 8043681221830785957916) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629957) (lf 738665108095467528) (lf 130306960629957) (lf 130306960629957)) (node (lf 7181262891) (lf 9076707889463073259534) (lf 7181262891) (lf 7181262891))) (node (node (lf 7896026205551422750854) (lf 3506557) (lf 9076843028238220197958) (lf 7896026205551422750854)) (node (lf 3825639449) (lf 7896107275837910876200) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230546) (lf 7453232278088559411208) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727597867061) (lf 137450362978346) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7010483411371519295630) (lf 8043564121643404345360) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228309039) (lf 1107974028146950152) (lf 4228309039) (lf 4228309039)) (node (lf 9150562459341049888920) (lf 747680004065902604) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2072701) (lf 9076680872263355498518) (lf 2072701) (lf 2072701))) (node (node (lf 8560118009301034107016) (lf 9297978751853001097240) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 48933166964805) (lf 738675009941438490) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967038159) (lf 1099008059235991564) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 7748380198661611896868) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 1204359) (lf 3178789) (lf 7231889378995314442276) (lf 1204359)) (node (lf 1342130966160048171) (lf 7600959361861928157208) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 48933166964745) (lf 891797397272313882) (lf 48933166964745) (lf 48933166964745)) (node (lf 1826975) (lf 84671925010446) (lf 1826975) (lf 1826975))) (node (node (lf 1215997190170869775) (lf 3424597) (lf 9224317884044176670758) (lf 1215997190170869775)) (node (lf 7583703057) (lf 8043744272225569259548) (lf 7583703057) (lf 7583703057)) (node (lf 1062970472298815684) (lf 945830694041518088) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 2056427) (lf 9224416950041839468558) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028833030774792) (lf 878288798956634136) (lf 9224317903835385970762) (lf 10330573028833030774792)) (node (lf 12416639157) (lf 8855364989270316662824) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 9076545756577952743432) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675405039931916340) (lf 129755526299716) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1318945) (lf 7600959357463881646096) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 88521021014028) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978075) (lf 1107967979624251404) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366109) (lf 9002902903167637831702) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 9224254832549881741348) (lf 10134610055)) (node (lf 59926403964965) (lf 6862900449926877265948) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 1044926383820439590) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777873) (lf 8559964868217642598414) (lf 1777873) (lf 1777873))) (node (node (lf 26939175854089) (lf 3228003) (lf 7453376411968333201450) (lf 26939175854089)) (node (lf 12215287954) (lf 8043555122140730982430) (lf 12215287954) (lf 12215287954)) (node (lf 113813078204559) (lf 84671522357256) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873101) (lf 135249997512726) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 102814874558611) (lf 981891933633462330) (lf 102814874558611) (lf 102814874558611)) (node (lf 67623924883483) (lf 8043708253324154880046) (lf 67623924883483) (lf 67623924883483)) (node (lf 47834326425623) (lf 8560181037701221892104) (lf 47834326425623) (lf 47834326425623)) (node (lf 205616661053494) (lf 137452510462026) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 12081004709) (lf 8043483061248158040088) (lf 12081004709) (lf 12081004709)) (node (lf 96718788214909369626001440) (lf 738668406630522894) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 891802890870751244) (lf 138003676356811) (lf 138003676356811)) (node (lf 2056439) (lf 8707601877799440515098) (lf 2056439) (lf 2056439)))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 9002956954059747770404) (lf 40134926082057)) (node (lf 1062952877965025444) (lf 9297915703657241051164) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 120410416455883) (lf 891820487016497220) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 9224110705267177717774) (lf 16577781927) (lf 16577781927))) (node (node (lf 1269907) (lf 3539313) (lf 9076743933653255077930) (lf 1269907)) (node (lf 1499191) (lf 8855274911780210950174) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 6272568599774962565128) (lf 14027448521) (lf 14027448521)) (node (lf 16175128751) (lf 107763145932836) (lf 16175128751) (lf 16175128751))) (node (node (lf 1286173) (lf 8043483056850111528976) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 9150566957436944203852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804653068487) (lf 9224479997138087886856) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955257345633878072) (lf 7231817313704694988822) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1384489) (lf 6420223625954293252120) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 11007172644) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 909820588183601164) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 9076563780872066908186) (lf 3449251) (lf 3449251)))) (node (node (node (lf 909820593553129611) (lf 3490121) (lf 7748515307749944885286) (lf 909820593553129611)) (node (lf 11745452199) (lf 8043600157037493141532) (lf 11745452199) (lf 11745452199)) (node (lf 59928551710733) (lf 1044950573076250706) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117024664621465800) (lf 9224254820455253835790) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 100615985488019) (lf 3539321) (lf 9224281871739832057924) (lf 100615985488019)) (node (lf 12282290327) (lf 9150566932148176764958) (lf 12282290327) (lf 12282290327)) (node (lf 120410819158163) (lf 6272631650169745866760) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132188794928) (lf 134151559610406) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 52228882915351) (lf 7895963147455695224848) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685058221) (lf 725164211529007112) (lf 12685058221) (lf 12685058221)) (node (lf 8120901657) (lf 11408850956) (lf 8120901657) (lf 8120901657)) (node (lf 1702428286225432634) (lf 7305658333195195957270) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 128104447402121) (lf 6715425574329711493144) (lf 128104447402121) (lf 128104447402121)) (node (lf 127007486189767) (lf 16778535034) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980353181) (lf 1098987168514752524) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 9224317877447106904090) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597587) (lf 3260711) (lf 8560054952304818077732) (lf 1597587)) (node (lf 96218878664843) (lf 9298059816646293913624) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527527676485877768) (lf 882795691481792545) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 761945) (lf 107761669537806) (lf 761945) (lf 761945))) (node (node (lf 96216999387275) (lf 3359067) (lf 9003074048749571244070) (lf 96216999387275)) (node (lf 11879686313) (lf 6346436652957855711262) (lf 11879686313) (lf 11879686313)) (node (lf 52232104534087) (lf 1125974681820692488) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846250155) (lf 9224470993237368012814) (lf 16846250155) (lf 16846250155))) (node (node (lf 972878685320454294) (lf 927848735823216664) (lf 9224480033421971603530) (lf 972878685320454294)) (node (lf 12416622761) (lf 9298122875837170237480) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 7453250292487068925960) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641074869) (lf 111063962566726) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 270353) (lf 7896125277042280857616) (lf 270353) (lf 270353)) (node (lf 1564855) (lf 91270269943820) (lf 1564855) (lf 1564855)) (node (lf 67626072694859) (lf 765696601867108364) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 8707773012386257649686) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355901063) (lf 3522861) (lf 8707755005684329529380) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 7822131141761518780444) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7969930299079227113608) (lf 882798996258062378) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2900074) (lf 8559982882616152113166) (lf 2900074) (lf 2900074))) (node (node (lf 82209907429036952849072140) (lf 3178857) (lf 9002902914162754109482) (lf 82209907429036952849072140)) (node (lf 1387141674337476644) (lf 8043564129339985739806) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14966972615) (lf 107761266884616) (lf 14966972615) (lf 14966972615)) (node (lf 130307900154029) (lf 93468823470106) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 120409073885339) (lf 1135039060579942512) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845873339) (lf 8043618185729653817398) (lf 16845873339) (lf 16845873339)) (node (lf 103367511432038939215151126) (lf 9224263824355973709832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775440055) (lf 135254024044626) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 161631296618535) (lf 6641539518842936737816) (lf 161631296618535) (lf 161631296618535)) (node (lf 1564833) (lf 882794047180668942) (lf 1564833) (lf 1564833)) (node (lf 138003407855771) (lf 1098968476816801804) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 7231871359099246788634) (lf 2023615) (lf 2023615)))) (node (node (node (lf 110512261243017) (lf 3506497) (lf 9003074047650059616292) (lf 110512261243017)) (node (lf 26941189316623) (lf 8043555121041219354652) (lf 26941189316623) (lf 26941189316623)) (node (lf 129207314800843) (lf 1062957275004371012) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 7453250295785603809294) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 30238650343447) (lf 3342709) (lf 9224471008630530801706) (lf 30238650343447)) (node (lf 65425170161703) (lf 7896107270340352737310) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948557) (lf 8707538817509052563464) (lf 16174948557) (lf 16174948557)) (node (lf 1925327) (lf 127554355527716) (lf 1925327) (lf 1925327))) (node (node (lf 10478164982626875817996) (lf 6862900443329807499280) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4094124061) (lf 10805583884) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571222) (lf 765690004797243404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 9224065673668950442006) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727649128485) (lf 7895981166252251250712) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 11409825834) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369933) (lf 1098971775351734284) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 7748515301152875118618) (lf 3211535) (lf 3211535)))) (node (node (node (lf 24740957921293) (lf 3293515) (lf 9224254833649393369126) (lf 24740957921293)) (node (lf 12819226791) (lf 7822257242551085383708) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114897932) (lf 1108000967859552338) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621220008) (lf 8707754993589701623822) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 118209782210711) (lf 3277179) (lf 9224434994127162933316) (lf 118209782210711)) (node (lf 135802505322663) (lf 7600842277067709333544) (lf 135802505322663) (lf 135802505322663)) (node (lf 963886882651390098) (lf 7748371176069194350600) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16175177937) (lf 108863060230186) (lf 16175177937) (lf 16175177937))) (node (node (lf 34636696838159) (lf 7379472327789397770256) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091053) (lf 765686712101060616) (lf 16980091053) (lf 16980091053)) (node (lf 14564384921) (lf 14093533196) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163867) (lf 7231889371298733047830) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 128105521160357) (lf 7379517368183718068248) (lf 128105521160357) (lf 128105521160357)) (node (lf 118211393151111) (lf 909815645481811990) (lf 118211393151111) (lf 118211393151111)) (node (lf 6376054863) (lf 1107996566926999564) (lf 6376054863) (lf 6376054863)) (node (lf 3522841) (lf 9076861018447473901594) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 565257) (lf 3457321) (lf 9224137738959569895460) (lf 565257)) (node (lf 837765199746654346) (lf 9150512885654113337368) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595147973) (lf 891802894830452772) (lf 128106595147973) (lf 128106595147973)) (node (lf 106390194915959185433296928) (lf 127552879132686) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 6420178585566483398790) (lf 3408225) (lf 9224471006431507546150) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 6862945487022662680606) (lf 16174686377) (lf 16174686377)) (node (lf 100948774286038799349235726) (lf 6124958618387998687240) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 91269531746326) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 32437673631771) (lf 878304192522305566) (lf 9224480052113669275756) (lf 32437673631771)) (node (lf 16711622825) (lf 8043618180232095678508) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 9076563770976462258184) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136355885252788) (lf 134153707094086) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1319057) (lf 9298086833846011674640) (lf 1319057) (lf 1319057)) (node (lf 516157) (lf 111061479538700) (lf 516157) (lf 516157)) (node (lf 104576584825608357357961290) (lf 1044919782924828684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067180253) (lf 9224434968838395494422) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1677860873) (lf 3424565) (lf 7748542328248197529636) (lf 1677860873)) (node (lf 130304007577771) (lf 9150296715071022415900) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 945849391041364010) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908967) (lf 7231862345302922264590) (lf 1908967) (lf 1908967))) (node (node (lf 114908697059465) (lf 3342697) (lf 8560199070791429079082) (lf 114908697059465)) (node (lf 12416622757) (lf 7896026205547059920926) (lf 12416622757) (lf 12416622757)) (node (lf 5436465229) (lf 127552476479496) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 115459056353306) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 120409073901723) (lf 7895891089861657165840) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325083) (lf 8043708259921224646714) (lf 12819325083) (lf 12819325083)) (node (lf 119311441649815) (lf 9224281838754483224584) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117028512710705334) (lf 137454523727976) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 96218610196615) (lf 7526983234382605828120) (lf 96218610196615) (lf 96218610196615)) (node (lf 1515697) (lf 1044923633766301710) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675162) (lf 882796790993436684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 8707610884998695272474) (lf 1056889) (lf 1056889)))) (node (node (node (lf 900812294652502150) (lf 3162439) (lf 9224480012531250675748) (lf 900812294652502150)) (node (lf 11142112670088899641358) (lf 7527055294175667142684) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8634004080183119200394) (lf 1044943976006484038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621357445551554600) (lf 9002776797980024717326) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1252030385236410391) (lf 3309943) (lf 8560181070686570725444) (lf 1252030385236410391)) (node (lf 11437512784544570728470) (lf 8043699237328807100446) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16174948497) (lf 7231817306008113594376) (lf 16174948497) (lf 16174948497)) (node (lf 1892527) (lf 137449960325156) (lf 1892527) (lf 1892527))) (node (node (lf 103364831715482) (lf 7895918111459421437968) (lf 103364831715482) (lf 103364831715482)) (node (lf 8389107765) (lf 93469293944874) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 945833992576417804) (lf 1777753) (lf 1777753)) (node (lf 1121531563521802424) (lf 7305649325995941199894) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 97318121824421) (lf 7379481339386699038744) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561924366530) (lf 13288874054) (lf 116561924366530) (lf 116561924366530)) (node (lf 14832853197) (lf 945863679390810124) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 9224254827052323602458) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5167620109) (lf 3359055) (lf 9076689888258703278118) (lf 5167620109)) (node (lf 1450033) (lf 9150422815860589019164) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 639585914816921608) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 8560199055398266290190) (lf 7315742763) (lf 7315742763))) (node (node (lf 7896026205551489900690) (lf 3416479) (lf 9002920943954426413126) (lf 7896026205551489900690)) (node (lf 3825655861) (lf 8043618178033072422952) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 9224110701968642834440) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085497268139327664) (lf 129753781469226) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 87421577519247) (lf 7527055287578597376016) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 945844441561317384) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 16509747212) (lf 16711885001) (lf 16711885001)) (node (lf 16846250171) (lf 9224137731262988501014) (lf 16846250171) (lf 16846250171))) (node (node (lf 8560118009301034123428) (lf 7896026202248525037592) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466154191170060422) (lf 1107974029086474262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14967070927) (lf 1098993765584617484) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 7231871364596804927524) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 9597689991) (lf 3244331) (lf 8560172045895129923620) (lf 9597689991)) (node (lf 1053944579064422538) (lf 6346391615862070296604) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119310502125705) (lf 882796797234806822) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826977) (lf 137448483930126) (lf 1826977) (lf 1826977))) (node (node (lf 7600842271574581174406) (lf 3514795) (lf 7748515309948968140842) (lf 7600842271574581174406)) (node (lf 12550840467) (lf 8043537107742221467678) (lf 12550840467) (lf 12550840467)) (node (lf 14027448519) (lf 7748272096877392019464) (lf 14027448519) (lf 14027448519)) (node (lf 13429788193594314408012) (lf 111060741341206) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1270046982769180699) (lf 963877534318641198) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 33539064422427) (lf 8043618181331607306286) (lf 33539064422427) (lf 33539064422427)) (node (lf 65426915254355) (lf 9076680864566774104072) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440148023) (lf 127556905664586) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517413531813) (lf 6862891440528599253016) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 134151224066060) (lf 499769) (lf 499769)) (node (lf 138003542139083) (lf 1125984577425457164) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548161054703804) (lf 7305649328194964455450) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4899151881) (lf 3391803) (lf 9076707901557701165092) (lf 4899151881)) (node (lf 130304812884133) (lf 7600815248872875294748) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175328519692063703115) (lf 1107978977626996778) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2023655) (lf 8560027918612425900046) (lf 2023655) (lf 2023655))) (node (node (lf 936845490254913672) (lf 3408241) (lf 9224281857446180896810) (lf 936845490254913672)) (node (lf 16443154597) (lf 7600896314765679738910) (lf 16443154597) (lf 16443154597)) (node (lf 7583965257) (lf 137448081276936) (lf 7583965257) (lf 7583965257)) (node (lf 1135037413930401964) (lf 135250265948186) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 8043618172539944263826) (lf 6862891436130552741904) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12550758555) (lf 8855419042361449857082) (lf 12550758555) (lf 12550758555)) (node (lf 122609976631447) (lf 9076743914961557405704) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440295513) (lf 137455329034356) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1035927981531660455) (lf 8043492068447412797464) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1614019) (lf 1125988427059118094) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 1098969576328445964) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 7231889373497756303386) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624270987) (lf 3293511) (lf 9076563787469136674854) (lf 13624270987)) (node (lf 11879702695) (lf 6862999529118679597084) (lf 11879702695) (lf 11879702695)) (node (lf 59928820162635) (lf 1044946175029739594) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803273) (lf 8560172033800502018062) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 100615582834835) (lf 3424633) (lf 8560199085085080240196) (lf 100615582834835)) (node (lf 135802102669479) (lf 9298086841542593069086) (lf 135802102669479) (lf 135802102669479)) (node (lf 185823237144659) (lf 9002704737087451774984) (lf 185823237144659) (lf 185823237144659)) (node (lf 1974385) (lf 111061815083046) (lf 1974385) (lf 1974385))) (node (node (lf 120958896832669) (lf 7379454313390888255504) (lf 120958896832669) (lf 120958896832669)) (node (lf 12685107381) (lf 725157614459142152) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 10066509836) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 8707601875600417259542) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 97318121824393) (lf 7895990173451506008088) (lf 97318121824393) (lf 97318121824393)) (node (lf 179225630408775) (lf 15570575464) (lf 179225630408775) (lf 179225630408775)) (node (lf 16980353237) (lf 1126007667169984524) (lf 16980353237) (lf 16980353237)) (node (lf 3227927) (lf 9002902905366661087258) (lf 3227927) (lf 3227927)))) (node (node (node (lf 25840603766799) (lf 3277139) (lf 9076707902657212792870) (lf 25840603766799)) (node (lf 7583703087) (lf 8043699236229295472668) (lf 7583703087) (lf 7583703087)) (node (lf 990906280989769924) (lf 747672307484426248) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1941739) (lf 9224281842053018107918) (lf 1941739) (lf 1941739))) (node (node (lf 1253401) (lf 3539325) (lf 9224434995226674561094) (lf 1253401)) (node (lf 8120639541) (lf 8855337967672552390696) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262509879364) (lf 7748380183268449107976) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528305913909) (lf 108864805060676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8191075032088930599054) (lf 7896026197850478526480) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228309023) (lf 1125988426656464904) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 765694402843820044) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 9224254824853300346902) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1400875) (lf 7379535382582227583000) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 882790193923629082) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827031) (lf 1108015258624950284) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 8707610890496253411364) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 1597575) (lf 3326245) (lf 7305676355290286866468) (lf 1597575)) (node (lf 1342130966965354539) (lf 7822320290746845429784) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 57729259986953) (lf 945844442769276954) (lf 57729259986953) (lf 57729259986953)) (node (lf 778333) (lf 90169483231246) (lf 778333) (lf 778333))) (node (node (lf 1216014782356914191) (lf 3359063) (lf 8707908129171172032550) (lf 1216014782356914191)) (node (lf 11879702701) (lf 8855419025868775440412) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 1044909887320064008) (lf 1695823) (lf 1695823)) (node (lf 1925323) (lf 9003074035555431710734) (lf 1925323) (lf 1925323))) (node (node (lf 119307280507017) (lf 878297595049787416) (lf 9076861044835752968266) (lf 119307280507017)) (node (lf 12416639145) (lf 9298086847040151207976) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206611) (lf 9224119709167897591816) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675407238955171892) (lf 134153572876356) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 270367) (lf 7896107262643771342864) (lf 270367) (lf 270367)) (node (lf 1564859) (lf 90162369667084) (lf 1564859) (lf 1564859)) (node (lf 52232909905995) (lf 1125982378402168844) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672658419804) (lf 9076689879462610255894) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208351879) (lf 3440941) (lf 7453376408669798318116) (lf 11208351879)) (node (lf 59927477723179) (lf 7379409283991684235292) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 1062940782329954342) (lf 128106595131529) (lf 128106595131529)) (node (lf 1777825) (lf 6051225688587089690638) (lf 1777825) (lf 1777825))) (node (node (lf 44531361898505) (lf 3260771) (lf 7748524317148222898218) (lf 44531361898505)) (node (lf 12483723410) (lf 6862972508620426952734) (lf 12483723410) (lf 12483723410)) (node (lf 14966972619) (lf 90169080578056) (lf 14966972619) (lf 14966972619)) (node (lf 132507057873069) (lf 137449020801046) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 120407060603027) (lf 963886881576763476) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751533025091610) (lf 8855364992568851546158) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65426781003799) (lf 8707754990291166740488) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130791) (lf 127557442535506) (lf 16712130791) (lf 16712130791))) (node (node (lf 1368103) (lf 6198817661073102192664) (lf 1368103) (lf 1368103)) (node (lf 1564861) (lf 738678859104550926) (lf 1564861) (lf 1564861)) (node (lf 122610245001371) (lf 945846087204503564) (lf 122610245001371) (lf 122610245001371)) (node (lf 16846348479) (lf 9002749782979330211866) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 92919001391241) (lf 3408193) (lf 9076743930354720194596) (lf 92919001391241)) (node (lf 1433647) (lf 6420241642551826022428) (lf 1433647) (lf 1433647)) (node (lf 113813212455051) (lf 909834887673495620) (lf 113813212455051) (lf 113813212455051)) (node (lf 15503777959) (lf 7231871352502177021966) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161240211) (lf 3178869) (lf 9224317886243199926314) (lf 14161240211)) (node (lf 31339772698647) (lf 9150422816960100646942) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948559) (lf 7305586267904576503816) (lf 16174948559) (lf 16174948559)) (node (lf 1974479) (lf 108862657576996) (lf 1974479) (lf 1974479))) (node (node (lf 33537051025421) (lf 6198817656675055681552) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 9150666042126304673878) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 9529573388) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 7305604289999667413014) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 22542605918217) (lf 7379454317788934766616) (lf 22542605918217) (lf 22542605918217)) (node (lf 5704851525) (lf 11140382753) (lf 5704851525) (lf 5704851525)) (node (lf 6241820749) (lf 945849385739436044) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 9224137733462011756570) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1946296333) (lf 3195211) (lf 8707745999584586399782) (lf 1946296333)) (node (lf 12819226795) (lf 7379535384781250838556) (lf 12819226795) (lf 12819226795)) (node (lf 59928551661581) (lf 1062964971585765458) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465768) (lf 7453376396575170412558) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 118208171532435) (lf 3187075) (lf 8560235113882099269700) (lf 118208171532435)) (node (lf 16577388711) (lf 9298140884738121613342) (lf 16577388711) (lf 16577388711)) (node (lf 120410953375891) (lf 7231862342004387381256) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161131920359472) (lf 135251071254566) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 34636696870927) (lf 8043537100045640073232) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685058205) (lf 738678858701897736) (lf 12685058205) (lf 12685058205)) (node (lf 14564384981) (lf 13153894412) (lf 14564384981) (lf 14564384981)) (node (lf 16980599019) (lf 7748380190965030502422) (lf 16980599019) (lf 16980599019))) (node (node (lf 97318121808009) (lf 7379508360984463310872) (lf 97318121808009) (lf 97318121808009)) (node (lf 113812943986823) (lf 747686058896179222) (lf 113812943986823) (lf 113812943986823)) (node (lf 6376087639) (lf 1126008766681628684) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 8707908122574102265882) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 106662426919046) (lf 3309863) (lf 8707628904894762926116) (lf 106662426919046)) (node (lf 102815948431499) (lf 7822347312344609701912) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485861384) (lf 882795697723179044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 761937) (lf 108861181181966) (lf 761937) (lf 761937))) (node (node (lf 113809185431691) (lf 3473755) (lf 9076861025044543668262) (lf 113809185431691)) (node (lf 11879686289) (lf 6420223629252828135454) (lf 11879686289) (lf 11879686289)) (node (lf 43435743043599) (lf 78074452492296) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 9224480000436622770190) (lf 15772246187) (lf 15772246187))) (node (node (lf 7969822190145161576584) (lf 878288799225069596) (lf 8707908153360427843666) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 9298239969427482083368) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 7748398197666958622728) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 115462009143366) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1319071) (lf 7896134284241535614992) (lf 1319071) (lf 1319071)) (node (lf 12819226783) (lf 93469293232140) (lf 12819226783) (lf 12819226783)) (node (lf 50033349713947) (lf 882790193923571724) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 9002920917566147346454) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 9002902910864219226148) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 7895918118056491204636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560226109437932765320) (lf 882798994110578730) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925351) (lf 9002704740385986658318) (lf 1925351) (lf 1925351))) (node (node (lf 82209907429036952849072136) (lf 3211625) (lf 9076689890457726533674) (lf 82209907429036952849072136)) (node (lf 1387172460931514421) (lf 6862999530218191224862) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 122609439662223) (lf 108860778528776) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091597) (lf 107762474844186) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 102815008776339) (lf 5829855753602429288464) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001394393259) (lf 7896161326730020814902) (lf 138001394393259) (lf 138001394393259)) (node (lf 119311441748167) (lf 7748542312855034740744) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 137453047332946) (lf 16577781943) (lf 16577781943))) (node (node (lf 161631833489447) (lf 6715326495137909162008) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548473) (lf 891801246435426318) (lf 1548473) (lf 1548473)) (node (lf 138003407790235) (lf 1107975676205760524) (lf 138003407790235) (lf 138003407790235)) (node (lf 1827007) (lf 7305658335394219212826) (lf 1827007) (lf 1827007)))) (node (node (node (lf 756688309946753158) (lf 3522881) (lf 9076861023945032040484) (lf 756688309946753158)) (node (lf 25841409253391) (lf 9297933718055750565916) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410416439435) (lf 909835987185123398) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500509225) (lf 7748398200965493506062) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 47830836387863) (lf 3211639) (lf 9224480015829785559082) (lf 47830836387863)) (node (lf 65425170161687) (lf 8043681222930297585694) (lf 65425170161687) (lf 65425170161687)) (node (lf 14027432081) (lf 9076473698983914684424) (lf 14027432081) (lf 14027432081)) (node (lf 1925295) (lf 129753378816036) (lf 1925295) (lf 1925295))) (node (node (lf 10478164998020239958042) (lf 7379409277394614468624) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107771) (lf 88520216551438) (lf 8389107771) (lf 8389107771)) (node (lf 9076770979996205891734) (lf 882783596853706764) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641107641) (lf 6125057705276382412822) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57728185999397) (lf 6641611576436974796824) (lf 57728185999397) (lf 57728185999397)) (node (lf 954875284611965122) (lf 13153894433) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241755165) (lf 1107978974740693004) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 8560172040397571784730) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42333143965709) (lf 3342667) (lf 7748524314949199642662) (lf 42333143965709)) (node (lf 11745419407) (lf 7896044218846057807900) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082885) (lf 1126015366369067090) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 9002902898769591320590) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145159) (lf 3342715) (lf 9224480030123436720196) (lf 118209782145159)) (node (lf 135801968320663) (lf 9297942731852075089960) (lf 135801968320663) (lf 135801968320663)) (node (lf 981901281160872082) (lf 8560027915313891016712) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16175177905) (lf 111062083518506) (lf 16175177905) (lf 16175177905))) (node (node (lf 52228882882575) (lf 7600833256674315042832) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091037) (lf 882794046778015752) (lf 16980091037) (lf 16980091037)) (node (lf 14564368585) (lf 15570108428) (lf 14564368585) (lf 14564368585)) (node (lf 139105067163835) (lf 7305676347593705472022) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 128104447385737) (lf 7527091320773662916632) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466157489772093634) (lf 945844442500841494) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6376054815) (lf 1126010965704917004) (lf 6376054815) (lf 6376054815)) (node (lf 3195163) (lf 9224434971037418749978) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 303117) (lf 3506473) (lf 7305793448880598712356) (lf 303117)) (node (lf 1053944579064430763) (lf 7896161310237346398232) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 110514274869385) (lf 909817295487451172) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827037) (lf 129751902421006) (lf 1827037) (lf 1827037))) (node (node (lf 7600770206283894702214) (lf 3440993) (lf 9224480013630762303526) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 7379454321087469649950) (lf 16174686353) (lf 16174686353)) (node (lf 12322848423588720590862) (lf 6272532570977943535624) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930605) (lf 93468555034646) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 50029859676187) (lf 981891931754414110) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 7527172396562072010796) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 9224137723566407106568) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 138554908508340) (lf 135253218738246) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1351717) (lf 9150548910053085855760) (lf 1351717) (lf 1351717)) (node (lf 516153) (lf 115459526115340) (lf 516153) (lf 516153)) (node (lf 121510733439179) (lf 1062934181702746124) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 6125057707475405668378) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2751602697) (lf 3359031) (lf 8560199067492894195748) (lf 2751602697)) (node (lf 103915460059301) (lf 9297870667660967264284) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 1044928582843695146) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 7305649321597894688782) (lf 16577798375) (lf 16577798375))) (node (node (lf 792721505079378056) (lf 3178861) (lf 8707773023381373927466) (lf 792721505079378056)) (node (lf 16443187381) (lf 8043600158137004769310) (lf 16443187381) (lf 16443187381)) (node (lf 5436465225) (lf 129751499767816) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399416012) (lf 127553684439066) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 120409073868939) (lf 5829873768000938803216) (lf 120409073868939) (lf 120409073868939)) (node (lf 16845889723) (lf 7896161328929044070458) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415255) (lf 8560235080896750436360) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 134156257230956) (lf 2039929) (lf 2039929))) (node (node (lf 100616656707719) (lf 7600770210677578252312) (lf 100616656707719) (lf 100616656707719)) (node (lf 1515681) (lf 1062938032275816462) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029609626) (lf 945847186716147724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 9002758790178584969242) (lf 1056881) (lf 1056881)))) (node (node (node (lf 900812294652559497) (lf 3211591) (lf 7231889380094826070054) (lf 900812294652559497)) (node (lf 97318524510375) (lf 7600842270470639566876) (lf 97318524510375) (lf 97318524510375)) (node (lf 8634058123378647646346) (lf 1044943973859000390) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1621361843598065704) (lf 9224137726864941989902) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1252047977422454807) (lf 3342711) (lf 9002902928456405270596) (lf 1252047977422454807)) (node (lf 12416639143) (lf 8043708244528061857822) (lf 12416639143) (lf 12416639143)) (node (lf 1728595) (lf 7305604282303086018568) (lf 1728595) (lf 1728595)) (node (lf 15503843503) (lf 93469628776486) (lf 15503843503) (lf 15503843503))) (node (node (lf 120957017759898) (lf 8043492064049366286352) (lf 120957017759898) (lf 120957017759898)) (node (lf 4094009373) (lf 134151224172660) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 1044913185854963724) (lf 5973401685) (lf 5973401685)) (node (lf 1121531562716496056) (lf 7453223278585886048278) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 101716168335525) (lf 7527055291976643887128) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 13557309514) (lf 1630279) (lf 1630279)) (node (lf 16980353243) (lf 1044942872669356044) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 7453376403172240179226) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5167751181) (lf 3457359) (lf 8560199068592405823526) (lf 5167751181)) (node (lf 3288719405) (lf 9297996768450533867548) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629963) (lf 9126903816) (lf 130306960629963) (lf 130306960629963)) (node (lf 8255266891) (lf 8707773007988211138574) (lf 8255266891) (lf 8255266891))) (node (node (lf 7896026202252887867526) (lf 3441021) (lf 9224281872839343685702) (lf 7896026202252887867526)) (node (lf 3825655849) (lf 7600959370658021179432) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158341) (lf 7231871349203642138632) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 134151828045866) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 7600842263873569800208) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 1044923633363648520) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 16778215436) (lf 14564270233) (lf 14564270233)) (node (lf 16846119099) (lf 7305793441184017317910) (lf 16846119099) (lf 16846119099))) (node (node (lf 8560118005452542083208) (lf 8043600154838469885976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466157489704943750) (lf 1125988427595989014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1827035) (lf 1126015363751493644) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 7305658340891777351716) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 10134560903) (lf 3260715) (lf 8707745998485074772004) (lf 10134560903)) (node (lf 1417261) (lf 6420178592157042720796) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 891803996489564198) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810649) (lf 5682272792713718054926) (lf 1810649) (lf 1810649))) (node (node (lf 7600842271574514024582) (lf 3539297) (lf 8707746001783609655338) (lf 7600842271574514024582)) (node (lf 12550856851) (lf 9297915704756752678942) (lf 12550856851) (lf 12550856851)) (node (lf 114912858267791) (lf 8559928836122088685576) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314407980) (lf 115458787917846) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1270064574955225115) (lf 1080971124630487086) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 67624059232283) (lf 7600959373956556062766) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426915254343) (lf 9224254817156718952456) (lf 65426915254343) (lf 65426915254343)) (node (lf 205616728432726) (lf 129755928952906) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 98967590600869) (lf 7379400274593406222360) (lf 98967590600869) (lf 98967590600869)) (node (lf 499761) (lf 137449758998540) (lf 499761) (lf 499761)) (node (lf 122610245066955) (lf 747687700647411724) (lf 122610245066955) (lf 122610245066955)) (node (lf 1139548161054572732) (lf 7453223280784909303834) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4899282953) (lf 3440955) (lf 9224281854147646013476) (lf 4899282953)) (node (lf 846773498580123812) (lf 7822176177757792567324) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1486246156383649867) (lf 1125993376136511530) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1892551) (lf 8707601871202370748430) (lf 1892551) (lf 1892551))) (node (node (lf 10403111059) (lf 3457393) (lf 8560235099588448108586) (lf 10403111059)) (node (lf 134702591025317) (lf 7822257243650597011486) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 5682272789415183171592) (lf 5436416017) (lf 5436416017)) (node (lf 16175161519) (lf 137449289236506) (lf 16175161519) (lf 16175161519))) (node (node (lf 8043618172539944263818) (lf 7379400270195359711248) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16845856939) (lf 9150566947541339553850) (lf 16845856939) (lf 16845856939)) (node (lf 135804116164807) (lf 9224317867551502254088) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 137455463252086) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1035923583082487942) (lf 8855148807692109463576) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630403) (lf 10805755926) (lf 1630403) (lf 1630403)) (node (lf 6241869909) (lf 1107976775717404684) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 8560054946807259938842) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476885643) (lf 3342663) (lf 9224137740059081523238) (lf 11476885643)) (node (lf 11879702671) (lf 8043591149838238384156) (lf 11879702671) (lf 11879702671)) (node (lf 59928551710789) (lf 1062960573539254346) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803241) (lf 8707745986390446866446) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118207768879251) (lf 3449251) (lf 8707773037675025088580) (lf 118207768879251)) (node (lf 12819292327) (lf 7896161313535881281566) (lf 12819292327) (lf 12819292327)) (node (lf 185823505580115) (lf 9076491713382424199176) (lf 185823505580115) (lf 185823505580115)) (node (lf 62129722695761) (lf 115459861659686) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 7527028265980833103888) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 10805641224) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 10334978060) (lf 5973385241) (lf 5973385241)) (node (lf 1702428837122228314) (lf 9002749780780306956310) (lf 1702428837122228314) (lf 1702428837122228314))) (node (node (lf 128104984289447) (lf 8043564126041450856472) (lf 128104984289447) (lf 128104984289447)) (node (lf 179226167279687) (lf 15839010924) (lf 179226167279687) (lf 179226167279687)) (node (lf 14832803997) (lf 909835981346619404) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 9224263834251578359834) (lf 3277079) (lf 3277079)))) (node (node (node (lf 43432789811215) (lf 3293523) (lf 8560235097389424853030) (lf 43432789811215)) (node (lf 3288703017) (lf 8043708243428550230044) (lf 3288703017) (lf 3288703017)) (node (lf 1062963875027697860) (lf 882780298318807048) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846266603) (lf 8560235084195285319694) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428900450345598984) (lf 3383707) (lf 9224471024023693590598) (lf 10330428900450345598984)) (node (lf 3825541145) (lf 9150485872852442087464) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711230532) (lf 8560036922513145774088) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727329169461) (lf 111063828348996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140627843104918) (lf 7896044212248988041232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 88520215609356) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278219) (lf 882787994900283404) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 7453376400973216923670) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 32438747504683) (lf 7600896311467144855576) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 882794047985975322) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038111) (lf 1126029657402867724) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 9002758795676143108132) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 1204363) (lf 3211559) (lf 7453250307880231714852) (lf 1204363)) (node (lf 1342130966965370923) (lf 7896107267041817853976) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 57729796874309) (lf 747687708901818404) (lf 57729796874309) (lf 57729796874309)) (node (lf 778329) (lf 91268994875406) (lf 778329) (lf 778329))) (node (node (lf 1216014783430656015) (lf 3424599) (lf 9076843010646034153510) (lf 1216014783430656015)) (node (lf 11879702697) (lf 9150566931048665137180) (lf 11879702697) (lf 11879702697)) (node (lf 44535523139655) (lf 1062924286097981448) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925291) (lf 9076861011850404134926) (lf 1925291) (lf 1925291))) (node (node (lf 828750302635278472) (lf 878300893584719896) (lf 9224434997425697816650) (lf 828750302635278472)) (node (lf 12416639129) (lf 9298113868637915480104) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 7231889363602151653384) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 135253084520516) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270365) (lf 9150485859658302554128) (lf 270365) (lf 270365)) (node (lf 12819292335) (lf 90170758299660) (lf 12819292335) (lf 12819292335)) (node (lf 52232909840411) (lf 738675003700232204) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672658288700) (lf 7748542320551616135190) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355835527) (lf 3457325) (lf 7748524313849688014884) (lf 13355835527)) (node (lf 59926403964941) (lf 7526983236581629083676) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 1098969579348983846) (lf 128107668906121) (lf 128107668906121)) (node (lf 1712289) (lf 7231817309306648477710) (lf 1712289) (lf 1712289))) (node (node (lf 26939175837705) (lf 3309923) (lf 8560181056392919564330) (lf 26939175837705)) (node (lf 12483739794) (lf 7379481342685233922078) (lf 12483739794) (lf 12483739794)) (node (lf 122609439694991) (lf 91268592222216) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127639757) (lf 90170288537626) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 102814874558603) (lf 981901280086278228) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107371) (lf 9298086850338686091310) (lf 12685107371) (lf 12685107371)) (node (lf 65427317907479) (lf 9002902895471056437256) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712130775) (lf 129756465823826) (lf 16712130775) (lf 16712130775))) (node (node (lf 30239724216359) (lf 6346391613663047041048) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564857) (lf 747686058359308302) (lf 1564857) (lf 1564857)) (node (lf 138003407855819) (lf 1044925280483049484) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056415) (lf 9224110711864247484442) (lf 2056415) (lf 2056415)))) (node (node (node (lf 110511187435657) (lf 3440961) (lf 9224317882944665042980) (lf 110511187435657)) (node (lf 26941189349415) (lf 6862963500321660567580) (lf 26941189349415) (lf 26941189349415)) (node (lf 129207314784459) (lf 945863684692525124) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 7748380186566983991310) (lf 1908841) (lf 1908841))) (node (node (lf 1728659) (lf 3277173) (lf 9224434979833511772202) (lf 1728659)) (node (lf 65424767508519) (lf 9297996769550045495326) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027448465) (lf 7748308125674411048968) (lf 14027448465) (lf 14027448465)) (node (lf 1974447) (lf 111061680865316) (lf 1974447) (lf 1974447))) (node (node (lf 51129237069837) (lf 6346391609265000529936) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124085) (lf 9298276023513268551766) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571270) (lf 738668406630367244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 8559982887014198624278) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 57727112241189) (lf 7600815246673852039192) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704884293) (lf 11141390374) (lf 5704884293) (lf 5704884293)) (node (lf 8389369941) (lf 1044928579017981964) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 7305793443383040573466) (lf 3514795) (lf 3514795)))) (node (node (node (lf 3020038157) (lf 3244363) (lf 9002893904764476096550) (lf 3020038157)) (node (lf 11745452175) (lf 7527109337371195686940) (lf 11745452175) (lf 11745452175)) (node (lf 100344237589254090412032012) (lf 1098993765584617505) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110232232) (lf 7748524301755060109326) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 100615985488007) (lf 3219847) (lf 8707809066472044118084) (lf 100615985488007)) (node (lf 16577388695) (lf 7527046293573482151976) (lf 16577388695) (lf 16577388695)) (node (lf 981902380739748034) (lf 7305649318299359805448) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 111225898279994892218925104) (lf 137450094542886) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 52228882915343) (lf 9297915697060171284496) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091061) (lf 747686057956655112) (lf 16980091061) (lf 16980091061)) (node (lf 14564384969) (lf 13288128524) (lf 14564384969) (lf 14564384969)) (node (lf 16980599003) (lf 8707610882799672016918) (lf 16980599003) (lf 16980599003))) (node (node (lf 128104984289445) (lf 7600869289869380583448) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023060679) (lf 765700457405693974) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376087631) (lf 945866977925742604) (lf 6376087631) (lf 6376087631)) (node (lf 3473689) (lf 9224416956638909235226) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 106505) (lf 3326247) (lf 9002776810074652622884) (lf 106505)) (node (lf 129205167038635) (lf 7896134288639582126104) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 891802890870751265) (lf 114912455614661) (lf 114912455614661)) (node (lf 1056861) (lf 111060204470286) (lf 1056861) (lf 1056861))) (node (node (lf 113810124955787) (lf 3318163) (lf 9224434977634488516646) (lf 113810124955787)) (node (lf 16174686381) (lf 6641584558137745408030) (lf 16174686381) (lf 16174686381)) (node (lf 52232104534031) (lf 5534662808028219293704) (lf 52232104534031) (lf 52232104534031)) (node (lf 1941613) (lf 84672461881366) (lf 1941613) (lf 1941613))) (node (node (lf 972878685320454280) (lf 878304192388087836) (lf 9003074072938827055186) (lf 972878685320454280)) (node (lf 16711622837) (lf 7527055302971760164908) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 8560054936911655288840) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 138555110105300) (lf 127556637229126) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 1319069) (lf 8043708236831480463376) (lf 1319069) (lf 1319069)) (node (lf 1564847) (lf 107762944606220) (lf 1564847) (lf 1564847)) (node (lf 67626072694811) (lf 891797393312530444) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245789) (lf 9076707893861119770646) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 9076689887159191650340) (lf 7305658333200028598407)) (node (lf 90673421238059478307602444) (lf 8043492070646436053020) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262138234951729288) (lf 891806195512819754) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892547) (lf 9224065669270903930894) (lf 1892547) (lf 1892547))) (node (node (lf 82209907429036952849055752) (lf 3260777) (lf 9224263843047671382058) (lf 82209907429036952849055752)) (node (lf 1387172460931489828) (lf 7600869293167915466782) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 13893165199) (lf 111059801817096) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091565) (lf 108861986488346) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 120407194820755) (lf 6420151563962208682000) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001394393243) (lf 8043681238323460374586) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441748119) (lf 8560199052099731406856) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 129757942218856) (lf 16577650871) (lf 16577650871))) (node (node (lf 161631833538599) (lf 6862900447727854010392) (lf 161631833538599) (lf 161631833538599)) (node (lf 1548465) (lf 909815644944941070) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 1125990074983677964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 137455464071358) (lf 7748380193164053757978) (lf 137455464071358) (lf 137455464071358)))) (node (node (node (lf 900803498022609030) (lf 3547567) (lf 9224434976534976888868) (lf 900803498022609030)) (node (lf 34637770711055) (lf 6715398554930970476572) (lf 34637770711055) (lf 34637770711055)) (node (lf 8634058124478226456770) (lf 945864784204152902) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621361844068098120) (lf 8560054940210190172174) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 47832447000599) (lf 3252619) (lf 7453376426261984362564) (lf 47832447000599)) (node (lf 65424633159703) (lf 9150485867354883948574) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 9224047651573859532808) (lf 16174948553) (lf 16174948553)) (node (lf 15772278959) (lf 134151425392676) (lf 15772278959) (lf 15772278959))) (node (node (lf 85837127663781805736280076) (lf 7526983229984559317008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 1319041) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061472918) (lf 891790796242665484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521933528) (lf 6272631657866327261206) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727112224777) (lf 6715398552731947221016) (lf 57727112224777) (lf 57727112224777)) (node (lf 112163609419970) (lf 13154656324) (lf 112163609419970) (lf 112163609419970)) (node (lf 8389369885) (lf 1125993373518610444) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 8707745992987516633114) (lf 3293455) (lf 3293455)))) (node (node (node (lf 42334217707533) (lf 3457357) (lf 8560181054193896308774) (lf 42334217707533)) (node (lf 12819226767) (lf 8043618171436002656284) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323595) (lf 1126027460996972648) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255283307) (lf 9076689875064563744782) (lf 8255283307) (lf 8255283307))) (node (node (lf 6715326495144419672198) (lf 3375485) (lf 7748542346939895201862) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 7379508369780556333096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 981902380672499858) (lf 8707601867903835865096) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175145169) (lf 115460130095146) (lf 16175145169) (lf 16175145169))) (node (node (lf 86441664369572614550798358) (lf 7895981161854204739600) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298010295745849426076) (lf 891801246032773128) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885013) (lf 15838576652) (lf 16711885013) (lf 16711885013)) (node (lf 139105067032763) (lf 7453250300183650320406) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128105521160329) (lf 7600878297068635340824) (lf 128105521160329) (lf 128105521160329)) (node (lf 7896134315035445444742) (lf 1062938032812687382) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6375989279) (lf 1044950569250865164) (lf 6375989279) (lf 6375989279)) (node (lf 3244315) (lf 9224480007033692536858) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 565261) (lf 3522857) (lf 7453367401470543560740) (lf 565261)) (node (lf 1053937981860438154) (lf 9150548914451132366872) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455614601) (lf 1044925284308811812) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827033) (lf 134149948997646) (lf 1827033) (lf 1827033))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 7305793452179133595690) (lf 7600842263877932630150)) (node (lf 12550856885) (lf 7600815249972386922526) (lf 12550856885) (lf 12550856885)) (node (lf 14027448523) (lf 7231763262812585050120) (lf 14027448523) (lf 14027448523)) (node (lf 62129722466349) (lf 107762206408726) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 50031738724379) (lf 1080971124227833896) (lf 50031738724379) (lf 50031738724379)) (node (lf 9150418326558640242840) (lf 7600977387255553949740) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1098999269854716100) (lf 7453367386077380771848) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1135043461982617780) (lf 137452242026566) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 3020234789) (lf 5829873772398985314328) (lf 3020234789) (lf 3020234789)) (node (lf 516145) (lf 127550328414220) (lf 516145) (lf 516145)) (node (lf 138003542139091) (lf 1098962979258581004) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 6272631660065350516762) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4899086345) (lf 3506487) (lf 8707773020082839044132) (lf 4899086345)) (node (lf 130303739125925) (lf 6862945485923151052828) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033081294923) (lf 1062942981353209898) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 7453223274187839537166) (lf 15638257863) (lf 15638257863))) (node (node (lf 936836693155233928) (lf 3244397) (lf 9002920928561263624234) (lf 936836693155233928)) (node (lf 12685058213) (lf 7379535385880762466334) (lf 12685058213) (lf 12685058213)) (node (lf 5436465169) (lf 134149546344456) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399415980) (lf 129752707727386) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 6862900449933387776138) (lf 6198808649475800924176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610987) (lf 8043735281518988918842) (lf 138001528610987) (lf 138001528610987)) (node (lf 122609976631495) (lf 8707809033486695284744) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393833) (lf 135255768875116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005875314855) (lf 7822131139562495524888) (lf 127005875314855) (lf 127005875314855)) (node (lf 1450145) (lf 1098966829294845966) (lf 1450145) (lf 1450145)) (node (lf 9224362949183415074970) (lf 1044926379994693644) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3219847) (lf 9076545766473557393434) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10403045515) (lf 3227975) (lf 8560054953404329705510) (lf 10403045515)) (node (lf 11879702699) (lf 7895990175650529263644) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478159274122) (lf 1062958374515998790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835915977) (lf 7305793436785970806798) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1252047979033067543) (lf 3375481) (lf 9076689904751377694788) (lf 1252047979033067543)) (node (lf 12416639127) (lf 8855364983772758523934) (lf 12416639127) (lf 12416639127)) (node (lf 50033618231379) (lf 7748326140072920563720) (lf 50033618231379) (lf 50033618231379)) (node (lf 1695919) (lf 107763280150566) (lf 1695919) (lf 1695919))) (node (node (lf 990895282853224602) (lf 6346436645261274316816) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107757) (lf 137449759055994) (lf 8389107757) (lf 8389107757)) (node (lf 5973401625) (lf 1062927584632881164) (lf 5973401625) (lf 5973401625)) (node (lf 1121530463204868280) (lf 7748371183765775745046) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 92919941079177) (lf 7600842268271616311320) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834058006599) (lf 14094180434) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853149) (lf 1098986069003108364) (lf 14832853149) (lf 14832853149)) (node (lf 3522833) (lf 7748524308352129875994) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42334217805837) (lf 3195219) (lf 8707773021182350671910) (lf 42334217805837)) (node (lf 3288719401) (lf 7527172387765978988572) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323589) (lf 675614712372756488) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255266859) (lf 9002920913168100835342) (lf 8255266859) (lf 8255266859))) (node (node (lf 7896026205551489900678) (lf 3473789) (lf 9224317901636362715206) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 7822320299542938452008) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429731908) (lf 7305658325498614562824) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727597867093) (lf 135251339690026) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 122606218043535) (lf 7895990169053459496976) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 1098966828892192776) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 738672804676943884) (lf 16711884953) (lf 16711884953)) (node (lf 1135045110511911098) (lf 7453367393773962166294) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 8560118009301034123400) (lf 9150404799263056248856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1646665) (lf 738675003700289562) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 1099005860212703244) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 7453232293481722200100) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 11208302727) (lf 3309867) (lf 9002893903664964468772) (lf 11208302727)) (node (lf 59926672416811) (lf 6641539521041959993372) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 909818394999078950) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810641) (lf 6051207674188580175886) (lf 1810641) (lf 1810641))) (node (node (lf 1187857) (lf 3162467) (lf 9076680883258471776298) (lf 1187857)) (node (lf 102266796671122) (lf 6420241643651337650206) (lf 102266796671122) (lf 102266796671122)) (node (lf 122609439695047) (lf 9076437670186895654920) (lf 122609439695047) (lf 122609439695047)) (node (lf 13429734148749316948012) (lf 127553416003606) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1270064576834273307) (lf 1080971125167358006) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 34638576050203) (lf 9150485876150976970798) (lf 34638576050203) (lf 34638576050203)) (node (lf 65427317907539) (lf 7453376393276635529224) (lf 65427317907539) (lf 65427317907539)) (node (lf 205616728432694) (lf 134153975529546) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 11544101029) (lf 7600761203478323494936) (lf 11544101029) (lf 11544101029)) (node (lf 466993) (lf 10805690382) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 765702099425329164) (lf 138003676356819) (lf 138003676356819)) (node (lf 1139548160517701820) (lf 7748371185964799000602) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 22541666230281) (lf 3506491) (lf 8560235096289913225252) (lf 22541666230281)) (node (lf 8707709976289488486564) (lf 7895963154052764991516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1486246157188956235) (lf 891820483057057825) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1892519) (lf 9002749776382260445198) (lf 1892519) (lf 1892519))) (node (node (lf 1237139) (lf 3482023) (lf 8707809052178392956970) (lf 1237139)) (node (lf 134702859460773) (lf 7896044219945569435678) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965201) (lf 6051207670890045292552) (lf 7583965201) (lf 7583965201)) (node (lf 1974503) (lf 91270471270436) (lf 1974503) (lf 1974503))) (node (node (lf 8043618171440365453450) (lf 7600761199080276983824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16845856923) (lf 9298140900131284402234) (lf 16845856923) (lf 16845856923)) (node (lf 118211661586583) (lf 9224416946743304585224) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 6051225692985136201750) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1035927981128999046) (lf 9150296712871999160344) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663171) (lf 10067386390) (lf 1663171) (lf 1663171)) (node (lf 6241869901) (lf 1125991174495322124) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 8707628899397204787226) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624369291) (lf 3424585) (lf 7305793449980110340134) (lf 13624369291)) (node (lf 105015105904807) (lf 6863008536317934354460) (lf 105015105904807) (lf 105015105904807)) (node (lf 42336231399437) (lf 1098989370558283850) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 9002893891570336563214) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 100615985504407) (lf 3473785) (lf 9002920942854914785348) (lf 100615985504407)) (node (lf 12819292311) (lf 8043744273325080887326) (lf 12819292311) (lf 12819292311)) (node (lf 185823505596499) (lf 9224065665972369047560) (lf 185823505596499) (lf 185823505596499)) (node (lf 62129722695729) (lf 127554489745446) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 17044242358287) (lf 7600815242275805528080) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107357) (lf 725162012505718792) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 11006148620) (lf 8120901705) (lf 8120901705)) (node (lf 1702428837122228282) (lf 9076536757075279380502) (lf 1702428837122228282) (lf 1702428837122228282))) (node (node (lf 101716168335497) (lf 9150368770466037219352) (lf 101716168335497) (lf 101716168335497)) (node (lf 179226167328839) (lf 16375881844) (lf 179226167328839) (lf 179226167328839)) (node (lf 16980353229) (lf 945864778902454284) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 8707809043382299934746) (lf 3293463) (lf 3293463)))) (node (node (node (lf 43433863553039) (lf 3342675) (lf 8707809049979369701414) (lf 43433863553039)) (node (lf 3288702993) (lf 7896161312436369653788) (lf 3288702993) (lf 3288702993)) (node (lf 1062970472298815690) (lf 891787497707765768) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 9076743918260092289038) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028833030774806) (lf 963877532305375248) (lf 9224480031222948347974) (lf 10330573028833030774806)) (node (lf 8120639529) (lf 9298059825442386935848) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 8707610875103090622472) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407239156768852) (lf 115461874925636) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 8191210140627843104910) (lf 8043618164838932889616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 1318924) (lf 12819325111) (lf 12819325111)) (node (lf 51133398278171) (lf 891795194289242124) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732019293) (lf 8560181045397803286550) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1342104577880981547) (lf 7896044216647034552344) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 57729796874311) (lf 891797393312587802) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827023) (lf 1126035154961088524) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 9076545771971115532324) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p37007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489612f821aa4470cd416e82a0a3ff269c8ff870d1366270434c8d6f244319f435d521f806200cc06489d10022003c0c58035006e034c8ec8d751ac2487619a82dd054d041e0648106a3b3057c0649201134a476490089b1242626ac1a8921906d627043d885cf02a21ff43e388f90f0e1bd437e86f9136e26fc2b6921b8cc21d5a90cc28b16fe0ee28ecd2151abe2dfc6b082b723b1485e33e86b8a42b068c6af521385160d8c0cd8b87077148461458363033608f2907c0c92401481e1a89206a3ff13242b683cb23fe3b5a906c8dd1065482e18891f894231a2c31849d1822201e40c681790222274408b8a10a4130d2c178830d06220c1c5478a91240f0dcc8d082aaa40b18e4318520386c60a2c1dc52018322041a508c3ab00f205ec1c686170bee18048eb89dd00fe28428ffc1d9086547f60c68178a3f719f431849d1875601e40bd8383071a185c30091d713fa01fc4e851f9952a47de2ba8108a3eb2a4c18889aea3e71ff41d187c7109547c65e383b8a3df177c3d051ed98320ee28f5caa7021a26a28f4c4df22f345e43ec51e78cf2080a891c7e1224618aa8f2c6790ce23bca8f1cbcb0771478633c843d22a3454410251df8ce608128eec68323b718fc31851d983a60ee2086c1910aea04328ebc1910219474e3399036a38b19cc10351bf891a43428dbc18d070605e2403c3bb0c611f76017800c858b45e440341a990ce21e2069c0350066057c8df82c5001e46dc3ee8d6323a606a48e2807f0012018406991cb1bd5474e01b800f001646946b9831b001e19046b3917b8a4645ec1ee51c58062003c06482c5006a00cc0af91bf1ac61f748db81a500f2004c0d4807f01a64714006802f23a637ac34691d58c7a18c28e9c00f00264714320831aa39f1a3431840d38cea11043dd886506321edc15387d90586034a8e2c3bb077e374218dc6870c6106a60d482c3054e0c6418d47dd806a00cc0af91bf058a003c6b191c5000e00243ee8dff23971a1c8d947dd806a00cc19e82a705861f728e2c035006646fc00791c5001635d46b9868b236547160078d75006a00cc8e951b7806a00cc0af91bf058a0324007857b236e163c2c891a51ac6473c0d28079001e00c48e283bf23920034250802e8f9b233c3e651c59bd647146f351b78af600d4019815f237e0b140d28111019201e40078031236e10d42c691a5239635d48d2833d054e0a941c583030f460bba8e9c33d23760a9c12282c30351472e6e68063238a37128dbc0350066057c8df8013001e472c8db91cf80c235a28dbc00f002600d4019815f237e473c8e591b723a309148dd51cf9bda37fc8e6c685077e46ca8e5cdcf1b8237346e18689238f0eec8d951b782be471c01a91b6a38f004c00784851ad2471c0308d62a38f471c8e4c3bf0d1a115a8e3cdcf1b82370c34483bb08ad47161e0800d005e14f427751c3877646e28e0c6850c6120e647e8838a37f0b3c3ee51bd818e3b228ddc687067a086a8dcc6830c6146de04487cd0f7220240d551b1877a0fb218dc31b024146ae47987f6a3531ed43728869874622f445f88488fe31ec43da869c8f7704843f887bb10d211023eec0d30fba1eec40581aca28f233c474460f8776104c1f6431ba28e1fb2162c035049a183c162831b235122166af82bb1ae121ce47e8884859323f443942c5806a00cc0af824d03520b2416282c30146062c007801123420aac8d58319022e46c415391a517020e8c42287c10fee05442e485cf236b137443e87050f7a23228d9c63b0c6122d647288b4a36346ac18c80350066057c12681a90586003c0088d711abe46be15d82a0a29309348a48202a35b0aec0d151ab8c1e00d412691a9a29207fa307c0350066057c12681a905920b14051818b001e0d5430781510fee1f044228b810745183e0af8033006a09340d482c505920d54008800f0316028c30783a3108a1f04411822f0ce6469e8b381aa9143228431551a5818e35aa8d1c63b0e65468641888330f821f0c42287f90746183c0a841a98352034c8cfc80b233b22e43ee519b87824666063800ca307460c1ed485b911e216a8add15b033d465e451912d8f7244b23dfc80f09be1efc43f5195849a081a8c9c15d024146463df8820a31f19e48a1518da27a0f6a8c5c7bf101d462640783df230f1efc42e47cb91ce1f2a8c2c53f005603e28bbc48d22ed460e42d888f1019460642a83dea2ff14848bec3df22f7137c42ac85522f3239c43b51778ce2450a433c8cf10cd45d627a916a900b1efc40251738a32137a8b8c01d001945be00e81f6a2db223c43e48a5914a18aa8b5c62b09ba2296452887b917221ea8b4c4130cc5459e315880711ce22828b2c1c70359458e231915ca2c3003410681a2a2bf2294315480391ca200a8aec6712295447688e8866a2b708748acd1210409455e22c914aa287450c2205155a29e11028a9c3c10c61454640f914f911e21aa8a6c45d087d452e8a1843ea29320648a3c7b7100e06aa8a2c0270019450e8938866a283110489fc3df227b44bc432513b859e06b289cc0bf226f008c006513580360032899c62b07be44c6450912f91ce2152896c81b040944ae315911f040d44a6467881aa24f1ee4892c8a30c55448e3df88a8a24318ac88fc81b223b233c451511b835e446640c911791ce201a88ac3e10851) (ReplayFast.packedGroup 6 0x18a209ecac911b2032401b8033001e00c409e8b7f06e20524411c28707710526411814891b715b4288437186e226d209ec149241e236401a80790026003c008813d076e35946af81d310d6358409d831906760cfc6b18d75049a19dc0d59119232904f66b28b7f07720d6c435813b827a001c09d486b8776130c2f9882523de18a4221856d07a520ce26786f2904f2e3c1dc47dd8796176423d44198be6130c1d585d3088618a42588419243d1f0e4cf89e713fa236c4f747bd932e26b44d788db1355052690780c302910dc603f807d23d50526564920f11b2034c01980a30026003c0188149071e0eac03c87bd0012017c5c08d6506e20ccc413813a8f7b0e1409b41499592483c46c80d3019200cc051818b00f2004c00780110062052412282870f86017402f8b81242a2dfc6b182711ad208741dc81b10cf20d74101813b103e15ec3de886b088201f44d689af0a4e26aa3e1c287026e48541ae87c30fba2f3c1dc414980f220cc004805f1aca48545bf828b07720d7409d8149104f17cc8f788258ba2174c1e9414996fe0ee41a2818b104a05244134833826e48541ae92188f872f0c1dc42af89922a3c2f982ab888612c20a4c1490ff21f0c41982ab055e0bec37a91f30ae6486a4dac9b500f6275a1b8c3710316209441389d106a205242b987f723e61f0417d9229908a0e8a88fc62b223e080a3eec3bb0fba00340d981f6a43f09ac0fb521381a227ba4e8c3a906e2062c412882706a205243fb87c1108a0e8c17982fb13a247cc330875505d607da907c0d3001e3572905c24d035547be26191ef0c51273e4d6807b139d2c7615b83b8959303240189200954f2b2403f807d154d2b26564807b163948261dd83d0a40f066c0fc48d9872223628f9ca1300fe277a8f7c41109612a3e1de83e5001927ee261843107c607040fb48db85e6481a46cc0c900f2063430181809047003c00882b71abd1fb63e4889c8fb327ac4f2852713f51ede3e188da8297052c30987f711e6224a27bc5bd09ed119e8f9814882f323cc41140d3819200dc0198035014602940c5807900260044088815f01a605e41d383ad076a47f42338997134a0c2c1828313135626b44df87b30a4e046c3f687b70fb203540ab87178b76175c2ee89bb136e13de2f284f68a4f0dcc2934467876a0324018920a859b1ecc15888310f82211446c83a3059a1cfa0bcc0d302be044401b8033006a028c0528013001e0044018920f02f2265c48189a51362063c38b83a50752119c0ab85dd0bc2178c4db89b3138247bc0cd89a706ae2a3a8f7c3d31d852a3e2e291ef137a133c32f86f30d1e2a3a44cc18f0bc20562233c717074a057c0198031001e004c052811101a6483c0bc8997031e26ac0ab85bb0bae17742f085e31376119c4db44fba3de26ca233c9b31382484c3d886fd24121d6c3c388f511ee1f0c3e2888310de13ec2c6846689ef155426b861309ee220644988f311011f1e3e388990c25484e38b8179006200cc0af920f068e48261c289ae8e2f057c01980310022003c00980a5014600d408880d3241e05e44cb818f134a1c5c1b281570bc2178c90989b31382269c548c357152147be2e28697151d476630b84b08e2f00c4008800f002602940518035006600dc088815f01a6483c0bc89b1134a265c4d591d9068a0ebc1b4836d134e270454889b323de26dc37e81a303f21c5c76751ef8796068c76151d9831e055c1dc85e10bc60a2c4d989c1134e0d4c54847178cc21c5a8d0c5530ace15cc2b689b9137e26dc17d86fb0b8e08aa548c5cb0d322a3e117846b105221c644d8870951b239c3ec4179806200cc08880d3241e032403c818d02f205ec1c683a50c2a18040ab88249517411c2c6903c8a4f0d1c17983a30a4e0aaa4e8c9cf00fe27ba3eec1d90776104c3ee4827939a01fc4f34825933201fc4cf4527906223cc422422b8f6613f444087c11126236430985270e7d034e0af8111019200cc01a80a3031601e4007801123b21d6406982f1074e0eb48fe8827134a0c2c18289ab135a0d4490391f5068607ec155883323421f0c1bc8825135208ac10489a6904f0eb41d382f1061a0c44183920915262a44547834306a207ec155883323421f0c1bc8825151a08ac1048a8a81a747643ac80d302be032401b8033006a028c0c58013001e004401889d1241e240c4d289b11aca357c5c08b7f1ac2074c0ec921f077248a44d5819b134e0d548f78355079626cc2e681510ff61f14413822f0d1e1a644e0870d0f3548a61b88351245226dc2e481510fee1f0442283a305e60bec4d689bf05d648ae2b98754a4530d441b8856d079626cc2e681510fee1f0442283a305e60bec4d689bf05d61d5290fd21f244f0adc0d1521f86ba08d44d783231ac547fe09088790fdf233c3f751d981a6057c08880c9006e00cc01a8079001e004401891d9074e47f48ff89a51abe07546b051ff876a032490551d981a6057c0648037006600d4051818b0026003c008803113a247641d283a9243e002c90089a51362489c4d3921506aa35d46b28d5f1ac207648ff91ef936e0f4c2e481510ff61f14413822f057647ba8ffcd6103b235b42b691ff0eae35c44df87370f4a35ca8f7c68f099247bc37989bd0d2a2702913c0072452066c9088daf1b3a1a2c91352299aea488c6b05227866e)) (q (ReplayFast.packedGroup 6 0x279450480d10f66281c3ec816b0246049c502855b0df60b341a98a0b0bc6056a093c5dd02b5048e09381230019056e1d6815882970c4c182830b05e203240a5822b03660abc41889f313d2285c2ad86fb059a0d3c4e5815b068e08244ff415b87660eb41d3815a855f159c42241b386260c1418583b3075a0e9c17889e713de284c50687b30ab61bec29382cd13fa0d3c0d989c88457063c28c80d1106227bc4f189f70ab61bec11584c30f6616ec2e287c113da17cc4d241f580f20c4c182830b07660eb41d382f1031626ac4d689bf0f66149c8fa814b136e156c37d82cd069e269c0d9c20902b709c40ea823c82970eb41a2412b860a043409e89cf136a04ac03d80d113a624144ed8567029504ae086813d136a0c144e7831306160eb4178818b136226ac4df87b30a4e47d40ad89b70ab61bec0d98567137213dc11589bb0b8a04ac44c41b38986240c0a581f5137213dc4dd415b827a26d4261818f0bba15b41f2410d831e0324188830702b6043457880d115f215ac084415b8622063c06491f8821b063c3de410781a6236401980350062043408389988253063c0ad410d81a6063c46c80370066028c0c58079002200c4083810d136201ec03e89d314060a1c0948365159105ae1f581b3005d055e06182a682530a1c0c7838f07720e3c143835f06d20db450587b10fb206c41528271000e1b3c10c410d806200440078013014a028c019803711b2034c083818f019205ac1b28129055e185c30e85670ae615b408682871591043603d80c9031601e41b8890513b6277c4ec80d10f66273c27b89dd02ae0432157c2af083122064408612906327c40688a148f8303444f884f713e91c5e0618140883301ec064818b06e224140a589db0f8610644ec44fb8c26220427e4419898607d44ee84f70f621ecc4f089df0e12486a094c129055f0a1c1b288308253240c0c5807906e2106430b861d0ace15cc2b689b9137e26dc3d984f71376055c15784fb021b1f04094844d021913ee4df89b9135a1c6c38b42af82ae26dc1b2818f0772480c14989a7137a05640958129135e0abc1a484fa82af0d940c7812502ad1c5e3d58d7282b3063c0ac44198986240c0a589b90e2e26fc3d984188f870d941a2c18f06891f06547800d036a00ba38bc4c324361c2c0fa8709136e26ec4e087b109ed10661b2818f03ea26ec27b89b7068b17740ad41f5831e1f0a0b5c0310022004c05280a3006600dc46c80d3020e062c03c81f502d601f44ce82870e2e154c2b385730ada241c48583451366119c00582a4868b0a1c0c7841913e6285c50a82f30f661bec29382cd13fe0d148f54419850e063c06889f713e21ecc17d87c10df613dc1dc822b13ea171420c89ec9217242c50789b32425241e48389c48e2f271c36b8716908b17e41f089c307821522418c18f15911f0e2eb81488f830bec3d9834506da0e8c4fc88450df21f0441882b08e2f0a1c0c7890b136627bc1c7871714261ecc29387c313f9271e064890713ce270c4e2c9e901a2278c4d9c3871365270e26185f907c2153c21886350d9e18c24cec07b031e03240c5807906e22734261899d0aa6185c30e85670ae615b44ed89df13b21ecc17d86fb09ee08ac4ee85c513aa269622191ef08f52676261807b120a062c4d289df0f66052c4ed899d0bae17744ee84f713b1269603d89050cc2052c3aa89db01a21ca44e741f58062004c0528033006e2364069810700f2240c4d581f5050e0e3c4d989ad134a1c5c4df49a581a6063c46c80330146062c00887b3134926ce14381b104e207dc4d4c6330635269629389af0f870d7c1dc4717831e19841dc81f906d2068a0fac9ab031e03240c5807906e207d42a9861d0ace15cc2b691a1137226fc4db89c10f660bec37d84f706da08ac4dd81570b8a049409482af136507d62618903031e052c4dc81f50e2e26fc3d987c28e2f1984394875483eb240c0a589b903ea26fc3d98717098626760c783e58bfe18a20fac4c30cc210c41f283e313f6070414581a303e9226644c89b28f8717fc38b862888cf063c1af816d86fe0ee20a5c4c3031e17e41f08629085617742f083d2820f063c083410d89d616c2069c8d901a600dc01980350146062c007810d05e2119c0b689c5152a28e4186831502d62bbc0a58afc82db0bc41858311062627944d8899d02da2822233c10d11b200cc01a803108ce1f0c4ccc9a500f601f44e186d7138d1f0e1da87bd819247da233c10d076a0ecc1d382f111b2034c01980a3031601e4009800f00220c2c1828311062635742338d651abe07540d18271041204ec3de807d10d61f0a233c18b139e119c03d8379132e26ac0a589be88cf26a44cc89cd13be05b60b5814b86a21ecc233413d80fe01f44d4410d91b2034c0648037006600d4052818b001e00c409e810d138a2a5451c91d702da154c2b8857715ee2bf42e487b30295043609e88d901a60324019803500f2004c0078011006204344d2807b00fa270c4e38b811aca357c5bf81a1033e21ac1b18285027647ae1c083b897032f0475381a1033e0a141b18ac9871e0ee24e8c2850481267e1e5842a827b236401b8033159204f44d8807b00fa274c36b8a02827b483c46c80790026003c09e83ab1aca267c43583330275267e46c813d1592032401b803300620e3c1b841498be6) (q (ReplayFast.packedGroup 6 0x1ecc3a0414f830e053a0a6c187029905460c381508e7f1ecc39f40af831602ba055c18b01551b863da86e08dcf1ed437341038312040a07fc18901fd03f60c480fc8203062408047878f621e1a3c5c7b10f151e163d887848f131ec43c446e38f6a1b8a415c84f1055210644d88629003226c40047e190821f823f9c88f0fe51f7e44787de90eb22fc43a486f917e21ba417c8bf105d221e46e888691072374441485f91ba217a41dc8f31075222e47e888a915b22e446348ab919e22da453c8e71159227647288c4912f2394455462b914e18aa309c89d0c25225644b86129127225430948919126184a425c8910c250e8e42583a2909321241d1416f830a05ba056c18b015905c60c28170855717cc15549ed832627b24f4c19313d127761e089dc90a3062c42845c58f6a17120d9c02b036520961dd882481a715b4069412b831a04aa091c30b02451f7626487dc8177064c05d40b7832602da05ac19301690f3e1dd83ce8173064c05c4155831e05520a9c18f02a5114e1df8452830306340c0417d831a05f21e9c3bb07a513ae1e084ea89d30f0427444e78782139a92ac679087d0f361dd83cc87e70ef41f943ef877a0fba1f8c3bd07e113b61e084ec89df0f04277444f877e113a22bc3bf08ad043e0c8810e82130644084410b8322042a228c3bf08a111561df845482f706340bd417f831a05fa3ebc3bb0fad472603091c887db1a0c31e83bd0db20fb436d83f70c9d204646e8810a4a71de43bb484d88c22132928c6db090a1b62426c45b178a1fb61d186130fda2132927c58d088149361fb83da9087210c1d1524b8746213c4265249838e2822923c1730129491631e84af2487009c08343f5a4820ef431e83f4a4833d4c7cd834f817a05cc1a7523f940e3e6a1fac4af07e948f62578a06a47710fc26f84dd08c2117428d84fca47319d433b866f2169281e02b8a06a46b148491a523788ba4572416c8fd1059271602c89c4a46b162c8be51338a4644ca577c02915dd48ce89e8440a463098401281c0a45f016404e522d87f60f223e7c88f0f9d487e29483dea433163c26f4ad9877e18c2559cab300fa25ea4c8cad900f6264290ac2c324270c64153520f803e00328fcc7370e4147de33788d8a3eb16a422b51f38e22145a468c8b911a123ae45c88eaa3d701fc0408952a3af070c8d351a18cee4652890d1212329465e19d82a6a30f0a5c0d14b1f83ee0682567c97b00f62aca073c14101ce00324c3cacf163e01ec4c351838af6137a898c4852265449e8c181aea23b16348bf4b818cea16442204afd8ec623a689388e895ef163c5054a1580462852578c24504552bbe17180f89593216c1ef4a8f901a148c43e4a4d8a5244ca50ac0bd02e603e2509c0bd226d23b62c7852309bd20864108763108223b2506c5211417229426f487d911e21f426f4a09a2ce06b2503c02302e60272502c4850881280e8c481ae915322a431549ff8cf222624fec67322b127ee126911e93f30c8c8ac498992e62624040894e92f327dc4aa808112f127de03e807f155527d62c88675229527ce315913107b5260e553898293e3061c17e810293df010413f806b121527b614680b8885f17ec2a34201a2320802216c42d0c4610ba155c4c1055527ae26485d30c511b963da86e493d3134405c49e78e1a27962ed879c93c70c3c384875293c30a3412049df87720acc11e49dd818e13ba4edc3590f11276630a861908fd27562b385f913a7130c31449cf8046024a4e6c18b00da17340a849c9830e0d5403581508fa70c042b186130fa603fa4e3c01b0162079402841f583ea06b24e2c26104350bfe17f81d0938723043eac89b0fa9214614184bf015512ee25d86490abe21424dbc5cf120e26dc3c549c18a7e03c24dfc3bd082a0f3a4dec5cf06b21e2c0a689b791f21ff644d87fc9367105402949ad877a47524d5c3cb090521a643486e6934f0c8c10247318e6218c24d2c6350c61267600d899c933f0184006499d80b200324ccc45d104d204e45f88128fef06243fb47e591ba1f92423c8470745242e0c48103015e24263f288dd0fa120d647e88348fd3226c3f4483180b620c2483c35902a10d4e37c8352920b184c3e9c7e511ba22523e2c7c50fa51ffe47e87fe87d70fac44147f782061fdc0a848cd91ce2332481c2c30e4523c60eb81a08faf10941e747c98f921f5a46cd1310c5522f63158319232d228e3198664913f227c31548998c56447421e47f78fee23cc3f148618f8a22f2428c743081a237c422c8bf10c120c6012800c902f205c206481b832a0b0240bc3c30a2d203e3e488168fd707b40cf47d9817e45c23e0c0bd22e11ef61e585168f73017c00645c5850612fc373435386a61e2a293c8f311e113de44788508833196431843eb91ba23d21b8c19b05810d5e3e487ea82af0cfc0ab434f80ae0502178c33f026d0b3631e8106855f44a443c422ba2ce06ba0fac80f230e0f720d9c53f020d052e101881b0f72228c0a5416b818a056e02b800c829719e43154131843a447a095c383026205fa093c65d0ead048e145819b03e10436086834d06922932086ca4706ae29d2083c3bd07e9034e264899e814b00dc0198035014602940098011006223640698107021a266408682f10192062c03c830b060a0c4c09581f500fa052c48489eb1406) (ReplayFast.packedGroup 6 0x4a36473862aa27f123489f843ca50f23c40eb82bf037a06fc1c383b8a4f30f4c1fb84f11fb30f747e6c85509b50ce60c2928124e60ce47e688a10c5644bc466916d24ee239413692791fb13f362908c531f990ce60c292730672228489288cd225249dc1228203043a067c0d881568817102c62ac4f109b5314619582a488170eec1e983d1033e13240eb84310c3a11fa19cc5210a36147c93a8c5518a2102c943862b224a0eec8ae914f225222ac41c8de10afa10f473482270912080c34f889504922184372432f865e0ce2945c6830eee1ea43c883b8a1a70af40ea81a08817148428d851f18aa314486992870c5613dc8a7843d087e15f426b83c9096a004c44a884508152fee4509125119a44a45fd525b890a22627e6c63f0a3249d47e680bf05c6495c13580f505460cac92d528982ae241c16a82dd16390ce619c83b8a50f118c6f052858552068a941c31904094a0631f825b03a606f293fc1d70552067290fc38903011b7e246921e84ef0fdc1ee418584ee0614012802d00521b7a93dc8a11817233439146df914244bc36f84070c5645b44728c0b24b3389446e8f9a9817101c5e24ba387fa0f724daccbf00263d42203c5210a4a3d4a0c2c2770dbe4494894862b22da228446688a70f9644bc341863f24b226d45d19277048a09b4103872305860dcc38e873d0e7606fc0e18225043e201c26f87b30b0a15f460581850ca60fec2038c0f0fd906163d98184981740546058e330fda12341ff83d89747496493d49b584ee18ac8b6925911ca1b7c8929129229e228446688a70d0618fc5fd821f044a49dc122826d040e09ec7128bf717f226d439d873d100e3e6422e843d087e123c244857d0fda0dcc39149b58e420b0c0df81c30caa19441fb8697136a0fc236ec4f51d85061636e87ed030a062c0418ba297f7080c1228bfaa4b31b7c89291290a4214949398f5324b20914103831924ad496636f852124e614947a9863f24b149ce34192718c7e0ef431846dfa24a44a4315916d11422334897863f0446080c12280110dbe23945fd8cd9004a007c938827b19a949c634183dd07be0fec2468807192d3366111927a97f718fc01692728dbf227c401822300224494894820504060dd412288ab0fe218ac8a788a1114e1464290851b0a4a147c66c86df24fe1a0c31f81c10032201c1718f748dbf1a0c31f802d07e60b340de83f7090a070c32a8653088210f40cc873d0dbe1b742c6857d08ba0d1c4038bfb0fd933662928521002218fc66c927124ff00a400f8cc499b318fc016927084ef3364315914f22da09dc7d0858d11ca110428c8521090a40a493ec02d059949ee31f925d91424494466912904060914939427799b22284466827702ae14944814cd98c7e088c450862b224a44bc466914f22da44a4101824524ba33647e688e51fb249dc012927987be123471552778c7e49ce48181c09f9b49d4014925899b318fc01681c105861c8c28c801900220b341f98485088216347e6841519b1497611191252252080c122889f10062284466925d24e600a413d92758a4214947bf52738c7e49c60de81c303320aa4483525d844644948948203048a2284466863f005a070416187230a324974932526f91ca110428c8485020d49b622081a911c949ae2c688e524d306a492a526784da06f2928c203087a1a7c1229250a4cb00647805263848a07023c7c78f0eed4986101869f048a497e36d86d8a4bb00b41f984151359496e18683b8a4b30b8c0e05257817e0b8c153427784ee3d624d6c011196509de1718156839b073476f89ad1ff609dc92b884d1f65495e0ab890705860aec84592038e6e44f645089df919a1c824d6c9ad13be44f28fac35d048144f6315916d20e323947544f4189ea136a4efc62b22da453c29089db1f5a16344ef49ad935a2f1645088cd04f5284e1618156940b0aec48349ad8a421a0c4d68ed893e308740d149ef844e118c35049df887e137422c845d09e20f4c82f49db8d0626b24decdbb136f1cdc37f86930c9d26d6242843c920f0cfc47ec0c30549239e8b684da909b2294472483d891a0f7489e843c9073015c5094837887a1a761fb8459079d0bce0d4843e855b1054010804e839b0734450862b119a45b413b88e51f6609ee481815684ef1a0c29089ad20e10736111884d058622843159125113e229c466914f22da44a44558803040608143f8824506f207344728277106d072e1bc82f3068e0ab419287371072210c0e5827b0ca109de3ac871d11ca1cdc39e82ad0e7a066413b84df0b0a1a72156c347064a20f490682ac906f055c7d841cd8a42146c292851f0e363b7c0e68ed887db02fc15341cd8a320fb431e848511ce110421e81990afa116c0e68bc50f8e20dc168484d9142233476f884d0e4523ce2bd8a04909b148476c851f0a4a146411191252252080c10283751156227c401862b229e2284466863d11ce066413b81cd0e3e1a76426864b069a1a72473c31905520a9400180bf0186041c7a08485249d23962c684de91bb12341ef48cf8dc6231e4308894909b1fc4325873b109a1a7a462c36313bd1f4e25e89ee831306243e948bf830e26da25dc7b3097522e60c389bc827b04f44da48b780be47d244dc55d13e1223e3d889da86a71ecc1a94863830e241a427c30b24051d0e3d987428e83)))) (q (q (ReplayFast.packedGroup 6 0x445c28c8759035e0b0c9588485059a0fb420352b18c56453c220858d254d4abe40083a2a47b3dd41fa8227247a22843158c0b22da0b0c47281571b0d48fe3198cd4a47b093428c8521255a368a1fac3f5223f0b3c292927a87eb3dd41fa86330a421a0c450862b224a302c8a7916d225222ac16188e524a211740ab8f9887eb3dd4319868307ea447c122824d247a40547a98e3508ba4a7c9358485247d48f612682450d0618ac892914f22da44a445588e524a211747a88e33247a3e621fac6330a32146c28f83f507e60b34956841d090a093494f820319ca20643e59117010e00d40d543f5a24a44a41fa52ad859a1214257929f1c654aae92c81caa55323443915141890a4502473c8e711a54a9e450862b0f96445c8a78089035e11041bd82cf0b0a0c940b78801107d4a9612681ae87eb18ac892914f11560fd288dd11b04054a8616582c70fd90fd66078c13040a080c9288319049a118422d8e3510960b2424a84410af616341fa4f758c661a0c11188a10c56449444f912f119a453c8b691291156200c102820306320914126925125421174472928b24b23dd4952927fa4fe23ca952c3f1095e1c8c5098e269eeb09141fb92a507ba23ce7e38e571eea0d3c4798a06a54b107439181a703320044154890719a54a8634186330446494422d84610406093410283190fe21464290851b0a4a147c00c925925464a841f952a39cae30fc7ba884b05921254220857b0b1a0d3c7e352a18a320b3420e84af253b004464b5261892a21d444a52598c66470a601c1cb24b2300c21b8ff524c23fcc450862b225e45b426d83c507b9498660181cb24b210dc7fa923b91b209dc90484f12519315646c83dc886f18cc3418223086e22843159125225e45b489488ab25424a7c1ef905e886f4a7411186330d0618ac892916d225222ac62a848524c2116421b923b07994a862429261086e137a94ec8a1225e0fdc1ee8ed8980749640e586332536300c1f88485253e4a747f9529f88ba226294ec63318060fc42428c550c55300e20e841318054a6e315916d0032136c278929b24123b5a94dc41d082626b294cd209079e15942ec8628a52f15a43a94c55a29e45b421e845918aa0f3292cc1cb0a42496476c52958af63f6a93ac01119ed496628c863307e6107420989ad180733840098ff2935b00640088cf483971a3c0e681cb000626b4450862b224a227c897911722da44a44018bff180623949499275252a0b0c0ab925900463cfa94ad275180622844669117225e08ac0d68721049a19341ee8f53004638d2949c8a1119a4a2e1678722980714842929275080e008c00e8e351806339a93ac0270056008470f8cbf180709340e491a6935b26b46014fa187ee388e2789208980722843159125119a45b489488e5180609ec7d04c038446081418c890392060a9a4d6c5210a4a26b493a90290046088c4fd8e68935b009c01580211eb2388c664824d038a469a0e5c7590d0626b4450862b224a227c8979117114e23348a7916d225222ac401929117fe300c94588e513b609ec0e592871f314a2e29089db1b45300e4509117224a44a444f88030d0618ac8a788ab252245b446688a7225e1d6460188e5100e18f4945929303954a2e0ab928b05860f74390864d0359300e4509117224a44a444f880317fe1a0c315914f11564a44290901b1b452ffe0e3822322ca066410282c305520c6415041cb9f36300c5ff81c7044645940cc820303960812945c157058645946d1501b8d0618f440349ad935a1a0c80d88a10c5623348b6928aa5270f741fb8c552411406e290862b224a453c89488ab252237824d6c9ad20360064765501ba4ca406a4d6c62b229e45b445088cd135a4a2e472928aa523089c231928f9fb615ec21f528b84f63ad24d6c63d0a320fcc1668415090a10f423189aca513093410149ad935a369a943c3fb07b949fe26f843707bd48ee27884d8a1ab10141ee4fdb840a1a8418c92529cbf0fdc716cc5507a126668b6914f0b1a4954441c4dd107b116427883d28d2f087434b840b8386067a19cc339224a44a4315916d229e2284466912f030a18fc34192811106239493b824504d609b41018207044e0c64939871d0e6e102c40389991fb6397c71683fb08ba20f24ccc21d21a6068c15f8b830771102e38e873724ee09b413592810816266472f845d1e2644fc70b4e5fa1aa237472f4999843a1a0c31f86310012002c86981a3057e266421f857b027e063c197440b843a10d42054cd5877a46e234bc4590d2e0f3c1fb865291071a0c31f889f113a449445591290c56453c27b85210a4a276c441923b23864a1c21f843d0b1a135c2428fdb1f8e0f24930873708120874381927f19a94a1e22e8efaa50b11641e983cf09e20fdc4db523ba5021a0c31f8631100e002c869923b08ba10fc2c684d718020f24943840919a948ee7ba82bb05c60a8a441c63f2502276c28f85250a36148428c8683113e227489288ab225218ac8b6914f09ee220c8e1923b087e10f426b848524c208749448737250a1c0a944d0d5079210240cf81d71a4d48ee22e8c4125112fa639b870291074a04341863f0c62002c8698883087e15ec1978191031a03c45f4432f865e4a2a441c63f0d06434c40386f52502118422e845b1882310c61f832f11264a2c441857b2475) (q (ReplayFast.packedGroup 6 0x38d24dbcc93113e227445088a7222e18ac42d91251156219c89481cb1c8a368c8e180c70c661a3c21a86df136e351c6d38b87035a0b0c15182a920be13c42838be91b55417e27683cd0af6116492a4b87970e070c0e48c7900a601441e792090ae202cc2ec89d90c5126de5c383f707ba146427584ef09e213fc283857b0b3e36ac92a841f136e369a6d1d1252252219c4558e4509e6072c6d1469f849a46540d783190d3d406e89288ab10ce44a40e580831b4a391634192909927072c34191252252219c45592911b3926b628c83dc89e7072c27989ad1142445c7228c929c8f19343904e45804e00ac010801319220c9465f4c93a24a22ac34188672252117431e9251044e4a7c21f857b0c5613dc242808307e20fdc1e484f117f236924d6c1cb13592ffe2839208935b0cbc4d64ba3839206b24dec50307a526b6041901b203113ce0e580831ff20cbe341863d22a5072e00c89bd065e496c27981cb044644948948203049a227c40188a1222e26b400d8bff1c2526b68929129113e200c00888a1222e26b40118ba317fe3324167852918152e8e0088cc51746348a4d6c223040609340088bff1939072e27980030c56216c0e5905f00221b7c67a801b1c89072e89291291142233445588670c5626b434181ca935b216c00189ad00363b6436f8e06935b116442d800324ea1b7c0088cfd1926008c660852907ba0fdc1e6871d0a0e1cdc68046df891a45dc1ef85858af6146427744f38446009c01580210b0a18dc36f91252252080c8e184f28dbf16144d68637238516161118585224a22848949117040600441268c8f174632722c2c011194d0cbe4de8223010649748929129040616140089259065e006c68c45858446020c89291290406227c40188a1222e18ac42d8585002209345ff8e7d003634d22c2d06d0b0a006c00e8e470dbe3d9292ec0270042088c8929129040616141268011193537be1898752937b020c4de925b1bdd07be0f78752a4b718cc7ba4defa4b231ce00a8dd2908b10344228894937b276c6f78c73137948f627684e7018217ec91e9208a4830fdc1e7523d8ace153a639c223224a44a4101824d040a0c6444f88031142233488b88ab10ce1a0c0e5929108b231cc5ff8dd498e7004463983cf07a615b463a84210b3e06441db8193076a07cc0264c738d060914008868f0eee1e9c3d48f750da20f3c38c8c730a32159c391869f0a9d31ce27784e7030a001c06280c10ada140c3d0817d07620274314842118e5167e2cb859f0c5126f689291291156219c6f78683252236cc3419125115644a443381cb08b20f3c1fb8683224a22ac894886703961164948889f113a2284453818507a613c44de8db69eeb1a0c8a94def81064494894889f1006228488b88ab10ce1a0c76e8bff252237ba63ec5070e292fe606384ec97ef104c1e74ba3859e459241dc8b5113d1a7e16183ec8b0b004467d44f3849a4a72197d063049a39620c2c50707a5020e5d1923d1eea020c0c28025005a007c41d832f227e004c648432f8026339a0c2c83b247a3dd49358ba301061d640c286470c724a7c892862b24ba219c455916d043e10fc2c2857d09b613cc27a832f17ee2fe43418631077a3e6c2438891112a149c43086e50d3d0cbe7ba883b0c564494433843f0af6020c0c2923d22da2e8c92084db09ea3b1489f8c7d0c722f0c7678e05065e09b40f081bca48318e466a4cd9a4d2137a41dcf75247a20ec5d1808319b200940168e33227e405266cc83b1746020c91e81850c7233646d04ac9891a2b2291ec52117463b1404181850c723dd428c802d24b6041a7bacba3107611742318da099b3089c92e4bfb835213725d1c083030a20ec5d18223224a44a466c801f004a2fec455862b229e228489786390d06494422e8011181e237464b4bfb84462fea63ec63904b6304e0ee81bc981f006477d4c038b1a49b25d1c5190a42006477d80150c7200b41f9841d136b004463e483f884a482241dc083030a18e48e147f1859e036234fc69f0d3608943c347cba322080a244c41524110fd618087ec858f103c1f8422b89820f3a0e5c223251d020e3ac81cb0c6608ac95582c707ea228431587cb222e087c11284892526228489780830fe220ec7a98e1f1ea20f7400d83fd197d20ee011801d1c6a38cc5d18c908fe3009c0158e1e81074494894824d01064652244d14f0a42146c292851f0fe2101c80a8c13181e008c22e929f1c6a10fc244824d0afa4a840d747f1805600844da47cb87ea1a0c450862b224a23348a791291156081410187f124a20c64126846108ba116c71987cb00464a2c7a843f58d06088c450862b224a44bc466914f22da44a4455820504061fc49288319048a0934230845d08b61f2c472928b07ea49fa3e5c5210a36149428f92a307eb009c0158e20858f4aac11581cb1d7e0b1c29083f5086f006482f43f5804226b2192c24d05970b3c0d742c7a53610da115c1cb18064aac91e82c7059e08aa163c3f5247a3dd4450862b224a445c8b6912911ca081c18c81af0586055c15380bf1e7d020e315916d11ca228446691170f964a9c0d7848f05960b1c192883f107620040b780830e3a062c3d9922887eb48f41fa82251eea148428c862b224a453c894820706324ac495690151c6a117421f857b0b1a4902958c3191142) (ReplayFast.packedGroup 6 0x2e64950421f8e32378468c8df70eea087c0d6923d090e122c27887030e0a1ecc39c8783172e4a8263ec6510d06449489488a1222e081418c8cd5038634623c8c79116c2378a3c8c1a3051609046f1879118f934660d682c3170d335604191252252219c4559291032a06846b68cd511091d9e0be809c8ca3020c1e086830c624494433912911564a4444f889d1142229c31f863d0e321d9c10e819f0346070c1548b611b6e36ec39b87010d2a19423b3c08307821a0c318912510ce44a445592910c7e18f438c8db719aa36ec2838b610e2a1d9c91e4cd5913e227445088a7224a22ac8949285252a45725b0c3c10a0e0af41e8923d24561d9c38749d186c60a141dc41cd83ae067a0bac63d07e1052e041814b02ea04c20a5c1cd02ea020c34781fb029633545b081d913a2146a5b0d063224a44a4101821d033e07b45b04cd582961a0c0e6808319aa3b740eb89db1bbe346494f80131a4238a4246826d1b1934663158ddf10b643447148d19091a09b472c4cd582ea33520a5c1cd0296089c8e1863f1b6930fe5ca83b8980b30141dc414b82ea052a481c7370ca907360ba8e2b03991c363868776839b30fc0ba81cd224a228489488cd040e0c6429086330d0618c400589029c5b13d438247018e6e1c02098d1d7026130fe61f81751c57475c66ac083026304c40cf4c3f81061a3c0fd81cd187e33540ec89d18342067c1b189d099ab48fc76c4c3f8c66020c28d8cd51db12f1627a8ee288c3118c22e8db288b70adc6284339844e2c3a0e6c68f067207320bac9db08c205d422d4b1d8ae2042a22dc245187e2f1492c86330d06020c38c9125114244a443388ab222e395c60582cf1c5607ac0f38e2d0f5210bc22d86251639395e34186330a3214a47158e2d838607ac0f381ad058618c400582a7066a0cac1dc8191031a03cc5f64e2b9c8a1a0c0cf821d24a211746e94bfd855206825e2c0830a3644948948867115639146da4b61802633ea405d1250c56219c42d869e8fbf07b40d0457d91a2202a28fc5212475146e31c905e88b718c400582a50546068c18c82c3043a302c40c820487db0aec80d417581060914230863320be1a0c892862b114244a443388ab10b645b4466925902ea1484472845b048e497460583df07ee12d416182cf090a122c36c86f10f521c7439a87b30abe19a40f681eb02ae0fb422e83fd24aa49445b0857d044a4a821f6cbfd1e860ee419583ec88b718ac8b6852111ca3aa42908bc482eb276c2309259224a44a443388ab1c8a18ac8b682451c5638b40ba87df1b1e1634472843f0a36147c22d47dfa53e11042c68fc682eb18ac3ef80830c66417c706805702ea1214503809d02ba1fc474c4175a24a219c706805701061c64220857b0186241c19f815702820acc1a7817505dd38b6041863320be3b62715c083048a18cc82f824d1db111864ed8461224a44a443388ab1c8a35aa714c8a1119a229c315885b0c7e49dc0de81c303ae38a468cd29f1a3210141ed4e29890a0f5c36c86db0ca5377e87280131a69363672c80131935353e0ae80d8988708741024c3fa24a44a443388ab1c8a377a479c48d087911866a7868f067207341268245224a18ac89488671156216c8b68e451c5223cc23088e51b1e0f746c983fb1b19118689288670a42146c28f8d8f0b1a10fc220845b88c2117422d8c3f18864982479d1252252219c4558e45178a044489288670a421494715833f11e538ae94f8485140e35fa714c62b22da216c89288671a9e1a3c19c81cd049a38b4714852107ba239471583fb1c4d38a67148e570b1a4532716c8a1119a1a3c19c81cd04f609342908e0c9a9f1a3c19c8d4f039909de93588e508b221dc1e7912f04ed353e1dd824d048a4494315912910ce22ac42d87df22da266472291c30da2353c72f91771c5a0fdc92e8d8ea4d302fc0be51778a42363a72fc3bb00ae20e404e815d0fe235fc2908e5f07b91fc629287f09a9f4494894886711563914315916d10b60eec6a783d109e245da6a7c3f71a9e497629083dca2ef136c2908d4e898b13141f8505f83b206f280dc1a3054a08749414f59861607da723c2bb054538ee2c691250c56219c8b6926e9b5720cc149828f033d368e0f58ce7857a0682649c4cd13d92e260f6841d0ccd1f2e3e5886c970f031c1534a4d891a29325c2c63f1ee926de65280131d85072e24d82c68107020c1e091dd039520de0f180528dbf0c243a94581818e0a92041c1cb010616040418ec88d3f123410f458189e614be00c8c7289e71a0c1fcc63f100d087e41b83da8397324c279929f1b46121c80d912510ce117421f857b0bce18ac42d88ab2252072c3418e451fb6087c112852f05860fe40ab8b851712361c2c092a08a5f228446680c709de147628c872287f30fe428e83dc89e7072c80d84f3224a44a443388ab1c8a3682279cc9309e6072c4db80031142233445391170c56216c8929129238618cc34f86df19ce0b3c297802300363d6465f840503920f7438d86548a5f000c5d28b871c3e141c27584ed24120f4c297853b13d5339e42d81ad1b56008c00d8ecb0392339c65f4dab9c760724648801d1c3e339e2948e4707b92e1e71d8e1f170e00746488405039219525c3ce3b0e6e38fa34fd029170e0b3c7a980230d3e38d25c3c1ad035e07241268ce70036))) (q (ReplayFast.packedGroup 6 0x18434693230346067c10c835b26494cd62ff838b0f5d4cce030868d13a64c4a998c5f10c52159c2b283d0a65f27542fc83d10aca18a24e9c3d308aa0f3c2b685f30ba2274a97ec5f125f94cb62fe8d18a6571dec38253298002208e10c8217033e068c991835b10454c9e3438216a64b1a34941821710470e0441145e18bc204a2991c1a30616067a990c1e903414c7e001802309de13b498ec5650a9d4b9601692e4a637075c98b5319804a18fc13681c0a62f067c1b181a08a8b151407a531583b2067a989c06108a512061ad81a288fb120430f847ca62315a43ab530f862203ba986c01f03be06e26c6c6451b1922c639b88b10ca94bee2c592fa99ab15d466a530b8cc207e297ac05904c20094343863f25ea2712984c5a709dd4c1e10d835d042d4c1612a8293051e06f40008216a607098c10b53018d0e086297fc63f03c6378a457c8d1115d4bf62b389eaa5f7110497cc1a909bd4bde2e9847aa5eb06f410b837f25e70c1497752f184364bbc10b52e3871203ac2fe818082571a1c131863f0c064b8c1c1812b0302085c01481c1037a0b6497752e38d0e098c30192e304360e2402e817ea5071a3494152ef85160d741dc52ed93b216ba975c4cf08612ace0c98191003e2aca94ec18d03224a72974c18d031e0cec09b4ab383ae013254cc193031a09840494a0f8a4645f24dcc193131a06344a9808112ee26e40658ab301920ed41d582ef036200e454c49b9832606340c88a0f126601f44dc52e78d6e1ae41b385df0f3922c642d88b0a5cb19141f852e384c618fc10d800103814b8606c83df0fc2217296fc56525bb17e431452db8b4e115296cc3830bee04cc0be471ba22e44bc1ee871b03591cae36f872b23f54b5e2b48754a5ab1594270854aa5a71a0c112521b8182150427551ab8626486a0a7c5cf0a4e46ac0bc8789029e0c8c11642fb85f61be439f52cf8bf64b3a968c09b012e17f4075838900ae05f2967c38b0e5e1eba6f0c673040529262398de092d70dac359879e927b24f4036807712d524f6524806f127922ce0e48655116606b2966c2b905414b2e2bb810aa5931b0c31852c786ce03de31886830f3d03ce079800301ed4b161c792c38c661ba436c52c18ba6176427652bf8dd21ae21ecc52107b14af61198216a57715ec8e452b989e245aa95bd2a715c94ad608a8a74a567128c22b49a1945a032c4d04aa394f62b4c0898b30829719c40a54aa194362a8c08b8aa0a56301f403d87caa55b149494652ab838619528b9c58b08774494433915f10f610ec2429173020d1a668a39129040a1a643b042078646081a580c529059e07d254cca99160201f44b1524780ae491a1a0c68b06814a9e59f8113151123a63bd88e90ec11c5e02e8716a54714fc27752a18b22452a94ec2e301dd4a6e2c684dca52b1edc4495293805a06fa948c15d048a0272947c5251415448e89180d8a50b2afc55880cf135d4a0e0308218a4ff018410d52778ce22262715c48d1c5549d632988a7114149be290928ca4db00b41f95261803e4982935c47f079d49860eb805282d7006c0b5483b90761a82928c89d113d49068a985b0a47f071c0d5523d890a280a3e5c6790f9522ce8c588b297fb070c5fe47cb8f9610f2355c6ab0c6148ee33d8630a3af3f341ef518d87f627ca8bbc7370e3920864108206a2bb23ac40e515589ea4a32896c4f509b1439601083f2a1a31a0431840e381c605f282fc02702d5406e293889082b7030c0ad4fdba2aa207a7e3c58b09bd397e2c58a0a8c9f4904327471f8e3e23448af434180ba0d0410d4e578676086a4dbc3c3003226da722c8a1114e1952715d18d087938a621883ce9bef075c6f1c01f0379378633f845286130c243aa4ddf851202e26ebc001017202dc14880529bab17442da4dbb80b600326dac3690481363601681c09a330e340bf4cd580960c440874c7d8ada15948d84bd98b5603142764b9987ee199a5cbc09d012a2d8614480ba93e302fc15247918a420f7a3c1d12d10ad1cee07d80528e7315ac087469b8a4e48a234bc52509b504c612681308977089c8ac421f8a3213c4275414b82960f04341821f044b18cc318421f844a052c04184bb224a44a410381310632449443391291156391445088cd0c5613dc10f86831eea18fc6d9845d087e15ec3bb87790d36031c27784ed0a3213c438e8649079112ee1128e2b09750fb62d580c509dd08960a58225224a219c89488a1119a18ac27b80831eea18f439c845d087e15ec06383ed0d2e13b439b84f107920fec7894739a24a219c89488ab1c8a2284466821f01060fb46eb87370d2f031c38f871d058614645c3877509dd102e10e840a8ca327c410243ed818e0fb2112c14b0976091c112455f85160902112d1252252219c4558e451142233431584f7043e1a0c0418dd508ba4a7c21f857b0bce3f6c10e822503460aec06384ef09da14642b284f10e461c7428b83c90f6616ec25a855f17b24a8225dc14b224a44a443388ab1c8a2e146db421f8ca2087c715416b878205aa10fc08307821a0c318863d07861a3c0fd8719224a18ac450889f2252219c455885b222e229c466889d252219441238c7d043a08940cf81a303860aa45b0821f0d2e10f492a857b0bce031c27785190e3a1c8c3d9873d0e761cdc3c883dd090e101425d869b0b82) (q (ReplayFast.packedGroup 6 0x156c37a8a810796143406382a70e5e2772067c7790c360eac06787af05a71a0c3bb40cf831a063c51789bb01520644394872714c603cc06587a317e902a630d818d031e0eac0c887590f5e18ec16987290e4e03cc054831d064626ec067811312222a0c53180d10a55033e0c6819101e6245455a8adf019e14ae18d8be6863b06340c880f30c420ec43ac879f0326060c0c78627076e2b044bf8b3f14de280459c8b2b0f62173c1ac80d10aae17b417b837b17de1dec5f887450de62cec14184bf0fd902a63ac861b07561ebc38c862107621e7c0c681830322160c2c78589063a0e6452787b10152045446f9285157e155c44988870a5502a63d8818d032203cc0c98183031e288c49d8a5f14da032c17b837b0aae14ac5f7888910e61e041ab8843109602a4080431d831a063c3be42d38c420ec43ac879f031a063c169831d0efb046408b875b14690c763ac861b07561ebc38c8193031e30dc18e877d11be045449d84bf096e29c4470c6c514d11df61cc8563060218841d887590f3e293c3d885890b06064c0c1818f0c4e0edc94a87c70c8e2384379873f0efa1fb44cd811512760a0c538499b832606344a5828315850c7631083b10eb21e7c52783990c360eac3d7871913360c7261bc18d031e2b1408a8a72949f06340c792b49337064c0c788df022a0df449d8a51097e1b1c53848df832606344a5877f897e12dc56186c515750e660c6818f0322266c08a89ae863b0e5c1ca83990b12160c0c68183031e189c1db8563252a1f1c32388e111821bcc39f877b0dc62b0c08a8a7085a71d6430d83ab0f5e1c6431083b10f3e064c0c681830c4e0edc0c882d30de6293c18e8ac112fe2cfc5008b3d16761ec41ac83010ac60a0c25f877f06ae492c0b080fe863b064c0c68183063a0c844dd811315c62b944aa88df15c1293e0c98183031e06445378a89150e250c4d18a85063a0c8446fc7b10602158c14184bf24961dfe47188c30e7e1dec37142d38eb2186c1d587af0e3218841d8879f031a063c32393d5063a0c843bf82d311af2a1c0898ae285a726ec38c81930306063c3d983010ac61d0446b88df11c620d4430924b186e4a549ed81130bde17b40b1894314fa2a0c16982790dae1cbc52753db832606344aa86e504f24f6657086c7155530de0c9818d186e044c4aa86e5096e2b843628ad4986f064c0c789430dca12dc54286c514f91dfe191862107621d643cf818d031e4f5c4888a890efe30dc34389a4a7af044c2e78ae4937706340c781911376044c4d152958f660c042b192950e814f560c9818d0306063c0c88ac112fe2cfc5378a01167a1ec42e783010ac61d0446f88e110c21b9459d86c5166617bc25b87c6a7a7189c1db865d0de54f4605687c510914abe06582f7255e05c295ad2b5158d4f3e0058630a79b0c0c177478f8ba61e3a9e5c6dd1d9d0ca6061832905494f2619382a5000e08629e3c3fb18a94f161868571021d4f0e13081bc8ab7156c37b873ea7834b4c3d740eb81d64efe2fe817ca6271a3498953bd861e1c2c3ab53bb851a02ea9dcc5090a1618a29dbc47308a94e6e343939aa76b0fcc2618106a7670dac142823ca3ff48642c791fea76311542608456a75f19f43c68776a75b174c23f53ab844e118c0b750e5882a43929d4c33b25054e9e30187aea74b13d45f453a38ba648242649330a7430aec38a539f818a16a4277539d81860a9418182a6a6531a0499452f386fe068c97981a0a737099c10d52df89824b0427792df09d94e663428456a72f0cd41708b86a72b29242f98454a72718d44035391804e02529c7c6370826199a178c0c305e14e3615d81a0a71718fc13186d8a71303bc079802b0a8d4e1e011809497e714842918bf298c72dcc2028c62a70b064c0c8804ca7070fdc02752e981864ba28a8c41d03e527060c68191018227023fac77b107505be92a867922a105360a6816f0ffe1fd29c0c7e5108d4dfe1ac8786a6fb189430d86430c8a153a9bdc1930322070c01f805516b1102620483fb16dd4de618381be89030c2c18181be813718b40f483b9046a120410c40998132000404d537786520ee21a7c05702e60d3c05e9375826e4dce2eb8128a6e3107401083f0a6df013402984d113d924ce4a980cb1265242618181a08dcb0a0c25f86e48aa30c042b18101121202b22a6c5510c2e15329b6c5670a8d4dae03d837d02e14da61de83bf098612c29b3c305050e06c40fb536586021cfa9b1c01d01f14d860639363054e46dc1c1817f0a764d829b1c0c707124b8c0bf93618bee13ba26ec58f09b94d7e31681c1037e0a8c1538381050e0c2c15c83b8a6bb15b42b283f2a6b708ec11c83b893cf0d9c4f3535980b6128c22943d1877a0f8499783cf0bb20f42419c1070db21a0c96744c5906613143795267804a18fc93353578d0a12a422942e980520ba40e053558a46136a9a9c28d033d4d2e31f801f03ae07346fb9281034209ac9a589d0a6a318e40df534f83ae007c31c851b034207349a6c1bf070e0c0c4e8534b803e4d2c18681a0a69701344f49260a6930e44301817ea68f17543cf53458f3e1c529a0c23126814d0e10c821b046a08c412f83b8a68308d431c81d9041206ec1bf81a106060ee299fc5f50eea1eba99ec68d071e0e1493f533b8ae615bc1e853398d1a0e1c1bf927ea66f) (ReplayFast.packedGroup 6 0x94451185c303061c2430983010326252c019874386ae040a384c0cf031a094448985e715761b2c36886308dfb06341f084a1156e192462d457f863a06341288913019e1bf43a1857f0bca1c2218ec18d04a2244c0548627076e1ed43d88b5715862b1c18e86f28e8706341288913019e0e642ab870990262afa349c627076e1a4a37ec18d0326252c31383b7097e12f45618ab70d27196c379457f819e06340c782511446170c0c9894b0732060c31383b70f8e184c47c881506ae15fc56186f327a6196c5498ab705fa156a2bfc0cf031a063c1288a230b86064c4a58399015218941da83b10c4e188436d82830afe1bd43d087570ea6293c3238635111e1a4c34a8ab915421bf455e8709155a0be42ad89ab156d1c261d886270c420edc121848303360f2c33346fd831a064c4a583b1076e1bf45568243032a066c549803f05fa07422bfc18d0326252c0c78a23076218849bf8ac70f421c2455682f90e8509460c9818f019e045449d890f0152063431383b704a229c437986c70d8a294404c807b25a62eea128c18f019e045448783990152189430d83b5031a0eac0c887ff04a230dc3c0881314be03cc0658bf50f461df2128c193031e045449d8a5100f612fc14187b50bd20e640c1856304a2184c3e48033015909460c7890f0c4a064c0c683b10c4e18842e085bd0afe29d4535879f0f4206243b282510c7a1b4404c8bb317621924283842914c91ffe06781150d9a1b4c128c18f121e18c20b1c0330aa1033e0c680cf1582058c59d825106fa1c1e3638b1a84a3063c0678a6f031a2b044918627076e058c59d86f303124a9c1ac85cf032228041288b3d0ac60c0438387fe90232ccc3648b1a8fff064c4bf818d1582060c36386c516362ccc13c85ef096e1fb20c4c3b10c424b4c3cf41638322033c5008251167a158c18087071246063c537819312fe063456083b503060ec431083b7050612fc0b492a70f3e058c0a3835106aa05145948b13121600c401f8af30336048c0fc823f0c7228420b1c923032228040c9897f031a2b040b2816106fa0dec2a88b1b16560c74018803f26ce2bca0a3c163097e0a0c3f683a3028e1f543f4885102be03fa0b1c28302c505a6141856306020d640c4816382d2058c1d187e901fd06261ac85cf097e0a0c2b183010fda05840c442518e0e033c49181911402094417b88728e0f033c491818d158202a40c787b50f622d5c59d92a70eca1afc3184251819e221c3ff8251032228040c78a6f032625fc0c68ac1015218941da8183076218841db83a32452211c3f4882d0a4e2044597884315e600fc44d8b370e0e1e843ab92a70c8e196c2e7888f03a22cec0ca869504862c4a421c0cf110e1ffc128819312fe02a49e98843097e2cea443c923031a2b041bd88738f022caa3ffc18f019e29bc0c68ac1076218841a8835916521ffc9534843832228040c78a6f032625fc0c68ac10c4a060c1d192290fd2149c4168b2f23561c1c59b85c90aba1fb40b180fe905b1fa42b0855a8e0f1bd438392a70b9e1e1a128c19312fe0a041418af327a62cea067c18d1376033c089891504a2155c2b18adf15c6204e312861b076a0eac393877c8a57063448a83730f022ad2128c18d019e044c0c98955122a0d2c4dd818304a22a6c01f828105fa20b457087b5097e14ac1b98ab50f022b8c325890b05fa0a0401f818d031e0ec41db806b1542040c12187e7032a204c17f452b85fa14aa416c193031a25540c186c50d8e2b5404c8aab096e27dc1ba8b4d27a109460c680cf022624544dd825105ee0c0455a878115c51ffe38487a08f03189430d83b507561ca43bed3c10ea909460678113031a2454054825106ea0c7c55586c715c21df457286d70d9a1e0430d83ab0eee1eba3c0c7a318e230f434886932392452c630477d876218843cf87650b050ac6345877684a3033c0898193031a2554128827905064f62128c183019e044c158834b108e1f944dd825102051d0e01981028bdb189c1db865f0de5156e0208102856306343da87b315c24f4c5714251819e063408989bb032600cc4aa40cf93760ed40c9818d0306063c1d88621076e28bc4a18377019e2a243d086f504a21c243838a5d15020d1c17c855d169e14ac52093d3150a0a0c42387e5241a040c1588031008206549858a788a5700fc14093810205094631083b1031e033c544879f0f42063451783771376189c1db8a870a561bcc542876504a20d241a38a4b14ba0aec1214251831e064c4a184bf0506158c18087b30dea063451781832496210c1d188e311861ffc41687d50e864d94324864b14f21b8c2f6855b04a21d0603d807d14b21b5c53e4251831e2444128858314b117b60c781931286063451786250c4e17bc2f6816714fa2a0c05683e10e7f00c4218455b8ce6156c45445838da618c22adc673031e064c4a18283031a28bc8c591910ab6296410186d7044e29f403e88508ab74dac03d913b04a514ae0c7862107621e7c48892d2863b186c1d58765134a4f02067c18d031e28bc1bb89bb069a033c54383010ac60c743bc82d2863b186c1d587af0f62063c0c9894303061c6418e86470e82238c9258279050629643638a84863b1c640548c710f62063c0c989430c4a06340c186270c420edc3798c6f150a0a0c3248693249629e455188e30e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc089895504f20a0c55586c71035051e0c6818901fe044c48a89bb028e0bdc18081511569051e07f834b030621249148861028e053c0c480ff022606340c9895501521a3c371881b0d8a1b1c4fb8ad4829f060c07f834b2452051c42488610f8a064c0c6818902262554054868f031e02ac035806d15422a8c35883f51035051e0c9818d031203fc0898955069602a4347818f097212fc551881b0d5a1ac44098aa100d6053a07fc0a912460d4407f41458d8218c207fc1911402182c3fa85630f6608bc0a2819312fe06345608923031202a40c183b10c4203fc59d8169050612fc0a38b3f02ca05841be837b0f3a154458d87b70cfa00c401f804115e62cbc20c936681ff03fc0c9897f0c220e6c589806b17351bde2e7878a8c23064c4bf82790e0d182e11780ff028a064c4bf8191140202a43478625076a060c443860b16aa1d5c32388691676049c32d8af300aa00fc5bb460b924615760548351a75e21ca117c1911402248c17b83010f6e05463c087f481ff06445008923015218941d886210dea08bc59f879d01fe0bdc18087b70e561fd207fc19312fe0544589827f028a0644500818301fe1844305856313921fd43fe8887074503fe05483b10c421bd41178b3f0f3a19f40c9897f02a22c4c035827f0322280449181890c4a06340c786270fa62cbc07f860d0b9a17244858aa3166e00c401f83cb15e6106421940ff832625fc0c88a0102a22c4c3e98b2f00d609fc37a8145031a2b040c48625030627243fb87f90ffa00fc3f28af301fe46ac0b087f50f660e8a117c3510fea1bdc59b86f91652064450083010aba064c4bf8151162601ac13f86f5028a02a43478625076a0ec431082c10a2e06541e5822f165e20b441443518dea064c4bf8151162609fc1a88b3b0f6205140c88a010c4a0ed40c18757110e049c32d8af3165e0bf441683a28abb1bd40c9897f02a22c4c13f8351167601ac0c88a010c4a0ed4598855d0fea1d5c093865b26f62bca2aec19312fe12e40a88b1300d609fc37a8625076a0ec431086f90dee2ca459b82c10a2e06541e18a9082a31bd40c9897f0c4a0ed41d8815110260e6c140828315e62cec09387f50df20dc4594439b82a2204c0c9897f031a2b04054835116761ac459884b900da0e6c3e280ab00f601f4408439b832625fc054815110260d4459d86b1166205143fd89cc86a31ec40a2819312fe0644500818d1582248c0c480a90d1e18941da818302d21fd43ab88870c8e1714461924b063b0bdc3c087b682a305140c9897f01521abc3598b3b166201b42e6831d0ff6054218ec19312fe12fc14180a90d1e0c720a2c18901520e6c1ce8355028a0d441ac8b1316522cfc3578b3b118e064c4bf84bf03222804054868f0c4a02bc48587d50aba158c4608b370fea1b9c32393bc918f064c4bf819100662802434c283097e21a2444c18f0326250c5378189015209fc1418a4b0d5e206a439c61b0756214630387ae908f12fc46385c4902b210c05493af031e243c40a484381524ebc0c4818d031e045c08c890d1029206e0c6818f150a044c57048158c360eac3d7872524751fd60c487f51679204e0c4818d031e4ada3ffc23704291fd60c6818f11ad1ede0c4818d031e2cac558811514bd1e1e44f877f913a1c123bec737039e39123b2c633100d1c2602c939a8d2b064c0c68ad5131e01ec59146938a7a13ba303c67b236517b633d82248aff12a49cc43f585061b8a18ec8610dc50bfe14184bf119d0bee2b183f484a30f040638b870c6213bc171937c815302a40c4c18d031e04ec5e04163a5f210fa07bc58b2295033e33787f481530bfc0c780cf04a204640c9818d022e24d40c48a31097e1ed448681830762188418e816301521b9446087c70b8203dc51a40a9819e094408c8117063a0bfc0c78193031a24d40c48a31097e0a0c3da8191132e02a431283b503060ec431083b70c8e15fc38c87a30f3e31c451a85c1069a1a5444888930f8e2a8429387b70f0e1bd43ab8a330602192c17d83a31432287c1b9819b14420b940f9457f82c6063c0c6890d0c360eac8dc87ae8aaf149c3c44163831e064c0c68935097e0a0c0c889970c4a0ed4319863d0c7e18ec36986d10eaa287404c8a29146601fc5dc8bad17662e9c324864b1602058a18ec18f031a24340c889970aae158c516881314650bfe0c780cf04a2045c08c818d0bce28a448686210da20bfc1a68347146a4b1c50f42ff84a2033c08c8117031a063c2f38a290dae28741ba8191132e24342f28a2d102628cc1808607032624d40c48a31097e0a0c3da86250306189c8d483a30c8e19243f48a2507c210c401881028313033c1288117023206340c781890bce0c720c4c0cf04a2046408b87090afe06340c7890d0c4e0edc3798189146a0d342e087b10c8e064c49a8191132e02a431283b503061f1c44988f9102a217c3c386f505fe2894020840d078617b451993d30ea601543d18b7a8bdb1bd40c6818f0c4a188437b851714550bfe37a818d031e243431383b70de6062451a8647032624d40c88997076a0ec434985ed1466286437c803f05020bfc40d8a1e8e1306340c8818f132e15842b18a250d2628ca2bfc251031a033c08c8117031e064c49a84b7063b1b14514425183260634128894b0efe0c7406783990afe30dc2b1818d031e) (ReplayFast.packedGroup 6 0x3344cd82790d8e2a92066c0a3031a063c51185c30326252c065818907320c042b187b301521a3c0c180cd01a6191c37488471585034e0c68193129618940c1862701a62b0c36288df0d8e2aec4258613154a0b241ab874300fe12542ad803107aa10c455b40d38d1e060c17f40cd831a06240518399019602a434786090b0e179c2f28abb157e03343628ac3031a064c4a583010ac6189431386fd07ea2304461882d0e861cfc55b40cd831a18243478647019a1b9c3748ac2819b06342c4818f1446170c489819312960e64180868f0762188446088bb105a149c55b888f0cb2293c8fd879c8197028c0c480a90d1e18941da8193031a06440658115022e252c4d78913158a033406991ab0eae049c55b864715861714460831d1059034e0518189019604540c6811712261572066c0a30312032c08a818d022e244c0548a9306a2062405180cb022e06440c68115135e064c4a5803f05022b1448980a90d1e18941da818f0ea61d5c31a80cd01a602bc035806d15421aac55c40d3831a064c4a583b50c4a1d5c0668647032226bc01f82810c421f443ea87e510be230444d86e7157a2b0c32d8ab70ac2205a066c4bf097a2b0c32d8ab68197028c0c480a90d1e18941da8193031e033440a87570196034c1cc893b01fa03fc25f84bd14e2196c53240ff8326063c49d8a37007e0a0407f80ac81fb064c0c7893b146e00fc17e818d14460ed431287570c8e1a3c0af86e914e2171446087e901f903fe0c9818f127628dc01f8281031a288c2f483b50c4a1d5c32381830c4206443e887d50f92217c46086e714e2196c02a8a65169215842068613078616f428b8a6a81a70ed431280a3102a1d5c3238189015206340c781191432034c3748a3081a706340c8818f0312028c08c8997032624d401f828105fa02a434784bf0b8a230446187d5101e02bc00a81d08197062405180cd076a189440a87570c8e02a434780cb235603fc0c9818f073224ec53880d314c903fe1da8625014620543ab8647031202a43478193031a063c0c88119126a265c5188a2501a70a0c25f85c50ac2010446087d5108202bc00b840c819b06340c78c37023228ca065c0a30c4a0ed40c780cb14e6205409340cb8146062431283b5031a063c08c8a331086049a051c189015218941da8193031e03fc4888a6f1286034c14082831482206c05187f50cba181c3aa40a3815203fc0698189031e29bc0c989430506206c051827f14961a941408a4104f229641cf818d145e06444d18911076a0eac2b181030202032406580cd14c62a0c0d8873105dd040e07f80d31112204c0c78193128609fc52580a9031229bc141881b0d6229ec2e584b9073a0e840c68a2f0d1e060c3f187e50a4e224c3c485ef02ca29f2053c15f02ce241408040a3831e064c4a18281148209e452c819113460ed41db80310082029c0518a790cbe07dc1368b7c81a706340c780ff145e064c4a18741031e03fc48880a9029e063c07f81911346064c4a1803301a6040c0c780ff14de063451783770326250c0548625076a060c05687d502d205c43fa8753028e278c9d78a5d16ae0d1c1d14171831e064c07f8943020602b43ea80d314de063451783770322268c05486250c360ed40c183ab0f660c042a883a30192032c066834914c62a0c52582ef0a961aa41284169831e064c07f8943020602b43ea818d145e06444d181690fea154406580cd14c61cbc541416981a6063c07f8a6f031a28bc1bb89110152060c0a3817107460d2452586a902d105c60c780ff122202a45ab867d02d31c9431841478322063c07f89a312220bdc3c08a6281a7063c0c680ff145e064c4a1816914fa034c03d86d714b1034e07f818f02d229f440981470b8e2a040c681890b962a8c3028a6f069a1ec40818a2f06ee06444d18193128624440c192af14c61e043fa830110920e8c3e28801015a05c40188041019a29e454183e101a505a60c780ff1026051c2e38a81031a06242e58aa30c0a29bc1a687b1020628bc1bb81911346064c4a18911030601f49578a630f021fd418088490f8a21d40568031008229e43ee80d3086a0f54249414f8c360eac3ac8850828f063c07f8a6f10260d343d88103031a28bc1bb81911346064c4a189110306053c0b28a7d00fa17bc95782fb028d05963ac861b0756063c07f87af0c7624440a8c6cb0c61053e0c780ff14de0d343d8818d145e0ddc0c889a3122202a434781830f1223ec92582f70602051e0a88a628207063c07f8a6f031a064c4a18911031202a425c84bf096e2a8c40d8a7d0d46051207fc18901521a3c0c680ff1376044c0a78165028e0e54190852b0fea158c0b4881327ae223c47a87e50206062407f8113031a064c4aa89bb029e05940a3839501521a3c190816927ae204c44788f9105a2b3447b886106ea2aac1b98ab5006200fc54d93670c8e197c2e2881a82d3062407f89bb0226053c0b281470a561fd42b1818d031e0dd45558373156a0c7c0c98955069602a434781830d8e206c25f816915421acc569806d0b9a08bc46087d510e21f1c0558469091e1b5c56a422f832606344aa8179897e0fd20b4c4bf00d608b441481790faa22ec05786e7006200fc3239367153505960c9818d031203fc089895501521ed43d8881b15ca1ab4569806d1695053e0c9818d0312)) (q (ReplayFast.packedGroup 6 0x7840dd465185ca06ea325c64b0ce219423c5c77b0ec11e061c38b868e870b0419e8303170d1d061c389d08e7f007c41b473186fe0e046c6472f8ede0d843ce472b88ae4ec496e42d980520b6498781be8e4b0e040e0471b8c2a185c28b47178c3e188c28b4707803e06fa37ec5f702f51be673787371cd11b9e183810a8d8f13ac36384ee8dc70e340c046d789361bac2ad46c78ba2145a362c5d50f311abe13193068d5b12c42f985f913b91aae1fe8c9c8d4b031c35246a9843a0c6494146a78b1a10fa352c2e505451a8e17181028d330b9406182a28cbb031c151465b8ba2176422a4659838e1922328c6791ca1192e73a86731c95192616781ad0afa47e2309c3df0c2312148c184568c1b0cf42c0416987f605a21c8c5a707224b7c22b460b804210741f94515867623f2289c5150c3a144a304c523278d181630286750cde39d2302ce7b0ce23a222f7c58b0cea45aa2f2ce710cde39aa2e6c7350e65172e24292ba8b7f16fc33b86731d11171600c8e048b7f39543378e508b73185c2d945b78cf204c22c4c6730d310bfe0c582fe8b0f0dfc9bb4583804e4c7a2b0c67710411576338929e8ab718f4419455187764e8a2a5cab3269514ae0309324898f0eec99844b987764cba25bc9d308a5020e3388082892b19c44f7449386b222fa08bc633022d0436260810c81570a0c055448f860a2422235c473272911a634191b2887b1ec445c440d8d021ffa1fac02527850e8633f93b6873f1a1c9c5439d846e4ca21cdc0c125450e6633d92c2872f4bd498c43958be24b521c9c67b25890e4634492da86fb016454c437b817e4a721bbc2271bc104ae0c6812a86e70cec38b43718cf210f21b4c05d1cad0d5e31b8b8886a70f0445b4351804226ca1a6c5cf111d0d262e78862819b02fc06640eb871203aa1a3c3690bc10c862b793bc863f00ac4e0431d8c6e4dc2180c391274d0bf6322926c85f72acc9a742c980ba4ba2140c573235509fe1dd933a84f3031c2754251862a4b2a117c385267d08b62ef896a83a31a3493f4189877e473a0b8c71b0ca905a627a8167a4ba05962908fcc829f0aec8d783190ca1051e11b81a2824f131c05c411986d6176c3cf41178dd21992086c4c3079d040e05f82a2815712fc05589c307e904062dc86150b6d03fe31f802901fb096c0e040d38a520f72066c2e70545032e2ea879c81530a1413840a78c5a11b41e784c308a5028e1d886210ed21e7a033c18d031e062405180670232045c05480cb014e179c51486d1121a47ec43940cb831a063c08b8119121a053a053c18d031e062406580a300ce045c0c88119132e158c0c989350f6602a43478183019a0e4c1ba8a1d01a6029c51a878911f21f1c25f86c71461029e05480cb0f6606240518067022e04640c68191031e265c2b180cd07260dd450e80d301fe20ac18f8397032624d43478183014e22544308101144e040c07e8aa0820701bc1164101814e1a3c0c6818f0201034e0c6818f121a17042df8a35144e1a9c2c140cd831a063c0c480cb0146019c08b81910232265c2b18193126a1ecc054868f019a230c0698aa1069209fc07f860d0b8216fc51a8a2702031ab43718a3081ff23ec347818d0306063c3098789014e28d2069c18f0326063449a818301a6184c25c84bf144e1ac451840d3831a063c07f40cd819606240518067022e06340c8818f0232265c1808193126a1ecc054818301a62a8406680ff8b8216fc51a86b3144d03360c4818f031a028c03381190306032c3d98117032624d40c889970602034c550856301521a3c0668a3501fb1abc17f8a3081a70d2413f924a819b032c0c480a300ce045c0c68191031e04644cb83010ac6064c49a87b301521a3c0c1834d0f12492c47c828304fe1f1c5188aa109721ac451340a7831e064c0c68935097212fc51386ad1461019e05181890152063403393af014e04544898872814f063c0548067275e243c43940678196062405183990602158c3d980a90326060c0c780cd0bd2045449d80fd14e20a0c25f8067148e029c06985c10b7e293c3598a66814f063c0518189019a04540c9893b00660e62033c0a30312033408a8399020602a40c480a3014e033408a818f0b7e299c2de8a6b032624ec07e8a71097e0a0c06583990602158c34780ff02be04043f387c500ce02ba081c18f032600cc49d40ff8326063c49d84bf0506189431080ad0faa23042e286490a2e0f2c53240a78326063c0518189019a045449d80fd14e212fc14185e901960e6418085630f66060c30987c90066029c05640fd8326063c0518189019a045449d85e901960e6418085630f6602a4347818301fe03f451b81030c2622543e387c910de23e40a38a4704fe049c53386ad021a1fb41be86c714a1051e07f818f0d1e0ed41d886af149e0d4c1b88a5a824f064c0c7893b0c4a189c13f806f015e11ac01880410786299432f84328207028c0c480cd022a063c0c98103127503f605481890146045407f8193031e24ec2f480cb07320c042b187b3030603f4081c4b711c103fe0c785c10b7e293c3568a6681fb00fc14080d3814e184c3e480ac819b06340668a930196028c0c480a911be0e640c68193129600fc0c78a230b860c042b187b30d1e060c3a188c30c26179c55d80d30d8a2b0a069c64b0b8903360c681931296) (q (ReplayFast.packedGroup 6 0xa6c06b8f1514fa2a1479e8f210a461ff206bc0bf13e6035c74c8a3314ea288c39dc5210ff9035e06189f3059e149439d89ab1d7a27dc2c580d7114b0f148bd473b8a4a0b3c4f988a5062e035e00184db251a215443b83f707fa2a3488b8ab101ae1cec0d648a59e2e3c2c3fed2190cea229214dced915022a0c55187fd1db5046626a89f3017e15340618b2b02323c5453e8a851e7a163c507848523924c4c2e985f50b65046605f83c311ae27cc1e182cf0a4a046414d89f7031218cc54483fb14d349749548858853727cc14d831789ea00641e2917b1602163c0e18f3b271a3b4a14dc525017e3c5c90c8877105a2a345348e0c82331494167800709aa136c43b8a8d222e233406b82cb035a1c8407d824503861cd4983821704360a7414d8331165a0c5c289865b0a1e1c44312811904660ee2595c9f31db22a045418ee70b1e45ec1fd8edf165318cc0c44b238f1a1ad258dc5250c912c4e1e3914a93e727cc00c801708760f0c6af88cf16fe208a579c0c31d6e2f044114ad385c246ba4f9c63d001627cc21d923b1de52a6e0af91fe93e7002c54d89f3247610ec78e49f380062b4c061894a8daf12bc922931904da27cc1f885670dae10ca572c63d24752b8e33c86751ee52b86374866695431e3455047dd8e224c843ee4ad583862e62550c7150e22196c550482b90561ba40964ad38cf238ea20dc41b07dd2b363c687148fbb15bc3aa425188be36e206ec2510c1607b406e87dc958f16c40334ac58cf608dc9814ac3a06619d48234ac1957e42c433a90c4957f19dc33c9102957b175435a4abb82be0482411c68110452ae655b9239218d2ade33b8679220d2ad62c68bfb0d4d2ac665d8675195d2ab600584689047001c11b88229557002c8fd4aa58cea162c8ba4aa39dce19d476d4aa18ade143a54dc63d23812a6605f8e949527030c7014a8981863ad243ec80d0af621f2543c2c301e52a1605f8ea2950702fc749443b8c7a10ea540c0c31d5129f60618eba94f702fc7a74a798d12115a52dcab314b510ee21d800b238129d605f8ea4944702fc74d443b944610ec4d5845d0ce2000c4ed917314e129ce0058a1094e3030c75e4a6f81863aaa21dca23000610ec4a14a6b801646e221dc671087529a60af87f08877117421d4a678d16086a128c1ed083a09443ee4a658b2210fa527c00303b2293a531c1a314bf1c4c08c871094bb1a24318425184a219a252dd31b1bee075c0e681bf03420a141c384810771146e28d81d903424d340cf4a5989022742528c0171ac11eee0af87ba949f068414c81be825b12bc136855b26310396072812c94971c543878a47861e4b5a520c779274128de0eb938c946b121422c9312946702fc0618e8e946302fc7484a2f817e030c79f4a2b818e3e1a072c003095e099c92280e5245d278e00b8d6282a70d7c0a9412d825a278a511c017234928861118202943f14f492244ad895a12743144a1d8cf23b0250cd167254927be33889ee9403005c6a249f781863aba417c0c31d4d1fee41787fa90574914257826d2632499c4f9882b25a127ce92284af04da4c6493392d100920fc221dc58d087504b6001870904ce12bc096922e91cf149447349ef8ce63bb2473c8e723f127a68b688d28a6314c420d83f281d7000c003924504da4c6425780eb0139278e0018007095e1c249228267013a0e0c9df482d8006001c254882c93a74b6491749cd817e3a5a4e4c0c71e4d27060638f1893771634338914c9227031c489490f818e243a4d9c5231415214605f8850935f123491988dc9357030c75849a58a3223724d1c6791149265e133899693373a4c0608edc932f000c003821b245e0c648c9498f8a4623924bfc48d180522061fd87f889f313e46348c6711010bce2c682f312d713d494d495580323b1a4a5c0171ab9250e00b8d68927719bc7914923803222fa48ac0171ad5244e05f8f569223089c8ef488f82be223a487c0bf1d392436300817c916f031c45b4905817e235a47ec0151ac923ee47a8da091f319cc46748f5802a3b0a474c0191d21210627a884082ab13d49aa4125824a0552471c0bf1ab5238605f8e9e90ab1fe442a9354897719cc25d48df802e3ba246bcd5b002e3a5a467cd6f002e3c0a463cd75002e3c22461c66f11d1230602689e900a522fe00b8d5e917313d479a48b781863aca44dc0c31f3d22561619318912707dc0ce488f8a520362444c0191d7d221e0098cb090e731cc80c487180323b22437c5ad08ad21a63398677209d218e7e2866f1f7d1cee0e1873a90bf19cc11189f890a3030c7a148498cde18aa423c1c1060a06f2416c82d08ad20ae148882a9087467c3f84841817e3a8241bc1d724cd021e04f80869067217443f8612905b1c2413392d9013920ae0de81c1060a07e2414c0111961208600c8efc903700446574817867a086240ac40513e5204629188109027004400c8caa902316348be47ed8fda0132407c01119412006291918126a91ffe1c6817c8ffb148c42647f98a460f723fbc26303811fd62e28e0a8fdb4804085857500a11fa62f98dd48fcf146493e47e597f649523f1c53f07e51f76001841d00a508fe1b1823e8fa70c3c3ab47d18cee227a355c3fb0d551f2612d81ba8f8f0d6c5c347c5915a1c123dbc4a50f5d1ece2b285168f0f1dec337878683c3) (ReplayFast.packedGroup 6 0x4b760c9818d004a09b404945458056151296dc28b03ed36ee00d8dbaa5ab0e141a152cb882a104c0fb52c78bb214428d2c73923494b160ea82b303414b0e13f8754836f06dc15152bb81fa07041c683b8a56f0aec38952b583ca4d4c02a4f43818e0e0c7a152afa50a042a954c1a125de068a3e3c2e50f8e1a92328c6430ca14a9e32182e501f91e6e73d81bb037a0b94016854e8bb71e6c3d085970bb62fe2951c05b01394a7e063929f0d4a0c8415d931104f14a7e3aa92d70ade13aa94ec1db04b2378a94ac02d04b606f4149855aa3d31e6c9a391e90f3d4a2e186865ca50b15ac2b884eaa4ff15c4373526d87a610a288ac567222949a60cd8714a49715942ed8628a4870e2407a817aa4673e1c0be817f004603d287bc01d01dd43be1e7850e9fab130423d847d0bbe1ada3fecfd71faa1ff48774fd7a45e43dc2c88fd6a45f16342c58fdc8f730efc3dc52298c5a1ad2913c28d0479489618281a089a71a1c10d42898512085a14ac4d305294886118921b83ca067a734c2bb1cd136d61458db4a41b0d9409451e98a0a13b28edc1c9080a2c020b6c30302d9205e33d86ed25cd1d0618188170e8246ea8e7d3af0bea17442d842e984d60ba2176c2ed005206fa072c05901ca00328dac41f0ccd3f2e12d81dd0375095e13282569f933f247e5858d0b1e438a7e5d0e90b2243627e4cfd31f96162c7e44f9d95163e9c7cf858b1f392a2e54585910b1e40ca8d5c4070a4640ba8d4c68d00c20cc491251a5805203ba3d9c0c709de1ecc5fc519385ba06e2395c65b0e55460e030868d042d4606063921b0a820b9c0669363278a03ca081c2d5017e00a47ec810295df02fc5775175970e4f342c05173a3d203628a6cfa30ef63e922dcc5d10b7214425e2ced7178a3b72863c8250b653f6616b830d01dd3e1e06192689ee7030c09b8f4387120a9a74fc235244d39be0e98e6e921b024c48680969d13090c340821a9cf700a417181b89ceb0cec02e8212852b0a5405c4e7186620cf43d74e6f8462067a735c00305760a8c734d2f30549395e0018bf509d537de0ec81a098e7076431c86bd037531c638a870f0ae60c3c3aa4c6f805614cc08780ee98d31ba44f2c6b90d6a0dac4f24c678a0e13aa395c5650e55316e2e885650be218a261ed2110ccd2fd65fa9208887f117c21f4c37899e1ad25fdd3b107ca115a0d4c8e503521a9a5fac3d325fa13b25f8c67314312fbe02f8d8690571dec3bf409b83ca026a3dac63d10550bfe3da82fe914b1a1c4524bbf877e297252dc01f14b5037631b80dc949f18e452743918d120e422a8c55107a5269e33b89a6956f19cc55b412d804a04b247ac3c1142114c632085308fef18fc3fb486f802e23d2357c6870d5d081e33b8206902f1a2c40b446b8cfe11aa305c05f10dd0e5e31b860a86fb0e5c012837c86f700a41bd4b9b877e009c6dd4811891a20424cfc3bf133d2e66016864514b52e26131863f03792d5e33c867321e1095e12b83b88daf00b4322812d24ce1b5c5aac29309892d3e145836b04811c1e31c81e30e0d2d3681c8679201d2cde002851a966b1de48da4b338af64e62598c01319f12bce0098cf290630efc4184add8946490a56ac0171b5d2ab63c6922095431ba43314a85817e3d52482c4691509035e06b83c3120929fe59a8a7f02262b72537c0bf1d3128de35f86b493e71a2455049aba25e445c1ed8ad50355220627a8fd881af27cc4408019105e27dc06b89ab062e19e43388af314dd035e4f9888113ee035c00580070d122ab453e8b33101a28dc5378b4d15120fec8bd857b08ae12a4549832516ae2a0251bc9f3110227dc5568a7d1666203406b8007146e2e245404a37a3a20b2a437c68910dd220651b8b37110128de06b88810d1219b44f98b131e15220644084f5166200645568b5500260f14599917b11a616347638f21169e3b6c6578a371e3d2d565aa88809713002c5abc63f14b92d5600580d716620f148bd857b14ba001c36884569103002c8ed8b3100164d5443b912f119a22045568b55062e19cc5ab8b4f1dbe17b47704b5780163cc42f68f3696ab005c598935510ee233488b80d71ae62d545a78ed496ab35cc00391bb048a0b2c6b04b4f8a464a2a556caad01ad2d3606b8b4b80164b4a334c7350cd12d26315885b0a420f741e2928c967f07649a842018342068c0e1821d040206aa59ec3f70ff12cee2c5845d02dd136e29084da966f19b418b4b3390b645b43fc83c526a928d62e584de905b1a344164a31946a0f6a4d9c58f1365146e31c851a8e8b1d14387478b8cde1e2a420c6190b65124e31a818885371b340e040d781ae030c14d8ebd14de19dc4f989f714660c5e2918a3125190a6e59884930a46210414d89e3062e28c6450912f078a1fe218bc00b0cda18c431f863b1dce0c5c79e49e38cee2bda14dc8411662124c06b829b1df121062498b3126aa45b4420862b002e19dc6ba484181ae278a249c0d7017e3a5453a8bbf0cee163c191916b0c5644948ba84f110821fcc8949147023e08143b08779274228c4111822109252cc64f980171acd2cbe33d86ba965b2cb487a8679215d2cb633b86752145035e00591cb01ad2c4e2c68b1322d52cae31d818881af1a1c06b88a58016476a3fec58f21e90a6e2c788a481af1a1c06b41198a42486206bc9f30232)))) (q (q (ReplayFast.packedGroup 6 0x286a0ffc1ff00da1cf20ffc193031e25b403b893e81530ed41d883b707562d645c883fd104d029605480a50c864be4312861b076a155c3d1840925fa000c00281ff05ca4a7c31886990e66066c366879a881302943d192fd01864bf436780a9014a190c20441ffa5fa02a405286430c3606340c786210b5e07fc09c46cf8c3606340c786210012002c1e085af0271155e05480a50c864be40ec855705ca06fa2abc0a9014a190c1d883b7000a4c42052c0a501520ec41db92dd0012155a2c1c0570271029605483b1076e02941de855784960902204c1ff00190296054837b177a4be4054837b0812189430d854f0c4e12c45598bd316ba155c0528b9e8aaf148c2948c6a88132f4c31280a906f6186c2a789dd0af610242ab852917c1155e054837b17422fac5f3848d231d102631280a906f6186c2a789dd0af60f0420486310cda2e7c4d78bd4881318fc05442f98aae1024620424b8c7e48ea052c0a5137100e60ec8639037500d60c98191007200d449840a98152001c000930f25f2064c0c88583049601340cd81ed05f21b3c5f58c4d183e1e0c62c46cfa61e2f4c98780a90002001c2c192f90322064c125804d03360be402783f703861b3c5f68c21160231ac31d81fe8d9f092c97c80a9032200040c9804d03da160c987800703360be41528319009e0fdc10e86cf177a1e0e29183a305860a8a367cc1917ca19e43c187f885f3189430d818d032203c4066854684970ed41d883b7075647c49878bd325f24c3c054858317aa001c000821d0c4a186c1da818d0c4e18841d581910f12144436784312412155c17c863b0a8e03c4177824b054e19e418c8205103244bc1ee8aa717e6311a3c4c3b5076e4e340fb86cf8c6607fa34dc2e701dd160e5ea82f925f218cc1da863b01524c3c1d883b707561a6c16191f1000206440c68007076a0eac17780f10a32064c2c18679185e30ec61a83a3009a4e345b48c39080a1cdc459469b85f24be431d86330152001c000930f043a189430d8193031a189c0c880ef05460a9c2a7819b05760c64277804d0d8e15ec21883cf179611640b74583876a001c000818d0756064417780f117a6146431281930c4e06441d181a1009a0a5c21880670af61384904855703ea0f7442b885d10ce462c22081af090a09149688b748aaf1024624840516d90e8e1da8193076e06440e181f7270607d21bad2890697446495242f983fe02a2124c24d224d07fe004930a81534c3c312861b032606340c880a903fe008c4e792f30d9e1b5405f80ef01e20b9c8a9854683ff155c9878bd301522f540ff8003000a092417c8bcb031a063c09b83190af64be410e819307620edc33c816f040a116440c881f222e453c12084410cf6121404c82450356070c1a592c90d690d2e1d886210ede4e343ce42f983fe0924054801b000a000c5ea83b507564bf434186310c6618ec177824b242619e497e857b043a064c0c683b1076e05bc1028459103e453c1208441090a026436192290ede0a9a125cbe716d230d48ed8c3a849302a400d800500064c3c97c86250c360ed40c6818f0c4e18841db813925fa1a0c31886330c7607dc2188583271a1444100d20915d507fe0548bd525f208740c9818d031e024c04a82450daa1b2424286cf0492092c033813906324bf431883c1179619e40ff82011032066c89789ab270a1e8c1ef83db17e6318a125c61b0c4249040c6818f026e454c4eb42498152064c0c68093012a1b3c36a93ce827b091491e40af831a0644897911707be06bc28c8a8681532f54125930f0c36189c25883ab01524be45cf80af091a2f4a057c679043a1a6c39e878923c21f2c1b892b106960dd4126824910ca30748978065031a064409e83db16a2064c0c6818303220fdc02084bd16ce02bc02a87d503360e8c17c8aae8f131cf40c8818d027a08740368b8b17224a241268819225e445c926473d831a063c52a807b14511a6e0c98975049a155e1da83b1076e0eac8f8424ba61e186c31384b1075602a41da83b1076e30c48f68c2f175222ec2ab8c2f091a063c0c9893f031a092c12783b1076e09045c6869b00e6262234dc399186a19ec347818f032624fc5a986250c360ed40c6818307561acc35889930db20d642e7863b0f5e1d5461d875913221e2439e869a8aaf22ec246861b031a063c1d883b7075601ec5148241171a1a3c33d806d15a21acc3588adb0db2155c56b48bb891a22ea590c01d009d22ee0c98975031e295430d83b1076e0eac1208b8d0d1e19ec0368b210d661ac459386d9164a155e1ac85cf0c7605e43d788bb0eb2155a926c1ab249a4dea97ec61b076218841d592fca62348ec1204ae5877a2b92987c3bd0c7a4c2e91d83b1076e0902981c193031a12bc9c852fd868616d40334aeb954e2f3a4ebc61b0c4216c419f85ae87d306340c883e707d202fc0784979832606444eb8975007e2baa34ac193031a25e434a4fdb9fb6080a97cc3b1076e08f2563c61b0c42083402e8ac6a5eb00744cf52f3832606349c352e9801e2dfa5bbc1cf0392301a5bac3ab0152260c5d38bb303922d6a4c1c193031a260a4c3c625076a1d5c0c9818d16b62dd45bc8b770e6e261a96fc6410c6136ee1df8dba98a7005c5bf440988122dd41fe8c52954f004c5ae4983954e260c4b880811299260e0c9818d1305) (q (ReplayFast.packedGroup 6 0x1ec54b41138d120efc11240a384021114020806707560ec402f83430d1206340c880bf01de0a5c0ff83b700de0dec13883bf044a06340c880ef01e2019c31283b50eaa044c051878d0e21028e051871082270ed41db81f70586146431286270866068423986f30ab610c44c1898702262e9a219c6250c36189c3108517086613b40ba8546840302fc1df800c8227064c0c6807f03ea256c5748a9500f62eb203fc1c50392305a037c193031a01ba020c193031a1b3c020806f8046016c254809480831b3c020818d23020eac2d3861b0f5d010605f837b031a0644020851901e603c4173802b00de30846148521183901be0c8818d017e010428c80f1003a00ac00080f305860dec367806f0322063405f851901e200ac07982e717c214845e9406f876e0eac13883bf18662ec45b9824d254a2024894807f00de2dcc6278625076a064c1d88627076e0eac8e28c650bda30fc2188c63014225c203fc18d031e16b409b8c6d0632468203ec0a1044225a2037c3b5032606340c783b1076e0eac5d88c3f180a0934050893902262522020c6cf0322189430d818d017e010416191cd271101061bd86cf017e06340c8804105ce07fc2a290f700de2e7a03bc00f16b501be312862700de10ac2188685272501be1db83ab04e201bc31d83bf0c62111c1e7406f80020efc037863b089618c2037c3b1076e260c17c80a90c6a01bc229806b0cfe0902037c3bf088e18c2020c3b707560dec1388041173e1b3c1d883b7048219fc1df80bf0c4a186c0c68621032201bc03b80f1001a151c56c844907d243bc34d820080ef000400e8a4915d501be0c886250c36063405f93890d9e0efc1bd857b090a113400687d9005603b40378077140609348be8c3280ef064c3e58c2e80df30848be8c1c80830644312861b031a02fc9c483b707560dec13886cf077e064c0c78041174e2e2c0378443089a00343ec80ed16ce02844a0896f00ee262a037c3bf017e0dec0c9818d00d6112400687d901da2d9c41380a123d62632020c7d50322189430d818d017e4e241db83ab06f609c436783bf0af601040068449089a01bc5d884df181621da037c06b172a1efc5c6406b832606340c7806f131201f4587806b14a501f603d807f15a101061db83ab06f609c43678193031a063c015801d01da01045d48b8d16d2209c05091eb128225bc4c680770886262a020c19300fa2eb45be8b5b104e01044b781fd044225f48c38ba48083064443689cb008200fc0fa486d831e07f4110806b174a461c53648278326063c52b897700d62c4203ec193031a063c1268a57155225dc588807d00d6280c5c847d586f631ac61d8c29177221f495246cf817e0dec2bd861b031a063c3108191014a1b3c2d885af05e2055c0008057058603c428c87d5104e13c41da83b1076e0eac8f1857b17ae268c26c48278af6209c6108c191716336422c845f07a6306a413c3b7075609c42bd83b507620edc1d58b9f23c62dfc9528679101a453c92a8441090a01ba3eacc591862307c5d787bf8f7e4a92367cbd517960c7c5e987d5031a064405f86cf004603bc16180f109c2146433c831f078215ec0c9829b104e450404c4827848a06bc406880910b6453c89483dd24aa0fdc90480a905f20ddc22f85ed189504f60118193031a273c09e80948fab0dec5e346cf8cf20c7c0c680a5017e0dec2bd8627076e0eac0c886ad04e22e7c3ea8c1d135e1464078801d0d9d1f5633c831f0af609343ea882724aa01bc5c8482790ca21b488b9191254a46541618319170d1f562bd848d088202bc432434b869646523e5cb9116de093405089768f3b08848ac479b832606344ad807d15291e260c9818f127a29dc4c0806b16291e0e23983ce8eaf1014611473d86321e2a367cb8b001e2d9a34dc19303222c8234ccb5b080a2eca19cc41324110a6e0c98191009a013c0e183f703e90a060c98191009a013c21283a284932de42a08b72826b02940cf81350c76092491d8469031a186c310818f25fa030c09c85af026e0c6431380a5275a15ec1d8879f0c4a068c15d8297050213841e98bdd053602946188c5f18c22e4c62282270ef6119458c429b96fe4eac5e542818d8e1ccc14083ce84931e8c36792fc826b18ec0008007001218c40ff813505ca0a6a0ffc18d03221a6a09ac00908d218ec91d86310d96029497e8057033e00041da83b7026a041c1f8853d25962dfc30d86210b5e019c18c83b7075609c40ff8baf17522eec5da8bb11756089c59d41ff8c3618842d7869517aa2f5c2c58be2826b0edc1d592fd00ae09c405281a305761884313847f001218c4336819f0386189430d83b504921a640ff83390a3204d42d78067052e1ccc3ab87eb16de2d7c2918b728d332ebc5d48bbb176a2edc2abc46308110ce6052806f0d32029419c913f1862317462f8c610813089c067424997162df45c6824d234d04d6310862725fa11fc02b80070c4a13bc363857b026a0f3c5c383f7058610245c58b9316fa2e445c6848d049110261db83ab04e20294204806f0aae1a6660f8c19184a30742468227162d155e0528557067330bc62b824d0671155e7158bd488132ebc8b18bb483ff064c0c6806f01422622037c193031a07fc037840900ee251c04089688813064c0c6818f1272020449a406f831a063c037807d00da) (ReplayFast.packedGroup 6 0xdec1da8193076e064434d91510099010605f80410592186c0c6862103222f4c1de831f005603bc4cf800d0b622b1c8c38066806b02fc0c68191006a0b0c87b8043a5d22d7201ac37b178e02fc0c68191006a14640788023173e06440c680bf006a1464078806f006201ac1ea86250c4e010c42e83db00da01ec051843100fa07243cd407b8c8e01f2036c06f00622baa021c0bf0c4a462c5d181ad038607145eb807d17864e34363403580de00c41ea86250c4e0f740fa885d0392462c0d78035008601b403e842a80db064c0c6898500f62b2a021c06d173d00d60368b9f0c4a0f5430d80430a8e0f7442e918b035e091403781f5039201b401880bf0082189c01a80ed00fa10ac4c1899f0d5901f6020807717b500d601a806e80ef1a1c3b2406f817e06340c8806f0a3201dc078406f80de01de00e8b5c80df2d741bd829b1716005c60d837b05022f1a036c0bf008206340c8802300b204f416180ee80d7010c1ea80bf00820b24312861b031a064426a854701e20074035806d16c501ae021806b0a422f82035c06f0322063405f862507aa186c02184d50a8e03c4000938905860dec02083dd10b2217443d88d1231601ac8dd8723048a06bc614406f8322063405f862507aa186c02184d50a8e03c400e800127120b0c1bd804116ce2de4290925d10b2217443d918b243206bc8e88b7a808702fc02082c9031a064438c82e701e643dc1538519067a010c42c887b00de2d8c124921916f501be0c69181076a0ec41db83ab00de003c61f406f831a064417380f30a32010405f82a7067a010c42c887b00d601b602082c9001e2e0a035d219001e2e72021c18d05ce06444d680f280832dfc05f86250c3606340c88043004603c40ff806b00824c0c2a383c10fb10106020806700de02fc021806d06f601ac0c68191004603bc14b81ff25fa03c405486250c360ed40c98621076e002434d804d03e6107421284190cc2151c3b691f317f101b60c6818f0b0501ae0548015001e2d92021c20100ee0804054806f014a010406483b5032606340c783b1076e0eac1bd827103e2010c8f68b69181207140508965126e25144ac89570b860d5408a85e9049e0532021c3b701520ed4100837b03e20eac138807d00d601bc052804100ce0c640c9819100da301c5b280af049a02846088959125e010c03f841312e101b60c9818d031e08840078b67049a25a454f8a4500da4ac2100c06b01520ed40c983b70322007434d804d084a0dec0f9407d815201bc00a8c1480d702a403780a50082019c18c81930c4e18841db83ab08f60dec138820105f201ac24283e1074630c460f8b7100fa30521d1c45f07450f860c98c2b18362db4606807d849a01f21d1c3b7076a07c40c983a3180e2d94604824d014225ca1d1c3b503260ec41db83ab074647b45b481c5014225721d1c22123c10be61db83b503e21884313847b014a2d6c5d28ba717522ebc5d58221038a117c5734201815208045d28019175508060c8818d00de02fc00e80f1076e0eac1bd82710c42189c23d80a50c3601ac25883e10d3502a61bd806f014a02fc0208067031a0644054918721ed02a60378201014a02fc02086250c3606340c786270c420edc1d583a302720be41ea842b07d2008c13884b108f6100c054806b173d100e3c4898316f90fa6312818d031e02fc02083a302720be41ea861b032203c40ff8547078200321d1c06f014a02fc0208067031a0644000918701dd0be617c806f014a068a17cc04100ce0eac0378201017e189430d83b5031a189c31083b703220a5c15d80f301de31bc28b8023096231345d68c0109da09c434a858d189d080603780a5017e0104033818d031e06441dd81a304020a5c077800102724b4c97e40af8cf212341269195015e2062100c06f014a068c0cf80bf0082019c0c6819101460a5c07740a3876a0edc014916e80df01bc000804100ce0eac1d8818d031e02fc09c83430d12115c36883bf00de0004020806707560ec40c6818f017e04e452e834280df02fc1bd806f077e0104033818d07620eac0c880f101de0b0c14b820100be0d0c34480a305f20e8c112806707560ec41a18689089e146418c840307d22e7a201c3b7076208f403383ab06861a242278bbf0d821ae21f4c3b7076208f41da81f103260fa460c8c2516ce301c6118b8b04462ddc050895687d31214250844300fe06b4406880910b644a41ef8c2f18ae09348e243a3876a0edc1128b1e85f3010403383ab0762080402f83430d12028c2278485031a064405f80ef058603c428c81ff06f60efc312861b0326189c34d804d07ee0f8420c854708522fe42838bd307460f6c6148c23184e060e42c88d123f1028e020806707560ec4100805f068606340c880bf01e207fc1df86250c36189c08980a30d36060c2a3842907962fe20c1c1930c4e18840c883e9055a47ec24140a3808202fc0ff8191031a03c403380ef04020a5c1d583b100be0d0c0898445076e01bc1bd8271086a189430d83b50c42028c1fb81f702ea151c17c84d517f2068423985070f42100c0c186991759060e03383ab07620d0c3ac81830d29100e60e875716cd060e0c68183088601fc22384330f6217042f384b50b26223444588751096100c248444795da2c140408a9c88872d6400a8b648867064c0c6897912be))) (q (ReplayFast.packedGroup 6 0x4361bf81a303420c141d840db821a103c0ba408b8c72378c00f83bb084a20fc3eb80db00a21334907808b1bbd24be95785710dce4a2a350c1a30d760aa459a446588ca089c350492d867a22ee15288bb054d242e0af852323fd0d7e2d4846d08e2017c27f81ff06be17f49cf435f828204e41af85e08caf195c91548c58e6e391245dc30303a24a0c99c82f89167014c58e9208911b1914949488b80ba21f6340823700de086410b81a326460a1c39f48758e1611cc07643d1a5ca0bf426083d090db346407c486b80c20e42427c13902fa04fa425c6752195209e24692768e0749443814823a37e39623f4c5a709d912c64ee84b117f11f8e05f813326c246023eac463019d1f2e06182a5273a0be23dfc05d02ae124428a451d8a3a041a3d0c453089e017c3b6479b803a02f43dc4789866a0e2c15346f7871e1eba372c6b527661ae21acc56703fd02b637289c3015900ce0198e46869b0d6437b4187830e173c80d834c8edb17dc0bf475b93e20bba09bc1370276017c2d7417d8706060206fc0df0c0605f2393c4cd277512fe3939296815b12fc05647578a7213ba3a0c1c101fa1204153873f86b60e040fa472b8346068414f81b70e4b1c941d8455b805a19142ad81c0897300b432281bd252606840cf838709711c2e52483a104e21e0a383c4ff03fd1b3e1bd82351cde46a496281f48d63089c24a86ad8eb6081234dc8d924b9128628384a08d3318cc57046958ae619ae26181fe8ca73afc0e48eca8c93071c65346299ec63da42908f648c4f148c3138f5e8937126c0ff462780323de2312c4cb0cc51886921817e8c374f2c764460f903e1fcc08f45e985161ada141cf0311723c9a056c2830159178e18692008b87191493e93b50be607fa115c5f30ba213fc21981ff04e208aa2e0c02302e603c2099d1810a82063c09989dc8b3f00ac3f145938bee17f44ee4561835e467c06c436d8882267a0efc3230ac1076e0ed81df03e905662f1836d02b1161e2608583883e0f3a2bfc4eb0fd213ba2b1c507098d107620e802100a115462b285468a8b162c8a1452b956e48e455c86712175146e24691d6898f131c2754517a31206aa019c0331cd113660198e6a898f00cc5fa44b98066296212bc03304ad12de019924a896300cc39544ad80662fea250c0331cad12460198740889b00cc62d416d806605b2225c0332551111e01992ba888b00cc59b44438066146a220c033104510ce01984ac872300cc1c8441980664ee2201c0330b0d026e019809a87d300cc9a143e580664d6a1cec03307390f86019855087af00cc9af43d180660f421dcc03326810ede01992f0876b00cc29543b180664bba1d5c033098d0e8e01984b886f700cc99b435580664cca18fc033096d0be601989d0859300cc94c42ab8066167a14dc03313d50a2601989d4850300cc4624271806621aa127c03307c90926019884e840300cc8f741ff806618a20fac033077107c6207846d079d064e33a858b02c506463f892910595036e383873f01b649fa0c7c2e7054d063602d857e829b067c0d083cf24121ac4333866b0c6a15bc385830f0ea5052611c8293033d04f602d846a826b00cc32085d10a1e14f49da8149020d048605c89ed0511034605f82e726c502960788307021d01ee01980c1082a14fc1f783f300f648241cd92c1098213fc0a4407f8c8618c203ec6370c1d01ee1f183ce80d319e422040659f421362021c001009d00de239867f0d6900d629e927c806700cc0f88043014a064c0c8842503da0152019c0a5006a189430d8193032207c40198b7f001e2d741568065006e153a032c00f16ba06440528193055a2f4c03f806900ca14a401b8be080cb003c5ae8ab3006a0ed41d58065006e0bba032c193031e2984032897a80d301fc0c9818d031e064406889a100ca24ca01bc0a5077618ec8e586310d0a04d2019c1f100d200cc5bf8b5d00fa029490483cf00fe064c0c882ad156604f402a804f0386000400d80370a0e2f6c5e98bc7173e2f7c0908649029a2f84270807b090a12349cc8bd480f702941dd861b0c4e01ec31d91c1096104865e9851907ae01ec15584ee80fb064c0c6818f129a0194512407b832606340c78a2900ca254201bc191014a064c156807f006a189430d854902420532019c18d032201ec0198037136101a603e806916fd046e1dd846880d3029400780690796046a090cbd30a462f5a08dc519014a01fc0c9819104f22d745eb82ad0a462f4a034c193031a063c08d893500d2289a08dc193031a01cc032894e80fb0fdc0f880a500fe00d4312861b032606340c88b7f001e05345ae82ad0a92153c5e980c707ba215c42c87ef233a036416182a7063201f45e08121023615ec039806509da0f2c4a7407d80fa0b2409a41f1978600545bf41ad8ca6195425f82830ac6242a0a6c193031a063c4a98065145904f60c981910006013a08ac1c3229103b602d9356815f19d497d40a5814a005c5e740a98cfe1aea052cc53171d01f6062807c8147098c99340a189e2475a03ec18d031e01f203fc0351779019e02c806680fb16a402f813880f7064c0c68191129a00ec496406f846e067a036c33d054d01ae19e8b8680cf099c8dd404184ce0d0201ad2e916ba00d41fb869a806b4ba401a804100d6019c221406b9722005460840678056) (q (ReplayFast.packedGroup 6 0x5740af809d1a890586040800f002221dc897852321aa21e431f81a50016000c8dc88a502c2110c6b641618a46451c89487ef1d823b4c33b82070646269c2c7890b23fe09d408f876102c2094c3fd8348810300444178877225e148c86a80810006110c544408190ee148c5409117151a44bc001800707ba0f7c01e803b090a06ac06a824502ba020404e8a92869b29dc11082231aad0d1e11082291ca10cde33c8fda862b40b428b8ffc85ff005467642f99d763c842c68f2a85eb12a430542d1899a0f3a127c629049e41cc2919080849f1494294906c847b108423b83ce8467123489940df855613ba049c4fd01262b341b1878d0e1e0c3c5564093812617b406f41c580364a8a0c5c5f50eed061e1c082f882f30a2c90340df84662b343c6870f061e13f43d187550aa631c452383150cfa1ad404983630d1e1bd43ac93a10c620d1c0bc8385067a0924913863f00aa071406f41798f1a19f435a84fd159a024c31893a10e1e1e8c5238233061e0e3c3aa85530c2e188c30e8c71062a0d8c37a8777049e00dc0e89211244e2b1a06fc0df02f2256c57f8af915f62bd42e7823c82f3062c16884bd0f620d340c388f710c205e458485eb1605062e4b1895f1566259a06fca3b147224dc51e8a3f148617ac25a818b01bd093e1a38279071e0d8c34787590b6204440ab83410716092431f847b244e0f0c02a81c5049e062c17a8a3b147228f451f8acb14850bd621e82d1960e2c2c5828b0d0b9208f2127c96107d6259a11ec5eb05fd08ce04986d123f5071632481c50ca5037e3d885c701bd024e56684fd06c61e34387830f0cfa0efc1de83bb000a0f043d28093046608f4127828b051a01444a842738c3a188c23d424f861e069a11ec67d0eee17d42d8861d0f461d52119c429099230da0d3c38503e9037e44885270f09024e374878d159a1c3c18784fd0012037c1dd83bf0c5e19f435a809324d20f9433384c908f60e143c740df86c608cc0fa8337071e299a049c78d0e1e1d2c3d284fd159a1e3433e86b507760ef41df8363244e484421580310f1a191c00280090c5e0d8c34786f50eb208f490883a904e60a14333804d0732130c3d39369049e01e4049890d0b76240406f80c90f0a23bc47b883510c21b8448f8917123a0bd40d3837905a1240649580ad12010e3e1c782f88f4b1e343878acd061e13f41b1867d155a1ad43d283bb077e11ec19f878e8f4b1e343878acd061e13f41b18aad0cfa1ad426486230c5e0c3c3d282490cce1d5439481568f4b0c3c3d2838f0eaa0d0461e4aad851e1afe3d481f489fb1e3433e8aad0d6e132c35f83bf07762abc27e4acb8f62171c3c285eb096a406a27ec78f08f510a62b9842887d7171c27e83eb0f092b1e02a89509573006486b46bf8cfa1afc3184aaf959a0d6c3c6870f0cfa1adc1878335155d2ace2f584b50f62061a557c6ed03e91afe33e878d0d7e1ada554c6410a7a46c2553c991153f16840ff43ab884648242b8804e87470d54236847107560e8c8e449a38d4a0b9432189a2953b1e8c96a47cb8be2153c30e85b485d701ac248860c8433017419d83690f96086216dc2eb05b607d254bc2b5057207d2386c5ab17b2241c19f86830e192a562fb9232950f1a242d3844e94ef351c1138e3c94db11cc3c1856d07a5183e4d383230c1d298602a8a5d861a2c7252cc33703e922264448ed694af030c19d88ba812f099c02c82170e4e025a52ac02702e9294e19d829e948b0c449004a2d8052110a0a6c1ed084a0532514c33d2376001c1524a278c6e104c331856f067110ae23e8699022e13242b9842a8b0f104c2c347ff812a1ffc04b4a258782181a50dc0070ac5073e11191e6838b07140e78ede94073a8474e84f51d2d27fe00f81c093e3113c229805f0b6527ae46c80d28c9332cc3248ca48aef0e240fa43158aee0c543aa49d78ede4d1a4eac0c300652746060802905c6272e4d182a28ad3159c2b48aa093871864311854893731a2422749b188da07fa4d6c65d134703f45c349a18a0e13b209ec13d00b6106424c8a488e7f0fec06940fd81fa0704240873e9327016c1c8499189de13b44c6c5371317140c0ff4989a4a22fa24c3c9531a0d2616172815689a3130c26880948b0f0fcc1f885871261260e3fc83f71c464d522a2c6750a89126e255849a930313346eb497d8cea12342a2497ba62e09021a5c2a3054a0c64161834a92f347e406c87e111a925de4bb8d0b0ce634c24bbc6790ce234424bac67924dd25ce2c8923692e317c42da496f84d60e2c0e0496d8e6e2d024b4c64303aa0b6c0dd496587f649724aec48513fd256606380328a6b28540778535021d255e0f3819e92a325444a9c017002631d24a8ccab001e35924a7c2ef03a607d24a4c3a905ba07da443c8871dfd096e4a4838f258a096c0fa835d0e7e068a4a6c287033d25261c792c504b607d415b82a103624c5a4a3c2b305f11a7e31191d883c7216c8a7869e8117078c04540918bee251c2d9810100b602442e98452928f17dc68c494580b64aca4a0c6410a7a24fe27785f389d6041c9da85f30ba24d740ff493d8aea15c4311861d241211ea49cc681257905b61ad816c898317cc26081fe926b08c40fa8385071e086a499c5730ea524c62fc82c8872f0e5c41f89bf063a15942ec85f90b0e07fa222c4452409) (ReplayFast.packedGroup 6 0x325a219c52d08652db60088cde8c4318840784b698a4a000c003912f151a445c1ef848503212d9e28c8485015d2cd620b81fe95bb0adc0fa47998b263752362c7990d8a140c5fc47818f02251a183c53f018200ac0524109821e04241838b66859b12ac166491795ba128c02d84e108a1228e342844f092e228a267c4cf0f05032e33f80370742032c35c44998cfe27921b5c499122d032e1b580ca962f2cd458b4569818e15a25b3c0c12309159e2b6856704f1185630a86170a211156281857d03fe11542fc800709dd2d7e342845308aa125c2be457f8a06263406f8aa70afe46c259ac4ff08220f3258bcb5f03e22cd424f8b1696bf2cdc31683d309fe140c1e7840f16b207fc277849f0006041a56ecadd26b1029605280f8953f03145af84c90796104454f84e88e0f17643834b6596a61d541d6830f26892d4e3898b530e1d2d8e011924696bf174c2ec84e896bb277413c85a10e0d22ee06388ba96b700841f74b5989fe15f256ec62d15b92c661168b190f3d2d567888f170ef63c4a5a9c3670f3d2d461b1824089cf141c2734b3b803a014a4c5c56513152cde29b852d13622cdc20783ce966f14dc29689b1131a0f4a59ac1f10afa113a114c22704523692599c28b23e90ed645d894f064e0cc41d883b4965f006c21080b3009d2c9e52585df030922be8bb8737115d2c962079208964310840ff466b9362140c543866b079d104e2098bfe8ecf1ffc05d8b6107521d9a2b0c2cf0ac126c623889b0963f1b9c945810a8bf317c42fc844e96330d9c0d14145828a1ad258bc9bd03fd2c564c48fa111892c462838092961f11e44de458388ee160a155c1ff055614ec2774b0d8e861b4c5564b0b818e131a584c67b0d720e2c1f243938cf625241cc86e90726099c1f286e48ad31914275856909dd2c1e32186930a7a15a42754b05a31646445104ae1877e48ea4cfcae1133d2c0e34283bf23a92c0600a800f1949143e2ec850e95ff0c8c8904afb8cbe2d5257cc2c105452bde54e82a695eb0a9c1ad82a2845308a41118dc48f6b1ed48888677217d1ed63378673218915f62ce87b488eb11d423781fe85970b3c2be82ca95db356c00a8e9095d73afc574c0151ac12b9e167913b0afb15f43914ae18042254a56dcd6b002e3bfa56cc86f1ac526d64da8015001e33924dac9b51b410d364ab81f4868f0d346a583471c612b5e6e0800f1a0d2b461c3837f07520e947448212959b074c0ea81f487af02fc17183d6827b016c2398a6d07420f4c412813d0a211ec600380010f612b2e90492c7079d2b1e066818f05662ad619881f482ef215c43c8982813b016c076818d0952174c503809d02ee16ca2b0c15f049a15824c9c0c713252ace29088dc955f196c2b681fe955b0c9c1b182149543088c0cc425584aa2a2619381f495030fec34d49df8ade09e2473c4f511cd15a6016856883070b3c2948183250d193643b864d13bd22be457865494ef19d44544a67802631ea52ac2a5054e45d418183a50581294e2ce85950e0e09e2523c02702b524e649c81f49487018425849e99e8227a48fc4a3f952e24c251ec6770cea370a2edc0c70bb60d9c6284a3b8ce6228251cc3fd110128c619d87089443465490a92a493af148457b499785ca472c00287f6876f0edc19889c492df4b3c99a810692cf2fe406285810f8604fa4b1c6771431258624692348723017c062839090671484419495f82be148c06c43c990b613dc51883c88e831d0415144e38ae2138c28746b38d662d3a04ec0230139256e02b809c929f0c14185865c8a93159c2a4490b87322524242890a90c30ea443049498cf64afa393c061031a03b4254870904ce4b649938727013124de2428b3282f305e415149359b12015c6a4471f8e6e1c7a498cc5105460b540fa492b854e1ddc1528367060607d248fd3b108aa11d40ff491d8c663b2a48bc4a703fd242e22c83709203104429683f291ef0c8c46148efa2ce2e8a451c4a503fd224689489a71e452186148890c906b0c449bc482f8cee19e4871403d890a00f23fdc0bf1ed51ef622c8ab48f6b16540ff47158e221c542b783088f630b943a04171880a072445381708f4b1bc4451478f8002001c07a40e38712038a3c2c5d313b216d22b4c5d126ba15a23acc1d925251d2e152810d05451cbe01686450dc3439420a81cb12620fc210fc3fb245a087c1ee451b89ea146a329d1cf0125025e34380968c9318fc4b74629860a253a2e7c235126903de33a80f681cb009c07245c9819246aa2e1c67b18d10b4616881a28b8315b43de45b18ce628822c3c3a712911196339846486bf03141af4569805a170a2a9c0bf1fb1152e1998f728a6318fc94a4527804a1ed228bc8370a9505e6185817889fb18cc2b444d18186294a099c0bf0265130e0619196898302f42e0436d873a0db203dc02100f512f62619114889b18cc550443d8c723f2a215c4af14a910a61b089d687d7174c260438f8baa1cba0c7c0bf031d0ba631f82e886f30084298412b86fa04aa1a4c687132d0b461e989e7165d09d66dd83bf001a375c02742538006081e31b85868103000c003809d012a02041688b6082c3270c22640818006001c2688b96807b000c003826d013900ee0078877225e148c88b8a8d0006001c04081611ac20f741ef803d007612140d580d5048a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c17288a923222ea47ef8011039e27fc66b444d9d6223043b983d710762eac5648011089a328a564c6e1002200d466b49cb8a46397a3b9c41307ae20ec5d58eb10ee63cfa01ac0350d9649c2460c83b02360f5a3b9c2e50f463e9c3738f9f09023e6c29180af2632123471246e785ca1dcc5d94481805a12041298b7e88270f5c5d583f3805202fc5bf43d78dce0f5c1f98ebb1d622e0c5d584131182272c290862b22da3f1c75e49cba45e4a3c7a248c185c62eb45dd848d2632380a209c4d51d6220ec5d58f9b1f2e3e9c7ce852112c2389498c82e31e7e45ec34e8cd887e73aec1eb86e710762eac1f98ea71d663ac45c189d1018e104c460801f13960b0c7478eaf0a522bea3becac90c55104e04588c087e70f5c373883b17563acc2838b9287af3aec5d5802d1d621b9c5c1883b08263a9c1eb8ba707e6113620a90e51d7a2d9c97243d78dce20ec2098ea71d622e0c5d586e124e20f5c5dc44139d621b9c5c1883b1756104c5d38bb48827104c370844d1f3d0fce592862b22da3af41f983f71d6a1df46514bbb8a8a3af25dcc62b22da004466f8cbd176f14947e34bb5916e3acc0168569139614641618afa8827104c27349ff848a27fa5d3c02d040d1b9e41d8eb11d762e2c5d34127805a031c4e58901077610548cc86e725ca013c0298291011a049a57dcebb1d6a480c75c4259804a0964609412d805a10ac0968afb24cd1f9e2a287e71f8d2ece17289a30f8e2e1c00f8343074e0ea41c081f90ca11d1e05f802905c61d1c92b4b9393a22e4a4b7c96f0fed2ec61619202975f092410a471d87ee1c724b8d3cf12e1107620e916a94bb477c8ae878a80cb019452e4491892201b25d5c0651d512db62c585ef083b13c48ab83d280cb20ec03291c3083a3ac2312c53d0d2613ac1cbc5f51ba901967538eb3072e20ec7588065175e3ad40e38a0905861892508c2c314111d1611e84c70a0613fc0ff86ad8bea1d5a032c83b023601922eac74511b9107641e8ebc872f175441d83bb00ca3ac4318866d02363a9c8af887b072e107475e8fc71d1e148c7574397872e1ab45b64799884a1e622eac0651076284408d85d5175201dc7558ebd1d723adc11180111762033a2eac3bb0c621754759441d819a063c1ad841c8bab031c28389a118ce17c42ea4a1182363e7c7588fa716fa284403b8f96942328947d1914d0fa222d45d54773818e2e1c57a841c8a8315043b9497194e601b2032c0651d511ab62f784f10671019675d8a110d5a3a9c41d8eb1175e2ecc4b8858b00c920f607b883d0bdd01968af887b175a14840328c5497671b844604ba3974620fa5d8cca308b21f5a4b8c51f1fb923060088ca28d5b3a9c41d8a110d5a25c475983bb1d622ebc4508011222e328c46091651d69230606382c3059e19745c38af51d1e0b041d383b3129e0c341a1801d133a23025d7cba9172125c641d8a111d4e1ab475980c712e119a60e186688d5b3ac475e8baf14ee00448c88ca30fae116403b8eab0d5a3ada5d7c3bb0bd92eb600a8d8e8d5b19d4315914f0d5a4952513d38f22d2289c6f749718a0e319c4d08b2712e12eae24a8d86975319ec4034a119d7620ec7588ba9077628445d34ba9971620ea5d3ceb701063aaa5d2c40511891b8601086e0889b004466b41ef8d3207bc2264b258022336a273cb2509cd2e2e1dd91fa90772e2c75646ad84461ab441d4ba389e217ba5d0c67517292e7e2908fc687e70fcc5cec5191f8d2e562908e5e97272fe43e5827891e711744794b918cea19c47f64b8f95ea0d0c1d382c0970719d433c8fc48e8b15ec3a24a7394e62e0a5c6c67914112e2e00c8ea6970712440048a1089230cf424882a487e3009c1f883f294bb3e5400c8faa938719c433c8fbe911b116452e47458a32277207ac0ef265a03d22a4c25b1b190f461e883ce87af00a41eb448185ca190c1dd802d111a4a9c397807f03f20eb4240874505410b264e18549059128fe90e8a3e96ff0b943a04b3b89ea49ba52ec21d12911f9e24287e694732a5c15248b1855203320e5c641082a00840e547999676150e0828aca8a67190400181cb87e6072c2a182c8883b1d149c940f18c4611fa047c01d082a12245658533075615c45ad92b501e2023c09343578a42101445890d4863b3e8492e429583da0c741ab841d011a0a5223dc5df08f51e5e2908a388ee317d43b88dd48edf1f7c41f8a5d03da1f5c212814d13b21c1c266805488530aec72385810e2a0dfc214876f0f2e051c1a1477393ba09e48c087a30f311dae0eb801f039a061c0dc40398072061c98a462587821dac318441f883e18941e7476b818e2bd45c387458ee61a1c96a45d58e8a2fe42ea876b0b692df61e08a1b09424662273c4a109ce061448083eb020d2c9629e85370a5a141c5938b2503fd17ce5cc89528867116c0fa43f188660fc21cdc0c70a7e00ac2f9839a96f71c6c6ea4b79805a110a5bbc65d021a1602314c2bb1c8e1c542c382e30c520d8415247358a7e491238ec44d0e6a1c725bac5212405105e894918b144105d601081ff0936105c0ba4b738ce2457a5b8c5a30b364824590c42316411d1e07e82a28cc70cec0c7456d8ae215b402744ad890611fc27f8689095907760fa81dd05dd109e3a384270cc50d662f8835885ff0bfc642410b8c46042a5b7cc910032) (ReplayFast.packedGroup 6 0xb0c1bc888d038e383c5c68832911b006470592591c2520ce3df8e0886f301b42a180151066071c446824d06f222fa446c0151119237629188dc911b1efc6b14833822601b42a18157058620cc44688f30f7e3bc2446c11300da150c4d5806d0a86496444649ab9066055c16188f2911b1efc5e0483382ae0b0c3df80191e3620cc446824d1e3a19cc111911a911b006492c9098906719f441948658f1a1e5416047c187761f021b8c48d0dd218cc1268679135620644328203111a0dc2507c3bb22e12416290851a91b3236455948f38cf228623a1c7430649210e2d5870d120e055c19f82d306060b043ca85da8e8744645d3406d80da031c3a147f188d23c823a1c74300da044c48287f1001600544218e111c26071c471846917ce3862421c00b091a210c487815f134a23862348f2a908712342c68a0f22fe23ca3f8c7f113b638323f8c7f113b63c323f8c06d0fe2071c470815f1086276c495c00b08d23c52470c9db14dd1fc6089806d0e862414470815f125614943f8917911c9270631e86e092571d0c036800b08d2276c87c49059c1e002c78d89c1144611a40e3815f1e42210e421913a91e7002c4824743969601b232cc5290cb10d9e11e8b0f066f131c27f82aa80db00546a2806d0022005463a41f390b643520d7cf150c0e3c420c5c0111a2d04d609a853d0c824392043c3c108d101b65dc83370c1a01b418182c305d6000419e868b11e6044c0d28019002a35946b48b7d091a1d0c1d283af155a0d9c49582450316165c0d78077164220340f980510f9e021a4d2c529059e4b824bcc529059e25e219bc8f31772044c00a8d691ac60cdc393857b10b6269427743798cf2469a09ac0210d2614f41bc813509d52f9e4c78be3858a44ea5dccbc3002a2ee46b54bad975a469a5dcc11311e62ee4464848d0b1a45fc08d8be1802a35ca19bc48d049a0cda5efc0151ad12ee600a801917720cf46e8848d0b1a45fc5078dd9031e35f219bc33700d2065c432911724152ee600c8821091a16345648ee8941f12345074ac995921c9a5dac011197124760088ca891e700544ed8d669193005445fc1131ad120ce3b28efc901319c447947bd80324262393c67917b5182e27887bc85eb0ef4404411385ea044c2ffc5a717f212b627f8503095a228a17acbb50ffd044e0898bb51d91039e17a80e68b5b2c0c84b41138b5a0bd408945ad81ce044e41981131d4d025e3938023012d039e02f85ad0c16030c07380c30bfe055c19f921f0281039e2d683bf02ae0cfc07348098c6e47ea089c4d50225025e254809701d91ffe45f88fa8ac335dc0078cbe82272ed42b091bd176a15840898da51b76003c67545618ac22f7c089805b176a069434483bf0222247446491391772000c9e788fb027a029c5ee80ed0952063423484710b462dc40ff8b210ffe15c40588053038607cc1d38f87254609140d5880d1012184c8948dad06ee41325eecb011abd2ee61df805b227224745da8dbb1602369c63c8d7723b61e8c6d6492d8c56184e8b6885b0a42184a464c11300b62ed41df9139119220b476048c9925a2322442c8851b3d24763448bb90d122ed4323891d1b7523266cf8dbb110b003c671456190e2035c0898dbb136d105e89284171151044e5da8ec9176a38140898bdf176a0efc4428be1119202fc2348d771b5a148c2b048c99b420efc464824d17c619cc5ee8bf097c714845f18da897c32f7c0898bb5077e2f845f2c4691da12f864428bb50a423b0c5f08ecd17c711cc93c878297c319cc4b2c22713f522165e38bb51d81044e08988708c3713c4049861a8227044c5ef80d7176a0efc4968e051d82005c6d3888510b62594464c4691b5922166d380d7101a232495282c305460aa44428469274a36b248ec91d279d2f7e5818bb51d892f7690a912a97b7203440f8a2097af0e9c0bf4bc180323ba25dec4691ae52ed65e080151066264c6b54833977a00545e0805b176a1a241df8d6d038e44e46ad88330f4635ca5eac3a1149215ec242917e97a719cc7934bcf88d23cc25e0cbc7178120ce419918b22752f2e42d916d06392f1e0308bbf0da646ea5e0cbc1178700546a24bc1977a2ed45d588fd002a2f0c1268d6d178248fa5e1c3bf08d209346b6923f231621fc6b9498b8b46228a47ec01911f921fe43f885d063b0c7426d44ad88da176423985a71316001c2564bc1901244a42d88d6b0bf235ba5dec0190d1200545ddc7651ac9262e98485fb13152ee63b289b4911f0b3c4474bb596062e4a5d9c01118e92eb60cb89fa975700546b14ba7849a16c25c9c0151acd240e1fb8902950f031c960866b8da22a1a2fcc5a713ba2fe42b2868908e617e43354b67802a35aa592c50311452c3602c8267264d0b5e16b82a295f7284415347738c761dca564d14f00d1286e31f8fae93ff016489b48c18c7e3ea241dc1871cf5028629080a101251dce31f8fb6889b113475a46e78c5a0bac3068a1b16190aae06082aa8dbf18fc31e8fac8a873a9c00a8d5c889b18cc0e7441380b244e21ebc1f90375012e0258542839f20ec0e783bb06350c3e294920284671d4c36f830f0545073e22688c10ee6104c1eb8bab039e3ac437382e51d622e0c98c8bad0a46397c1198e2e8dcf3d2c7a282e50a8a123498c8e1c839f3ac475588c117061dcc1eb883b1756)) (q (ReplayFast.packedGroup 6 0xd4440d44e789ce141c63389910a5a14dc1f381ff14862d92093c395026a049c3a18ec6824f0e54093874383e22cdc52989dc824f04d476d8135072a19144e8812710351d062d4805f0961177688387432175166686d909921be20bc901457f864640f21cac135072a2c0c7634395826a2c0c41043079266199214ac0191cc508ae4aa8dd1002a405a09ac435018e04d45be807b052a276c2638b77154e140c27f920d0afe08ac1838537072a0004427457f826a18f421a80c7052a2ddc15b84c7077a18c42bf877113b915fe38789db25aa031c96782a6852b10d40638135093618f401084150912036c480857e82eb1914016874109720b745664135818e10d431e829512a204d4010919b127e14b429b81750e1e018c2cc8bf90bba2be419987ae852b18f41de8435052a2544010919b11ea018a57cc2a725c604ea554c2ef15f10dfe4b9837f05de0eb41a14a55818e29524b9cb8f054523de167920291d33b9c4b98ee08d27164447b453d93ba2dec13c44eb9632358224dcbdd16022eca207c8e91d2d0fbe78380191da105464a98ad6820f14f432083bd07de18940018151020d0fbe320853d073603144a0869309d600042cc85a109fe0fbc207849b15512fc64a98ed697db248c4378d648cb319648114beb801e3232500ca011c152dbe5b78011002638ca5f3cbe7002232325f3cc91001e351a5f2cca1001e356a5ebccc1001e35e25e7ccbb1783003c6ba4bad9a0a003c6df407d80fa081a5d3ccb9001e35ca5c6cd0316ff003c6de4b2799a2003c6c44b19801e329a03ec4a100f92c1e83480171b79260656a90228a7f36bc0078cf280f718f429f802b059a01ea365c1a125b6068a156c3bd004210544df82ad130200322e8c0c70c4a031c019853d077a18c436585d095cf19c433a90ea95a306846da81a2954f031c312853d04552a7e33c867521412a3e1678675249126de0088c948e1f0ef431e831a8ddf0864316839b136d167e33c8675202508065828a76836719d486641098ce219d4827407b8366167c01580c10a7e01ec48082010c4204245eb810e8c6f19c433a8f92867319c433a911280fb18dc19c807d0dde24c203ec6370dde01f2298c2b71599141673781f5056e0c9c2c04361867601741b98e9f26e90c261de86452476031c583802d0e8215a4296830905aa0b7428282b90b020d8438a4505a3d207d438785310a0a126a219d2810865299678292031e0d0c1e06d8306852b210c8fd8294948711dc1e6422b8c7a277413c822b0ba3031c4ee8279236217442d08c7d03fe103c3634a278d0e08624dbc33b0a2a01744db917512ce0adc9b9854a937b123c17749b78676130c5689174936b19e433a905c934b19e468a4295940a16ac19f85db05a5037606e83bd00420a540064429818e10a22a4c2e50a9118a60ec862888ab13fc22a41458cf60512395d2c50e551206322848083bb0c140ee422983f608a24c8c507164d032e23980ca90c30a1c430436781820d9a4c6c68b12e1109e31a84268d8b176c36247818f02160231bc637144d25be23683d284bf254c705425584be0952498c4ff1319177e2ef8b18923f19fc48f492fa43a24c2495c0c7125d04b6322812c921f190c5bf454182661502054c473015123f61e0824a876b031c1da47b18c861ec2464c9b713691d663468a4289c7174427145c18bb217020b0c4e102c11c9e31c87588baf19d453241258bae04921f9c64307e50bb632182ec80830654020451d8c7a1472358c6750d610c1e0628306895700b431e896e80fb01f45fb84ab0e0e0ce232cc0111a3913a61608363260108662618219070e0da2183caa70b322642100c02b0a7e01ec4808a9f060e180410043ef83fe03142cc84e90bba213a100c9bd040102362b6808d07dd1936675800f1b4912760af89a488570104764434983c61c9a072c0e50226010476342c7893a0b1a072c9db0cb223243268041145e163406b80e5001611a4479852122fe239413b8485091a21e453d87ef069210aa479c0bf1ebd193632c88c9171a002c0208be50b1a148c1678be711ca19348bd48c980823b1232cc041237910ae05f8e1e81cb02fc7a84041885601040728019002a23246b28b7d078235c432c8bbc919323cc6b6488d8ace10c2020c041121e223400a8d5a911b044c072888d002a35a45d38113108615046b98bb306ce020c6b740e580822d9a036c3bd01c9010603688c9008223245e0892b175a23f4479806d0b1a263c57381c7000e46ec1228a8f03552b9e0058bce92572f0447e8beb13b624aa162c52522760b14472492b95ce24aa5f5c8f313b63c3a5e0c8fd002a238a5ddc58d08392ee659781fe975b2eb447e800b0226288c3f88ae7838e14945734bad91e6044c78d48fd80da20cc464c42b11fa232400a8d63002a2eb41dd8bbc975b19e428f4ba780323592215c8fd1726004400a806d18ea10542154b6980ae2d2a509ca130a8501060208542931f2da443b898e971b030c2a141918a4a23946018877090a2a3488b8190945702fc515434f877a4512178c33f120e015c0b9834f06ca0bc25a5c3bb226929be2918276909b148442649ab8a42148c7bc425d84ba07d2479c01500321a0c5dd48bf81620132305c83f0c161f5a446c06d002a358c419c05909210de61268bac80db044c036854302ae) (q (ReplayFast.packedGroup 6 0x596290847302c90f2690486570e250e8602f87c0871f001c09e870a82ef44a40bb418588e6061215ac973170d032e0658ec682e307241ab40cb81963afa0b2c78307a60fdc278816507b9032e0b8838f01961ffc33b866f022619b47608061144e087c76640cb8226032c15a8b7d2046044c56a42b58cde19dc760806111761d6419883270b3a3b341e483a1056a1d3428087128197032c3ff43c984ae24e21d0c47516bd032e065838f82263b4a065c66d022619bc33b8ecd1752114c442847300c24c4c36080ca843f11cc1d0846b0b66196c1e941719d8a3b1c10f817111121a148e3851f1ffd087e0b8821f239a001c342862b071e184c479421f843e18ac34291cd07de1a6c1e483fb1d950f26089902313ae3e6402f8612843f087c28f91cd1c820f1e6dd849a871f18ac8b68523226624dc26f421f9152087c5828ec0843f044c3428ed314ae3a9c4eb91c71da105c67658ebf02e23b24063838f11f6087c22c80ed0fe90e3e063838f082e2b621c7c0c711f60fec10f862b078e0f2210fc62b10b613dc10f41718a5a0e3c76081710a4e3e7c29a8e39237a36ea29ac11315fe411a293c0c71b7622a45828e0482e30e3c760864d0a0e05c41f0c18d01da11b45ac83e104f105c6648868502e2154a283c0c7082d0e3e2968113077e01841c787d90a0e149c71c882d1b75149e29681130a0e3e7c1df80610fb23d5c8af919d111e149a283c3bf00c21f6406388bb0eb22df46dd83190af61c2c315915f0fe623ac29a85071c8638fc3c58e3c8a0f141c55d8f5b11863d8229acfa7229a1d82283cfa515763d721c7c64d012e018408983bf11761d6418c857b0a0e1bd41c7859502e2472c29a4595877e33cc461859719dd14d6089905311861c2c82645078eb2165445d8327018e025c03081130a6a3b442cc850718ce292c4b78359268e11cc1e6459982e233c22cbc473028a29222b4c15f12f1154e8e38e408a6b1f8c017919a8a5b1a143a08ec88a4f473482244e795e6408a173c0c3019a0b9c01181730aa614d2257c459019d120e5b08b62885310a4943447ba262114220dc5a917f227742b2805f0a060d7c20d445388e608f422a83d28853216c5ed436b8cfe016c1b5847508a505c60b888a088370dac228440ba3ee43521f3d16d0fcd0d4e33a841c865f1ba4197894885a7149c0964251a34e102c4fd41358dbe073a093c46301ed041e85b86772211037633c8671217d01ee00c8ad4806b00d439a807a811b1184128407b806a287c03d80c7098e18f401a8027020e24c449f407b80f63c1c00b8d7280f712bc03d407d87ee0d4a03dc07b12a6023203dc07b034a023401a80c717da037403e905f12b22e6c09a851905a6049c00b8d5a824f0b3c09342d395ca14aa093c0171ada480c6b8407b811a2fb403d82d3011a049c00b8a6685a7023401a8027018e2fb45cc807d23362e6c4a18035077a01e4169863d247623a2169c017126902365f6808d01ba254209ac03513ba09e429e8595122e1c5c09a8482811b254404684e7034a00d406383bd17da267403e905f12b22e6c84c82d321be3ddc86d847b0a3223da169c9dd085214f2046c95109ce069401a80c7077a2fb44ce807d1d2e2a7c20d407d806a009c8cd8959018e01f416982790d8e159c04642d396ee0acc063845b006a0f9c4e3878903e901f601a8027018e0ef422d8959127e01f48fd852d0b2e176c58f82d3066a26f415182b303ea079445f4537a58a0b7428244e789ce254228ec59106464eaa273cbed17323b5a257c035004e01648cd44a38446269a24fca3d1b9d04d609a803488f72c0c417413580b619fc09a443b93ca0f4a1a9c8a923160b3c89d8669227904d601a802709460d4c09a44338dee0e6220dc4af004e0b3c8af88d10a390fc66a7895a873719e433b910a858f167c8034175909642da09ac453128a11bc2ce857d0ece14b420d407d806a009c03e41278dae00d203ec07d127d041e01382c680fb14dc2968035166a0fc201acb03026a00d4707407b81ba254a01ac127026a13541de803500f605d45158b7d16ee041c2638f8d05523e3c03e84f11f12262433691d482eb00d409a81751e42041e4ed810682eb00d438c807d0e1e276c0938035018e131c5bb82b702ea13c41548b7d026a18f45d4852b073641e44c4907487370b3c219432f88f61ada01ac127006a04d406e89531df900d6197839b026a00d40638a270c4a3c8201ac63d065e0e6c01a81270ba20ef431e923b0a56031c09a841721710e6e01a8135077a18f4063839b24760cbc387852b115210ec58282cf1edd10ee295843394323bb21cac9ef1e390dfe7c8866f1f150c2633790dc806b04d41de83090c7a00d4830907b24760dfa01ac309026a00d487085f3024d0dfe83b843b128200845984309826a0cbc76d863d024e1c6409a802d0ad226b418484ab0a320b0c2f9859886a34b1421941f19a66003c6f64127872a049c1a881f117cd0d4609a8e0f024f2c0c09a8ec71606049a0f8cb17166e07c420a8b5b2412127c3834127824e0e541a88041020e04d47904351824e01041ca810700fa049c0208395020e04d431e807b17523a6c02080c709ce069416783510dde177429589631412071c8594351818e01040d28a5506fe0cc41938aa9129e1d0c13c892b06a11d0e2968b1f06a3) (ReplayFast.packedGroup 6 0x39443bd8e54853b0c8c52e42938c7e2ea2148c3bf0c7e4702136c011002a20a4640881118ed09862468b8084b31a2c9e7886a847f070407a8835021e185c2b5886c8443018438541fd8c3e236a0eec1c31205056600c8e4882a7004465d412591d61d7a071c0e3106100f6169837d007902ae315914f22da0984785403d807a02ac092863f24ce1e8c16c8ba903ba1d1c0e1829d02a64294861909b217a3dc486083fb0a5222ba0a9c125015600f416c81dd0c7e2ea43d193190586499c14e88310a5e40cc822903f0442410a092c0ab007a18fc0929009238614ba092c0ab007a0b6441881250a5e13cc01e41258f4640cc36e9040815f05640a981250eed02ae01e82d903fa02bc01e8025121e18fc98c92670e8e0b0c0558ba903ba0a7411f90ad1eda425c85388e7215508fe31f9267053a07745d48025121e2ae498c82c30c7e1d1c418823f0a4a499493d867921e627a4867423f9efa3e0c7bf82218cf21c7a055d319058618fc3a38831004a243c0fe80ab215a42a48518f6d0a4a19c493d40ab807a07f4012890f0c7e1d1c2a680af1e2a0094136890f0c7e1d1c41882212632499c03c8525015646e2110cf7d1f0a020c7c041fd807a0b640fe80af007a00944878ef726320b0c41885210e46234c468885b22da457c1ef84df09e6006421c909883fb18fc05781fd17520884012890f07dd088698c82c31062148439188d122be19e441041dd8c7e1d1c341926726320094487921d04b21ba40ee892f0f2a0d8c35b41fd807a02bc012890f0c7e1d1c2a6868324ce4c641368079061613cc3a386310c4e02ae48d81fd05160a44149891911fe24a41118221015507f6497823f052e24640fe892086174c6416188310a421c8c468915f002a19e43398de8851b147c77e40af807a02bc14682d980164772146d005004a4874487902f1062409433c8083205609b431f931924ce2ea43a382c3053a4054203902d1e82480c43c902910ce096448581dd06c624ba057c03d04da18fc98c92670d061e8c3a382c3279e20c4057900720223d3c290828d17160a74801900f002627a467192ff20150a368e1900d0ce20c5c80140af8c7e00f434193cf10624c6416187470f46499c146829d1716153430d851305b2148c49285ed07de136c93788770cf2233405742d99eaa25d47af429d8d0628fc3c686ed0bd10a3631f8683279e20c43d180251da23b340a58ec684c31a9c2c688828493148c315928d10b60a320c5c0151add050600c818a815f40ec81a90390a4247e2022c67923a500f61be82d3007a01141309319053a0b947778045017e15340d280c3007a0504057832316ce040481389131f3a41142948b38815f3cb401ec2d306fa011406b80af007a3bea0efc64305ca498c0ef403d808a035c13080c3015e002c31f81cf0c6219b433d803d04923c2201ec0af04c2011406b9017007a408a057c37d015e20f416c403d8b16098402280c3020202fc09a931905860a74172854d007a29ec7af8323080e2ce216cc26117be098476340af808a098479180c30c7e073c2c68ba90a56107201ec523015e1ae40ae803c851b13c459e920884c3038c022424981ae09244d987fa8493035c1918f03042f088c4fe41bd89ba06de15789a6825f00546ba40e3804a09b498c818d09524a8c097860301c505e64e58f4e826b18fc0e74045808a01641308025049204d40db862d0c72271410b93070662243414681f505aa4c340bc81b8836f04d4124805904c2009491883f5108e0b7443081f5064e0a941b18212826b016413082e31cf648c40db862d06160eda022c2d3004a243c0228f0d008a3bac0228831034a4c640de813505c63c5478b8e990a4a278a0ded319058600941368831008a0b8c78b8f151e163a642928fc7015e21dc2428a8d07e101160228025121d01160228b671d91050650d81ce808b011441881a5028206f47768ef70e763be20dec8c1039d05064188045028218fc0e782d9037a2f8216ccf230cee275c79041bd8cf221320a0c045106218fc98c81cf05c63b1c2cf814113963b4a0a0cf6113ae3d7a022c057008a13045a58ad8808b0094487863f09824a7413692ff00ae2d2c98c82c3004a211c0a08831008a100c16e8a390032103c4178a651e0105ce2028c54808b05cc16c8025037a01140e044c180ae009437b41419d923b044188025121e1c644c0867722be21ec1f785211f8e3b1a022c05702e605044e78547008a130238ccb6909351bde00683bb11911bbe1118dfa8c23148c8af913310f6184212cc63904b10c1e18386668dbf187c31185108d73148c8b9446787ca1ae20a0c14108ce04e2253c5b300b618642538b968dbb020c82246d7855a15c456546a98b1221e2334c0c30f71145646d83d28907120c503440f881e14a41f7424984c2086426185151cea18b416e824907e913a602e833b0a2a4e742744553878203042a946578d1a018449646358c262122312c00f19c117ce46186a9019d151e2f885af0c3a151a2eacb05159221742ea45dd97f24c744ee45db878220e22e8c01f121d166654b82a28b2f407c36e926e8b2b0efc2a9c05b226d14e631a8ae087d713341f58b628a6b148c4bf452d8cf2202a293c53916b913de20b8ff6895f05842a785fd027111ae29c81fe88a70874257410385c605cc50a81032349)))) (q (q (ReplayFast.packedGroup 6 0x2fc17182e901fe06fc0e08599009603d20edc07f028205e4279863f03b6085c05f802905c603fc0df81c103f20c4407a42179ea63d844b08f5483b718fc03f821f05261bdc11f8f531e7e275c7b04179828201fc06484f3042e076c1908135058e088c29a8179073640f2190c07f0446147c0b286f684473e6c802839b2061085e27981410192153403f85c90c7e085c09a8f9d0202057c56f91fd074e0ea416e83d6842f13cc0d9c07f043e221429f839b1d4d0506397849a80ff01fc0d980c70ba205045f341b3836605043fa41b38c7e0a4c0d981fb02820e042df807f224a44a444f88030282385411182171bc20c64122858105522a840e18de317cd06661938291033106ce0a081b3064e38220d9c1b3086a050403f81991c1106ce0a081b305220c9c72541b380fe05041488e4b033312441cb414180fe031c0a085d1102601fc0a086a505ca2e1c31f843d03f61f1c14881b30666078419085190f460a4c55b80c70ba2066430d881a83672a745c34141836601fc0a08291108610f40cc80c700322f7c41783f0836701fc0a082910526210c21e8ab70332031c1f88bde8283050421e81b300fd0e7e01a849e83670a440fd863f13a213ec407414180fe10f40fd863f03320e7c1488135170a050429481b30c4d05060af8019105e16c400c882f0cb20f9c0a04627803243b41f390e0873f10f431f819900fe0a4c1488135170a2adc1cf85291e420f9c79e439f956e057c1cf85b1803e26b41619122873f2adc008881b073e32ea27dc0c70782018c90743d784d60f5a21ec4fb132e2b6403f84fb05ca2e1c2d883330632265c14887a313461a9431f81990526128429581e1087a186c28c832184f20c848d1443d8a5642ec85a90b7024b1dec092915e83c3268c25082e50f8e1a9431f9393087a0b040f0894f0e921af4332461b8d4a1ec44e880c7135e15ec5fc87570f86213a2d8c07f09f616164cb82e5170e1f1c54e44fb80fe18fc4e88199018e13ec4218291064e161437283f11edd161627d8327033216142948ef68b0b161427d832700fe0a440cc85b10efa13ec19382910f7916c631f877d217227ac2d890b30116206a2d8c4051a16007c5be89ad176242da2c2c4fb064e01fc148884311fa14aa27dc07f07020a441cbc63f13a200d427d87cb072e09e227dc03513ba17ec2ee437f8c6e0dfa1c0cb8500fd09561c082550685127e4d087cb18cd115633a839e8803031c1f843e7891a0c8c38c439f8b2226ba16ac67f08e60f4c24c84cf08a9066603f80350332303c01a839e833301fc1f38401170a18fc00a801105aa088c01a8a77042e20148c883190b62160412282a90332070c6f18cac85ab00d46f241b585ba0b540da87a503e9100601a8eeb07f318fc1e0831a87cf01fc01a82911e150e7e1498f1080ff006403f439b86461aba193c26304871a1c1b4407f80fe2fb20efc40122ee13ea03fc3e700fe077c70883e700fe077c12181db09e62b0431341df8486007c193839b0ba2265c7078a931c1216340ef87a31c350e6e0ed864b09e618ac8b68e0f1c362e7c70c4327848600541dd83270c7e076c30391b90c360d6651e849f0cf237b2193c243003e18fc19382e50ba2070436693ce864f090c0ed80150c7e0eec30d91b90a5501fe00a807f1ad50a9628f8e1880ff0f9c1218015003e0eec193822108e619fc3c1807f07a60fdc27888550c7e0a948dc8d831af6361433b851e864f007c33483bb0c7e076c3428bbf0ad601fc45491910b0a147c6cc86c91bfd090e121882884db14a4663424397ce004412183f3132e1e8c8e6839f103612348998545199d090e008832709e6090c1cf851f1769090e19382630d0e090c1b4826d02690c9e34283f8847f0b8c01480bf047d06ce1cd81b2854b19ec31f82e305d20d640e041db803e1fdc5c488a504c61a1c16e81db064e2ab4152464b8526192a377c85d11aa0eda16dc62b05b6457a372cae31edd06ce0d990b88d930c8c4d3879d0ddd0f9e1f38b928d5f149454d44ab96da3c5a1f3c6af0a5e1abc2558b0313b63bf454f862b10420f9c78444ab932e124425546af8e5e49cc4148b030022206c41e8cba873f0e7c33a89a4873f34cc33b8d0a843f018410f435988e61b9426786c9089e1e0c3d0882506b22bba121c02905c61fda10fc2630d0e086c19880a30d5e0da431f821f04864c143db839e890300b424080c3121d124616c849100020b6490e868304c60cf45c48baf14511d1e8098261200d1d0e8c690488e77408439ac52113c51c8e801867911b240820bcc2c7200e404c0bc90088de71bcc1cf459f93162c82022c0450b3e401a38ec6eb08611c662c887ba8213042481e866f206d1bde43490130cde40322cfc0450ce24032163c59f058e19dc81e46dd8cde205235cc68d0c211a9e29091768c4f202c78c461b8c56078c301c51f1bd510e611e84388bd317a433b867321d517a684e866f214116166e28dcd1b9e275c6c5456b8ad637243378dce8ad719dc3398dfc8a8f19e41f840dd81ba42c4339910089bb2f4c77744c188c6209a0bac4350cf205d221cc78314da11cc936857d1649103e06287b8880f218c33986771fd9100e02e87c087eb170c1e942db90b623441db41e185b607840fa43f1891a1df42c29142876f148438e925c8617350c3378d4085a7) (q (ReplayFast.packedGroup 6 0x36b2114c04b01a206cc0f78ed1043f03442908ab310b221ec47287bf0a8507be08d80d083670eec1ea92d3019506ae24688a911b222648c8901100ea4a2207ac01d0ada4b1a068c3d5026a012c07a80d1035606cc0f7843501961a1431d8539279e1bdc31588a922be45b4456821f047e2c147f990011ff605543bd82291e9908fe8019013201a05543bd8f4f045322c4716421f9ffa2c1480741ef858e078445481ef01ae462c8c88ff71442401a0d9cff9208e40241268677115244ac5828323113506ae06880f50c76012c1dd81ab238206cc37b88a9231646440f78ff7200e28841248a8483df22a48c8918b0c56453c24685452266493c8009013145e28820d9c63b175106ae06880f50c7604d40258ff9208e402433b8ba90451034607a813501a206cc8e68ec903c206ac27a81090d0e08647ce916a8367034407a83d5009606cc21a8493019506ce34383d50212202c9c980ca835741444be903881a303d41ea804b0366012c09a80f501a2045c0d581e10d0e18ec1ea80cb20721ba427a8631144e3e7408089270b86004c2ec8ce9084e1432068c04b026a03d408b81ab03c212342a2905109ea146c51388010a323d84273934901a10786811897d202d06ae1ea8a27035606ce21a8539019506ae8198ac31f3a05e62469142822f0eec8e540f5826a012c07a8179022e06ac0f08ed100961bdc29081ef22aa3ff437b88a92322403c828904b0366093439a837717dd07be37b859683c31bdc1148ff88357045c02583d502f210d406580f5026a3b4476486ef23160b6c0d581e103de3fc433b900083df148444083f70d32070c9058ad883c3403c33b90508357408c33b9002822f012c1ea8179086a032c07a8135022e3b247688061035606cc0f0862b1d9a19bc4c041e18a42216c8b687910b9644b20d9c685064224b20d5d01f204640740f0884913ae216c7cc823f0f21045e03081b3048a07bc242811703863b441ea813500963b2429087910dde21648c5887b03560c547a08ff2822f12943748685022e1a642b9869508ea2af448f41efa39217d4219417981ea04d40f781090c56453c0bc9021207620248264179821218ac8a7821f22da05e429088d91e82405a10fd0192066202482041ef81ea04d410f832701ea012c1ea813502f214841a59017019622043cb83f719d207bc30b869f08650d2e29089610a36408a07fc2db01fd087e80c90331586123444c845f1b4903d60258ebf043e012c1ea813501ea10d406581f90dee08a41a5904d202225946d6434b83f21bdc28f4229a082402411489fa81eb087c09a834b058e03d4405903286974114193d03b05d325f4829417982f240e210fced1026a012c1ea821f086a0ba40654321a0a219bc82542e983f23b2432b8ecd0cde3b4a11fc4852752114c989421f843e3b1a0bcd04312c2414209ac13502f1088e25291c883e700d421c4135826a1a1421a87ff006a012c0f941f988e60fd209ac13503f21ffc03586e714e507e602587ff026a088c34381f90212202a111c2230dce2e2a111c68703f2087e40581418cea3b4a09ac7ff009604d408d814100961ffc09a863b1752011410f9007207a40dc063834b160a0aa44658b7d098e40e4278932a843f0114200414180961ffc09a863b17520114063804b028104d610f8045026a10048034135843e01142838134843f04d433d81f9042e4964588852d2022402c80788430a8615a47a783671109085e163880a83f300d40f9c765019504d67f881351fed0786811866f203906ce1cc84a5267a1eba03ec52900fa27aa0ccc67507e105061f88ff6826b031c2a3412b83f61bdc27b41258cf2123406385d480ff1a143a0404b80fe04d409581251c6205044cb804a828301fc095812507f238c2092c12b026a01fc0fd8125009638e41f984811c3e38d414987a30dee0922092c12b026a01fc1498e3d0ce6050417289a30f462e1c2508e430632049471f4141970a04ac03f81411c4a390c1918291025601fc7218e25026a0a4c71e863f13a2031c71b839f0b22230c71f414180fe04ac09a82931c7a19cc421829116fa390c71b8e3f0ef6227c45a84951a8d04ae09a814100960b9432183bb033204ac00181c10d9a18c20ccc07f026a050402584811d8a04d40a0804b00fe473406185d10f463b1c246864d0a8a14fa0a0c035026a01fc0a081b30b0a0664802863f13a20a4c0cc8f4f052240442949007008a1df20d9c63f13a20a4c063803510860c9c14886f7200a401c24681b305ca17445c38ce30666078440a900a8367401c01a90051e9e210c37b8a4d2021050601a807f1d8a01fc0a081b283b718ac29481f283670a447634141826a01fc5c2814082f300d47624141852621a4200413580fe1ffa095c2e515ea0a9c4cb8a9c81ff236434d901707f640d2025c07f00963812045c6751395012e03f81410096409c148903309e62b0c405404b809601fc768404b828201fc025808b09e60c9c1638ec501eb2364763408b8282012c03f832709e6017c38586f70d0a017c03f892d1d89012e07a863f0096022c03f823f0ac103d61dd863f2372050403f80c90b92153407a81351f3a04040af84df15be21dc43c812b236e44bc433822316722acc2bf874681eb0eec31f804b2372022c0d9404b828218fc03f817909e6076c00f8291042e) (ReplayFast.packedGroup 6 0xd42838069018e11540ef8069018e0f044a8899d12b2252c29e4597a4422ddc15981f48a7b031c7e98e271fa2066475888bb0eb20db418c857b11863f3a0efc0350a0e077c245c9590a19077e03480c703be115622d868b067a01ac30682b3071607d411882570429091e12b840c83bf01a412381df11761d641b683190af6005c214cd75118635ba0efc06912a2091c06383c1133a077c4a1424780d2254406383c1133a3c2470581991dfa22ec3ac836d063215ec4618f0283bf1bd421a853d0a32231c22a8a0080d313ec034894b1d5901a601a850712b214344a88069048d060e0fa83e5243501a6034925b12b20f040c186730cf2233c2cb89428307005c6b680c70306250c4c99309140214642144183802e35b41fd81251402006c0438d73030623140a588d70386233c2b6819f034208e4140406992b20f0403486730cf2233c2cb8efc80d3031c03485991df901a692d8bd1179a3c040438f070c56228444f885b229e233444e8b770552262438084f10b8e2fe413c857b0a3201a41ee84b50916077a2ccc99307ff105c500424792a2256406388c70cee091c00b88a90c56105c8c8885b1402269c6dd821d0a7a1fac28c92871ad9091e46383230cee256406381950b323c04892862b082e44ac8948867228e216c5008247134e36ec29e851907ba0ffc2df807513ea3bf22dfcdd10b22175c2d8ca910ec1166633b87eb043a27e22cbd23b0b4e2a1c3d945858a82154c3f144e78482139a2bfd0ab215a262485345739056227a2b6c0c705be158619a82a6844b1a1411243af86860eb41a182b7075d143e06382e10a1d0f9e4548a092322070c1f3455d8aba00d43e5853c8abb2fe438d81028a8f07ec2958b770552031c26384f1113e04c444e87050a7e1dec74089891d0d14fe74689891d0514e65088b8684032ddc15480c7098e13c44ac80350a7243f487982011cd914e609886f90e0514d678b8f1316aa1dfc3e8451b8ef6146a296cf131e163c445aa851b8f8a2dca287c333054d14366b880171e090316062816b0ac63a2a283cd67002e3bea282c1ed12f61faa27dc8df1ac513de1e99209084626c20a6c14d09ed10960f687eb0fbe10943eb883f1926298227bc1ed0fd6109498b89e100a1139e7ac819e899f003c6b544bf8262384201bc47314da1e0c1e985110c3e1e4c21886e9006d12860e48ba4890716dc6a285571c2908a625480ed031a08a4241449f88e629b40fc878307a610c4267849888f311e428583d28247048c3d28b5084bb09bc12e4495801e358a139c2730a1d124e33b86791e4512465818eea89033be433a8eec875f0ebc1ae889288bf1a1422f446b833e4c5c4f0804c88bf0f048d944539d6219d466f430995ce0c24871443d8ce219bc88144399fc619bc7ef439986622a2219cc3390731109e5818f6c88030c8c2c8816e87f32f8c5db43f588d6037a1f5c01b02950f9e621819e87af2d5c854867121450ede454919112220c6434191251156118c8a584950af6494a1cfc58d22c50d361f2834c872f0e5c338867521f50d3e02c834e8733442c3379104872f43c433790f487030e0469b4395901639321c0cc831a7234f43ea8d2c86ef1d2425f43718262399a1b0c7b502610d2e0f68425003622ca1a0c52104ed0c9e0f68798864b284414f432188c627d218acd9b05d3003c66f42db812e20b44ce42518c762284453912f2166428c68581c911de101486a8655058614642e6424d849a19cc12841158346068410e8114811b0f0c04642c783ae18a213dd1e5072908fe5ef8ec68453188c1f54103806a177205ec0bd0205085e5da8ed082eb19f4591410782ea041a0f0d2c50a0906ce061836083572eac760413597263b1201ec03d009504ae3ac88bb0af61cf203ec63300f9019670280651d8a18f43ff80ff8dc2126a032c1351d9201940d940d1844a032a050c66f0a3d0196068813500ca03fc09581ab03c2123405083ee83c306ac24681e10143028446c41e1a4b24044824867901ca0d220d5c1e1091a06ac2908ab322fe21642c688d104f6150a0d5c43503561efc19e865283c31a0c246880703c245fc76840a1886a19e402280a1202107862c685430da60d020d5d0210aba4132095c13500ca1e8c07fc0ff025610d416388d905d104ae343848d086a0ba48bf82191f3903fe07f812b086a085a095c97d130103fe07f897d15a903fe34391c7086a0782032c22907aa012c0d580ff00ca032c084901720760b1c80380d7160a1bbc09541098c660efc8e0406587aa1a1c0658633165240f480b903b0a420864032921910ee44bc46683dd076e0f14084928c843f45b442d8a3507bd06ae1ea804b01fe06ac06581ef20760b1c8038bcb101a2f6c1928a8483df18cc1dd91c08357012c1ea8077019503fe8e68ec681a304d402580d103de03fc02581ab111103fe0d580d1022608fc10f87a30e4603fc33c8b4d120a404207fc0ff091a011419088d90aba408207fc0ff05b60dc4808421f862a087c11f431581a20c547684321a09a4074482904a862b1a0c31d897085b7123446c8743204108fe068822982263b1a0d5c0d1026a012c0d581ef88563fe20d5c1ab0367012c75f41ab8452012c068811303660eec0f781ab0cf22d3480892d30a422acc80588590e6e21ec468872111ca284a0d5c8d90356))) (q (ReplayFast.packedGroup 6 0x168420f81fe865314ac1558107018e131c27f8b7712b201a40358035078206942738377065220e420b85471cee356474581251d090ca601a854f06510dde30c89d91c510ca61d49175045e2772155c10716ee0acc06384c700d2143c15583e505a211dc3568706855701a408380c7098e04cc49582ab056301ac5bb82b30a1e07d406384c70a064ad4210852716410aae5bb82a9018e131c4ac82aa82c3031c01a816112ce09be02b8af8848f091c13782b0855713c415582d58b1235c2155c2ab03e21e1c78e42b19bd21e1c6f642ab8556003c65d855719690aae123826f9782146c6b74247990e1e1c64541c98c7601ac5bb82b30a1e07d406384c70a0625640f386f10f4a46d41bb8b5c824b118c44f9125229622d489486b0820f122c03480c70dea041c27d849300d2031c4a8816b07fd041e3a085a900be19b44ee87b30a324b0423d406b856e0ca2034c0c7034a01a42638b7712b213fc15b82b3024a01ac0838959006a3c4c03481250bfe041c5bb82a9018e131c2788035039215b41fa8eeb1e1619e413741c9806a041c03481c9024a17fc1eb8b770552031c26384f1078211a413741c980d24964092c10700d22ddc1548959024a14f401a8247018e131c278852c824b041c4ac80351e26041c0348b770552031c26384f112b200d40e482d502490726083806916ee0aa406384c709e200d459681c908aa2894137cf0f13123c520e4c107006a01a45bb82a9018e131c2788959024b14d485787872151041e0348b7705660adc06384c709fe25640d2812500d6041c0348125048e2ddc15489590a7a072475c4247818e12ec26341c9818e131c27883c11d622e4403b91cb03910496083806912b204942ff8eb1048e3f046cb86790ac20edc7f4424780d204942b08125078201a423492590bfe041c7588b770552031c26384f1138609bc155824713120edc7f54247876e3f92092c10700d22ddc15480c7098e13c44ac8125048e0b5475c8407056226248e68fef0f0e3faa158cfe70f0e3f92123c10712b23ae40838eb1170604940348b770552031c26384f10782091c3038eb513123aea155cfbd13123f0a137cd931312366211cc239102d02ee0fa80bb04de0262123c1071d622e0c092806916ee0acc15b82a9018e131c28184f10392150457b87ab255e0b0c0fa86ad048e2c8495a42479d6a23bc65141c983923f944c48fea8393146c3818fef0e6e3f9a092c10712b23ae40348455020e2ddc15480c7098e13c475e87871d6d041e0348b7705660adc06384c709fe25640d28107024a01ae175833d00d620cc5398001048e4d8436282b107161cb42708597014a45d2092c069020e17fc4ac82ab1e3e3bd46b881251c2e15840e48589801e32da155c069020e158415543f596ee0acc15b80c7098e13fc281939703ea0f940a4921708ee0fd22b0c67d16ee0acc06384c709fe140c2c486eb08ee119c58485608b131e9c0ff456d96ee0acc15b80c70f120d32155c069020e0aac2ff827b16ee0aa406384c709e20f0423485890ada3bc44c48ef68b133c6c4c487f08adb0f0423480c7098e13c45bb82a90bfe09ec2b681250b1238640e48ba68b1326241db8f2e8adb0f046b6898917790aae0349259020d07265bb82b3056e031c26384ff0a060724957856d055607d421089c68393006c2358b2f03ca07fc3d681f4820f01a406384c7020e072425dc0610eb206240538b58839325640e48f3b039201a44ac810705aa3bd46b884bb1e69072603480c7098e256408382d516ee0aa427881c91df23ce433981ef239a16220e4c069018e131c2788b7705521e1c0838ef30cee07bc8e681c887cf0074212410792b2041c29e83e71e763c7c33a8d711e6a118c95043e780d2041c29e8b770552031c26384f107820f9c7918f390ce201dc8e585899e66262479e453d96ee0acc15b8959078208dc34090d125ce052436181f5066210321f3c0c7098e13c43c38f1d018e131c27883c10cea146c03b91cb03933cbc4c48f36820f25640e48f3b00d225640e48f1f020e0f9c2b98ef487cf25641f38ef50a3a3cd21f3c59112b2372c6fc8323224a16248a541c98a7a01a45bb82a9018e131c27883c103920f9c79185bf0a562ddc15982b70552031c26384f11df23ccc09289891c363cf42a0801b0f564abc0fa81e508d50f9e29e806916ee0aa406384c709e20f041f385c91e363bb424989890b8d172603480c7098e13c45bb82a90a7a07241f386750b923bc44c487451ded172633a83e700d215ce89289f5225211644d3821d05a10f9e29e806916ee0aa406384c709e214ac2b983e71e3a3bb425dc32309750f9e03480c7098e13c45bb82a9056e146c1f38f2f0586262457b8f368ae7227c44e87050ef63c746e4859106462bf20e4c53d00d22ddc15480c7098e13c41e08573039216fe77c8f33092626243038f3c839315cc29e8069078216fc78d8caf1dda07242028493118a171e3038f208b7f2ddc06384c713ce13fc01a85be8b870f3c97592288b7f27d433d84590d6a1c741e745738a7a01a45bb82b70552031c26384f1034a139c29583a9075e2e1c1618573197623bc79945738ae60f9e779832307cd16660a6801d0edd14f60348b7705660adc06384c709fe256496a8b87071607d40f387a50e5208ca22ac3c10bd9077e24a8ca880d3) (q (ReplayFast.packedGroup 6 0x3acc7868f2d0b22455c4df40c580d2030c5b48371082a1b5c24440a585c20a9a03ec0a51dda01a403e8033014a3bbc77c808b1531029603e82bb034608744ea8033014a3ac40628f23144605dc4d340c580d23c62052c07d0576068c10e89d5006602fc0628107014a3af45378a74814b022c2c580a51d1d041e6ba808b11c5031615d81a3043a27540348d6b1e5a3acc2c880a5880201cc307407d80fa3bb4034807d018a02947778eab09022eea052c0c316d2041c0528ef8820f2b041ca40c580fa077a052c97d1c1101f61dd806900fa029478c80c50036056c7588d691e46124c2c78323224a07243f78071023d03160528493048d0296062807d014a041c33c8bbb0cf22db475e4107877602942db867901862da470d858b0c0e452c70c869d0d35029633c83bb00d216dc7968e110036056c2b98eb280fb08cc06283bb020e01f413b85b7040a04e45198eb91d7a380c6518e8f0c0e008c75d8171246a3ad424280a484ef01a40b7c4cf1961029621983010bf6185c052407d818a041c2db807d02720eec5f2883917d501f633c85b7018a0eec0348cb11c22181c41c8f2b1d3a476c03e8f24820f01a40b781071aba08161dd82770a42181c5d3416f877601a42db81071aea351404588391ab50316034852b018a05bc7588d690392089c78e41c9912244920b7c16f040a07245dd8eb683932eec75c85571d790316062852b01862da40e4824684a30c9c21241c98b6e072470b8e150aae386a062c52b00d203141288233846635a2128c16f040a0944137c00f196909462c4855717760c520b7c16f03e32eec6ae40c5818a14ac1dd883903e2091e0988e0e83e307242c485b70906386a0e4c1c9026235420e4c5b71a8903162958069018a07241238eb104a207c42c783231e3e230c78e4251801e34b2123c20517ca148c13b808b05d108161028f2d047b147479342059fc63f842ab8fde839307246f382491b0107260b78be50a46022c13b8d9a82df37d46f98df10d263642099c1a316660682091cad106ca0582062c52b0246030c034817d040206940358161018a0a9c09d838913790316062806b0a56048c06181a506320ccc4de82a305520acc0fa823307aa01a409984f107a64824264847f0b7618740b78431043a255a062c06b02c214ac09180c300d20f540d281c90692351402b854b137a0a8c15482b3018a07d427883d324121324499847f0c3a10c40f387a48393180c6f3412380d205f4100812300d605840e44201904a16ba091c0c30e960acc03583d506320ccc0fa812309e20f4c90484c908fe187421881e722b505be278920907ee081440c912f07b60f742f5855507a611640b7848709ae13e479685571e4d048e09182010467003c657420181861d2c154812300d204ca0e4c0c3054e04fc09d82e100ae06020bec61513b20f4a091c0c30e960aa403480c5024613c441292ed07a505861a285e107a504ce5f28589026604e6045800f197504ce79687871e4d048e1ea806901861d2c15480c509e20f4c90484c908fe187421883f708b2048c02b8d4517b638ac42d81070ff23602091c4f124120fdc03583d30bc2030c3a582b300d204fc2a5831903ea079c0cf821d040a206440e912f11d60f74083852309ae1d8c6c24107899e320a062c2471ae101a6034806b01d2031410c833b0366130c336939d1e860b0c0fa823115e239d2074c0c7067e2f642d583ed12ce0d1413740c5818a00d4283806900d6031c2638345020e16a420d805f081e277457c81390b2603a40be410796ee0acc034806b018e131c1a28503020e058403481070266031401a8b2d16ee0aa403580c7098e0d142788959278a0aac0e481230afd07265bb82b3018e131c281806b0699048e034806b018e131c1a28b77278a0aac099850302460b4423b81c916b9048e034813300d6031c263834516ee0acc1f281230a95072601a806900d6031c263834509fe12bc091c0570401041e5bb82a9018e131c4ac80c5006a041c09190a2820f00d42788534818b01a40638107098e140c06285a900be0d7c4ee83cf051211420b0c23d16ba0f5c1fa8160818b041c03480c500d6031c2638345065104ce5bb82b3018e131c281850f07ca0b4423b85270e0d048e5bb82a9018e131c278895907fd031629580c5020e2ddc15480c7098e13c44ac8069024605ac09990b71016394a099c52b22be22b438282d307e242ec3c390b48247031c08384c709fe256409982330a562ddc159806900d606940e48123033e070c0f381f5066614e20e4c0c7098e13fc5bb806b006a0ddc27383a90f5d04ce29580c5020e2ddc15480c7098e13c44ac8069006a04cc0e4892b056209441ffcef51df2146c77940c5820e01a403580c7098e0d1419480c487eb0ccc0c1434d869a160c199816116b90aae5bb82b3018e131c28183d716ba11dc16882ab07c90f5e1e0883916ee0acc06384c709fe140c270853b15f207fc199847707ca0b42194c0c7098e2ddc4f382b309fe140c4ac806b006a0f042f68239247607d47a18333027616840ff823d08ee170a062c0c506510aae7a182df01e5031629582ab020e256403480c702d616642a384171d0a39dc6ac812501890ca60638107098e13fc4ac82ab04662ddc159806900d60d1428181a50652048c319819f03ce07d47a183330276) (ReplayFast.packedGroup 6 0x2d40cf81a32646070c15b80ed03ce07d412b8331042a084c336800715f503b6034817d016a068c0d2819f1eb200bc1438106816b02440178069034a02d436583a702fa03b2015c231046a0eec05f8ac7053e08348b09139005605fc0fe80f281db0eec8e587ae816b0acc0178231046a07d419880a101da00bc1188235056607d405a82e1022a0dfc19c870f072e2f2c8ed8f3310923cba08ac02f046a01a40be820102c20454076810f801e07c46b440b5836e00bc034817d040208d40b0811504620acc0fa83bb05920cc48e5870902f602d409c839706fe0ce43028523059e2b3c16540ed805e08d4159825701d9028605f80a081db03b408781b78e1e00ba09ccba7223e2f92087c1391a3d03b6159810f005e08c411a81f500d205f41008161022a0f540db8231046a07d419880bf031e03b416f81fd0f1e086a107c51f1999043e9e2810f127a0f4a0fed36d0aa248220dbc3d502fa0b2419883bb23961c240bd80b502ca0ce4302837f08a6148424e91eb059505961248be4810302040348eff00d200bc1aa845906f608742678d391a6e033c69e408180d2020477f41078d0e041a08ac33b0186017409f410780e60852076c231041e03160fa80a185be0a9a048c077005d020603480910102068a048c2b3056e01a4017868704ae05f4039821501030874267838080e70eec8e58e70805f0204017807300d202840408033005e01a404880d71ddd02460178073012216b40d2802f01020314048c081057602440d18a5f13aa1f7c990802f00e601a477791cd2586427c85085e913ae3eea050c4fb012b0e3c019409180e602041df8225034a041a040c073005e02040488ef91ac6124404a8ef3239a3bdc0b288de812b1244337801710923ba442d916d1306473474a8ef70742275c7554091805e13ec0408073160600bc24f91cd1df2124477980a11ded0206034802f1ddd012633b86731e7100be0398b030092231c024802f03fa0aec01989d50346035c77d89cd043a3ab40db88ec809300bc15d807300d206940d181a100660a2c1c7824102660e941d692cd239a1d6a017c0731606012401781fd00e6024404088c681230efc02d801b1b7644e40ad80d71df63ab48e68f091356278a040c67702622802024c0491e2e07f4034802f00e647340238f3d1c3609340b28f38809301a401781fd00e6473402386770262383470c824913ae38041d08e02808f0efc09e805b00360634254815b0b72431c90485f7012a0124023846a805f00bc581807280fb1a14114818d01da02742e98091094d00be5e78073005e02044a881a50342068c034838f0abe0e9405f8a450cee47344de854d00fa0454119408192a200bc0408072851332b4123c00f1acd0206034838f017e178c14c82b7077e06948e682250a9a139c1d4824700fb030c0c684a9152a0202017c951005e01cc03481a1051219fc3c1847300fa197c21d42898cee06840e181330649094e0988d44845b14541e740bb84fe1f4a017c07300d20694116802f0cee04c412f402f877e08942168513239a0acc3a882b700b644e40c680ed095248042a685d30af200bc11c846f06d617dc05d402f877e016c0069139044a473415b802f09cd08b603991cd077e089415b8677034a127c27383a9045a0d0c15382c3137a16540988c8d11de384a123c677026208ce5f58d44845b47343428677034a017c334831f005e11642ca81311a8a38542048e16805f0ea44de802f054e08bc0c642058c3a15bc3cf93a083fb01a448a81fd057601cc0348eff03460684019838f169e133c9d091cd03de1f7465841fd83fa01a448a41fd80d23cb403980690cee3ca477f8d6b03fa04f425f41fd9e5a3c9c1b082271c2206be067845901d901f63c1847314da10c40fe83d280e701cc03e84fa80e701f40348073035e3bf41028f18835f01cc03e81af02ee081606b8032835f19e415d80691dfe3c242c589d503463ab410e8323134e06f440e84f111d629043b0407380e6250c0d741eb8b1e3ac20d7c07300fa3bf2039c1af00fa01cc0f5850c80e701cc0d7807d1e12359433c915f01ee21ec03a8fc713f614649228e0a80e706bc03e8073128601f40d78efd00e701cc0f580171ae107ae55280171ae901ce77d8d651e1219e4892862b12fa03dc2a2912922da382c242858b0cf201cc03a8fc70c1e080c2918ead048a281c74b41c985664c820d7c07d02ef01a456d4127856607ac0d040c59dd64e3415d81a3051605dc019407d80fa270406281de80fb031403e8eea818b01f40d280c5040a00cc9c682bb03460a2c0938f0b02ef094c0e48711045a26fc08341278576068c9c6823303da05dc9c681c3006602fc1dd8f171d32359c1fc8127035d08ce01981a50466094c083423385764e344ea83bb00d206947eb82330bda041a119c1a314be0c4c365866124120f3c27884590fc9041e15d89d5020e1b2a102c205138208cc10280c500d2091c20a89bf09122b2c22c856512ba2d6a123cbcf0cf22db2102c0c500fa2cb42558f0a83ef030c5b441399a4a31fc0938d2a818b01f409c80c483930c4c12992cb0a664b0a09cc2bb034613640348139029a3c340bbc1cb137e122411687dc82734e3415d81a3051600cc4ea8069034a3c3412981f7020f0e9c24783af235d03160348f1900fa01a455f8277018a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc3c9878907ca02a2048c01d012202ec015409183be0244015801d017719f405d4091803a0eec2f68ae5018a02445d3810f0cf23c2c78d8f1f02e232ba062c02b003a19f413b80bb814a030c057c0af0f5207240c183e506560adc3ca836e814b072422d87a9030501ce159848f054500be0e4845b014a060a00ec02b020a00740158073034a00bc34483bf23660aec0d181a101760372039c0c509f6031447c81070056007458180c50d1204c41df8a0100b644e40394107818a05da06ec1a303421b2c1d6855e818b041c00e802b239a031458180dd023619cc2488ef51de2045477b411b9e5e3cd47888f37022b2f2c29088d322ed0376015801d239a2c0c062810701ba228408a88cd023604c42488ef51de21a9c77b411b854a383208ac18d0af64ae45b840dd821e0374339826f1add043e5d3851f0511041e00e802b00d2069406291cd077e05bc470810105521e9c27b84f109ba3ca44c48f24803b00ac00e8105931a1a2c19e80f30da628a410a82b304621afa079c2b7046a4f22062c7a301e5007600e802b018a00be319802e818b007401580c501e74b4c005812708b61afc078c63301db079c3d286f11266199a062c7a30055029619a80a4805f29ac019401d803a00bc15d81a10346069405d802b057606840d286cb06260c143888769235d02ee0e480f2805f00ac00e82bb017500760d2801d018a040407880c5005601a44ed802f01bb03b4654402f81ba42940178d0c81e3031400e81a5020209ec00e80f0820307240d181a101e7157c59983a50eb60a82078c1a503460684365821d060a22f415040c58056007405dc46900161d2a050c33501410076078802b13b61e8c00e80c51dda09ec05d8eaa818b007401587a313b603c40ab82c31dee09ec77a8ef116ea3baa00ec02b0f46276c078801d018a3c8413d8d691e16005c14640c58cf218ac8a7916d01e6031494d89bb117103ce33c8eb7076e357205dcb130189007601582b705661e8c4ed80f1017606940ab82c30f5207d417781e524360bc400e821d13c201441fb80f304f60dd473c8e771cca2dd473940f38cf20dd4706869b1c3103c605d802b0f4601a406e8eef005601a40988f2b1e3203c41db8f2681e337c41f58d52818b18ac8b68bbb11ca3bec2908f06817709dc05d80c504f6043c4a840c5995e25dc654802b196a0edc63a40bb817632bc24a802b01760acc0ab80c3034a1e8c3d482ef05e209ec20b8e0e817702ec0158157056606943d187a905de0bc4062849481db3bd47758ef702e23bc2062c679001e094a05dc9770056055c16187a3196e32cc38f8cb88123046c015402fa18242f425090c2805700ac01782bb0fbe2544048802f805600bc05d82bb028e48840e481a3046a297c0fa820506622b4c3aa40bb80560aec0178147034a02d60d181a10d960c4c52f408186961092015c02f00560204047c2370392068c15b8183066209942064081805600bc3408237034a051c0cf92e702921ba47ac402b805e02d40e4808f005e02d4040802b00d202ec1e188c70cea250a05dc915017618ac8b683c30a1a25ac4a140bb9d623af45528eb8816b254c015407391ae1844283402b805600bc0e48073011f03cc74f825680e700ac0e4802f244201a4040810100e60c247e480b50fbe0adc0fa83310142023a05ac08100d202ec23e81c92442023c05a875122d60a0c2868f011e0e1cdc77e8d6508c62d0a05dcdd321b2458c87340b5819a0adc563408f8c5645b456d916b09be3ab450185230a4a141c78380210c8238ec77e407380d201cc1288069017601cc0be83bb005e02040e49221011e346405a80bf0fb2082c10881a3031e0adc0fe81f5070e4d8a05ac069017600bc0408073016902ee20a89bf09122b2c2ec80f0816b01a41dd802f239602ea047c069005e05f405a80730102072491081070002001c076808f03fa18840828acb19aa067c98b820d018903b605d8489163a0ab205dc0bb01da0dfc19c8605072e21fc16787e112be2e4475840ed81da1ff420e8f0a81db18ac8b688a1225e03b205dc0bb087a10e41bf83390c0a0e5c8878569221902ee78680bb0c55041e01781c924423a7c0fa833109a503b618e82491d4502ee78c81e31c2102d60e49221016a001c3a582b703ea0cc405240b583960eec0e492210fb20b2474f81f506620b8410d82a10c5a02ec399407380d200bc0be80730e11020691081b31d3e03b2015c107016a0204015895081e73a7c8c181d104622ad2015c02f1d3e0dec118802b024e07d4198825703a100ae015802f04ca00bc1bd802b041208c474f894703ea068418282a0805700bc1bd82311d3e01a40e88319066207d415981a1021a070c1888b2b005603cc581868d00c2045409c868d00c205945d381610bca003c6bf86af1bc9059675d800f1b1e365431a8d9a822b045418581618c26203489d8be482730efc16d40f380d200bc1bd82311d3e074419881f505660684086831100562c0c09c402b86f608c474f81f505660e8c05f8595005603cc3b68601239104e601781d106f608c40308e9f066207d415981a11656070c346813902ca091a09cc1150c22083a08acd271a46331458d8d28820f00bc05a8e9f0d1a06cc9d4836904620e340fa8947244a134205ac081016a2542076c33b09864e742bb40b5805e) (ReplayFast.packedGroup 6 0x15c495a802b031a115c05c848501ea2004749402b83d618ec2d98301038a00ac09b40bb83d618ec31f862f0c5a02ec1068145044620942d184f716420f3c22489b10ae24ad43d486d3045e086c0e48add0201088e0f5822303d608a409c850913721e9c4d8422983d61b444dc8a7908da17049638001000e08962b8827484471e9c27b4139892e129409c420d8c7e023c76d40bb811e18fc76d8209015607ac31d86330c7e08346db8dbd18f6148486a885910f618ec31f8dbd0a42136c26f84f10af60f4c2398db90a3e19cc05d8db0841b18fc58c414588e61e0c536859f0b361e4c0a289b88367330441c8cd0811f18fc31e8ed9011e02ac31f86330c763b7c31e81b3194e18ec31f8405041a2dfc290925d10b221ec838420d8c7618fc0ab82c316fe10142908a6883673b647728ee71dbe329c052c5210cea05ca047c63d0c7e3b6431f81b30cf219c404780a5020a4162052c63f036619e476a863f0366023c22080a4811f19d433889b5011e423a0d9c1eb0156147c31f863b1dc902ae05581b2828f4aac0d040ab96ce083431d8f2b03d60f0c31e82231dde02ac0a38ac084470074319862f04463b240208f191e5a3c945478e9c8447007405f89ff16ce0192109c01d07dd084600e8870841f007433c8677204a044c818420d803a18f4319863f086a032a105c0171b7d071625481c4841318f431f8ed8840b006403242018c7e3b6a0f8c66f13ad06ce31f8edc813b099c38481b3012e12a40c6809d0036274a0f5c63f03cf2fb400e8a51003a3b5a0dbc677004d06ce3ba818c833b004c82a4197801e36e208bd1cd022e20820c8c01d047d063e0c7811702f5063e0138183803a06aa0bfc01d1d81049633d832e804f009c00c802702e2049400a816513820de46a6412582e2009c092801502ca27040208ddb0c5645b45819245173a3742092c171004e00d45b3402782e22c0c00e8171024a3b1c00e80650c7a009c1de8e3b148e3a9a092c171003a18f401a83bd0856411c8198da524760494820417180ea00744914075803a01d403283790199039600e87f4815701d407280c701560074032817106f2383a0b8c01d00ca05c40f1880d103e482c0cb928882e302fc063801d00ca01047088e1b13963802072c075082e033600e8bc300c901d607280cd00ea05ec0b8838f02fe27dc0208f1710be3c420bfc171071e05fc020801d002a058442f8d6e82ff05fc05f80c304923a3a0bfc171116e01041c78f2d10be27220b8c17101573c3405589f682e32d9c00e823f00822eec0618eb1017e030c53889cb1d1d03960668075003a030c0b8901520323e6407290170226473439d902281cb007480c80bf1ea2148c0618f99001616344c7902101ca181c811901d02fb0c8c47686a9032505c60b8800b01bd05c600e80bf0186000c0038ea702e2409c8128f53032203945b6903082e3030c00e8ea702e209245dd8a8481cb002c00e80e508d24b4c8244147803a10aa068c4fd085d03360bd8075019a03440a38b6702ca2da40be80151bba2eec6c7417d808200546b98d7513ae35720bbc58b03d5034600e80cd077601d40d2817102ca2da40bb868301a23b1400e8ea706823b420bbc01d1d4e05dc762407d804601f20bbc01d1da2275c0b04171803a3b22066c14700ea05c40bb804103f605fc066818f02fa0ae496a417f803a04d4020801d16ce08fc0b089cb15d905f65b482e682ef00741dd84690c0e05945b48ea702ee08fc5b6816082ef411c819823d1b4905c603a817d02e2007431d8ba9039e010400e8b67047e00540b0858d1ae20c8c214417183f600747538171019a063c1ad8a9c82e30074762863b1752007411f81710856163450585231d2105c600e823f02fe2a2c0b8816113960c8c4618f5a82e3411c82190412066155c6d24075818e01d42b1817a80eb01d40a3c01d078d037e21a801d034a0894065407582f6051c00e81a502fa059403a804124b2032c00e804124b204d4768808301be3b3c7658ecd24060d9c2948aec81bf007400d82c30cba2bd4160894f061a2cbc02983f70ace037c28c817080eb00742a181fb02ee0b0c03a83c1003a08fc0b0801524920c8c2c88d711ada17b42144075803a07ec0bb82c300ea150a0bfc01d1d9d01d600e823f02c20c8c2c89125141227d48a19159228e12cc03a827d0b6105f65b4816482f700745f6414788be051a0bbc0c70569051e043814681bb0aa406e4147944a00745f680c70a821ab40b2816b028e2fe413c87850a320f341fb8171803a315409a4165803a126a0b0c12f1da5051e495850309fe2ee205ac37b0d1a018405a8da30b9d02d61bd81470d1a018405a82bd0b9d052620c8b52828f0dec34680610262173a09cc41909ed04c60f48ce68237003c659411586aa01ac087c46d0e0e13da083c671127503ce188819c81bb13c43c340c58b4e096405dc6d1239101ae2ce822280d30efc2a982da8057000c05c83aa803b01a4015801d0cfa02bc035833d01e608dc220840d054e067c1828256815f0aec057809513e6001c01940af85761e343888a050ca60cd40d08313089502a605f80a8812307d4376846680d70244035801d005619f4057801d014a00aa035c091003a00ac0e4806b03060e2c0ab409181222542054c2b305ad0246015801d00d20244239838f045a)) (q (ReplayFast.packedGroup 6 0x83c2f6925b20661ea403d87a32076148403e407b8bda002c92c80b301620494913828118a101460288007009200740898041008a01ec8128035008e2e2c115407b80a2001c024801d0082044c0228679200a18f45c58ad880a3001c0248041034a0f5400e80cb0cf2060a024c0490306001a024c677000e007403d8493016a012433b8007003a014433b80ab1e1102d624980490cee001c00e80b5016e408c09e8064816f19dc09740b5803a19dc03d405180a233ca027c0e30095001e0278291000d014e3f6936f021627b2027c007009e479402985170cf20a4c56c4053a3ca19e4029400585b248741a880050495014e1498986809f001c029852b12ee18fc28b804e815b0b641a84053800e014c657409f94b600f2042d2c507ca0732029c63f14b60a4c115404f9eea00f2003ced5000e19e476d40079daa19dc003804f1dce3aa41c88edc800f001c027ced509aa19dc7738043808e2efa003ced50ce619dc336800700a6027c0218085212617e48334043a2a6061483580930f1a14040278042810b021404fd0650bfe423a042c6f5010a341483581f903e502162fc8ed680a719cc33b9063008e420c5c5907e800f001c76e8ed50ce6014c33b820a80a71fa498485651dc23dd4335804f8f4e11d2003c3c31606141c76a8007018e33ea003c677000e063476e85a71dcd001e1e18a01133619cc33b80070a5202b422f8ee4800f057c00180070cda006400b806500a6115c24292e107be214c42b8859112e1f348ce808501aa027c07d82f7009a013c0e181ed07ee06b476f4053803201940af80c9078604442bd86fd016a1f6c8ce87ef10b22aec08e83dd00a60c640a18edd078a138c2728a7e816b057c06c80d5058603ec02988570fde2aec18c8b871db9014e001928707ba0fdc02981ed1dbd02b60239083155641fa055c4730fae07ca053c2bb034600cc52784d913aa434c1dd863f09e648ec52f92c305ca46bc0e0835d04a9026e86983e5033e068c15f8acc812b11e41e8802d01b610440ff85fb0599023e01e8ff080fb191c37480d1125202b447f407580da0192028c04102a5011e015801d0c7a18bc028811301be011c0db812e808f00ac028862f0c7a037c31d8be10056014431781eb0c7a037c0558047003a044c316818300c22f54496818b0cde0582028c04703d600ac055863d0c7601441e1805f008201d477c8ef709022e547764075892601d202fc01d1d8e3b0433c817080a302ac023805103d600ac00e862f00be01947638709067a3b4c04584131d21017e319862f0c5a010402f8f331e46071c5138ebd0b1a0b148bf8ea5091a104c70d405f80be08640bb405f8a42137c43b912f24ba0fdc1e7845903262f7a028c63b03d602ac015801d1da23c840208a271e7a0be41a94047805618f401fc01d026900ae31f802b007e3afa021c62d146d00fe31f8ae88057023c10080bb041207ac055863d0c7618cc31f862d0056010c02f8051014e0c7c43a81fd136211c42ef827f029200fc023807d0a422e3203ecedf00fa340c205909480fb01f4680840b212501f639b8b41168e10143bd8d04808f33fc846908521161014290896c807f18fc0f5804300be21d431980bb00a2029c316831f08e226c413f8149015618ec015820907ee00fc2bd8457090a011c29083d910b244bc46888a100fa42148bb908a80fb19bc5d64047a10e340c84686dd212900fe0f580bb0086014402f80a710ea18b418f8471136209fc0a484590c7618fc01f8dbd211a424484a80cf0be6089c82d403f817602ac31d81eb0086014402f80a710ea18b418f8471136209fc0a4820907ee45ec2ba863f0c6618f40fe802b0a42011c506809519fe42148458f6706ae1cdc03e8a17016e00fc4ca40958cde003c68240479b6e31ec6df840b1b71010e01580bb03d618f4319804308e61e0c536849f08f2228c4208430808700ac05d8209015618ec319863f00861dcc6688fb11f663ee4290840a8087010c5d681f11719010e0cb8cfe805707ac05d8209015618ec319863f005648241e984f70846116423884730bbe12945b2874f1b560144023821d012a010c2bd85f101363b840f880cf2121026e84a9089211e424c290873714162d143488b46808708748e48043212a4224847905d212614848bb88cd1475010e2c7804320b6423414e90908087148402140959f6a3ecc0678fb880a3129402f85a52731011e0f5802b24364c8c0d184f70f5a2b72021c9e303e24162015c0bb03d618b401581390a12142c02189b113e1010e01591ad03d618cc31d802b02624b0c09c863f017618b404a80b514be0afc0cd89e10bea115c227800107960142015c0bb03d618b4015847314da126436080b88057185405d863b0056011c0d087af074e0ea40214047805607940f4804302664cf4225404386b6069a015c1eb0dbe18b40158061013a0d54090821b155e26c4132857101360152015c1eb0dbe02ec316812300561b5405c861d084615c402185b30f36011c30e8ddf0dc60eac00181368087063422b8ddf008502e628892c7104a113a015c1eb0c7e02ec055863b09e20824316802b0002001c02f85b901720fdc2e0844f090a03d46de905b1f6e423484a8227037903d62908fcd07b102e61128aca805707ac09180bb015613c4104863f0c5a0c7c32d8aaf1362) (q (ReplayFast.packedGroup 6 0x116446187d70632025c2c040f3819e004c05780d11c0e007402784e8819f001c06c868f01a601040278e17002602bc0688e07003a009c72a80f3068e033a079c45908ba1f5c72440d9800e004c05780d11c0e009c1e080d90bda394206cc013015e0344703801d0b8a0f0400985ed00ee3972069c007002602bc0688e07004e383c06980d903de392206cce0f015e1a3402a40d38786004c05780d101ca381a068c2fb009502be06880af1c0d0346009804b258a036431c81d9088a0c1c0688df718e6110c15b81b481a34a5c4ef8752815f001c00e802700ca26dc00e801300ee2dba027c013078226a4068401380260334703401380962ddc15b8013009e1eac5664013800e012c0098b77018e131c27882a901b2385c020853f0f0e0f0444f80af04963a02057c89d17d23862009c0e51c0e012c96280130cba2e1c3b5825e8027001c07980e51c0e036470b82c305c60b940098e5b1c420c3c7304013800e039470380d900820b9401a88a1225e227c45a804b05ba07841718e17002602bc04280d31d06393c740877b08ca3552069c00701ca381c17288a1225e03cc1fd80fb01a6386207dc0e51c0e03d61718e0081e700d470640d98096031c06885371c8d03465be800701b2034470340d992b2012a068c01d00ca009c0ac40c587fa101472d405396ee4b1402981cd03ae39ec0c38780818307640274053a58a075c00f8053039902e612d8385159a1942057cc8f193e326439f8c9c812f0aa402080971cc603647034097800e1dec3c3912509e2451c5fc857b0eb901e60038319170e0b0c38f406b8182169c25687e8809f096c3284041970a0102021c007278d01067038037803a01040324007809e01e4003800f006e10d41ac806b00860014027406b800e004450e8036809f01ac04b8006806f010c00380c5077e00dc581804f0bda00440654037818a010c01b80f301a100de01b8043018a01ac570863f1dce19dc76a40378086031433680f5000e00c402180c5177e02bc4a88043000e00c4336847314da0f3c1e9803707c602e207ac5f9018e1fa49848789006601cc38b871b0aca12dc1f284750d75031607d80f500d6010c76d8493258a12040628e6f073103d607a80fb800e004476340f581ea001402140f98342068c11d8acc81eb01ac76d4079808601e4079c237073a39bc0d180c502da1fda068c0d100c221d402140d1800e01ac0188bf080d7001c008800700620074032804300d6016c2548a49119101ae068806b003a0502077c0c1066d0346020801d1d8e19e40288ec0818b098c20640b7803a02da05dc0ef01f21ce418680f28153028405483e4816f00440324097806213aa022c6cf00f1010e05b80970086031402240b7808e01140c48042812f025c02180450cda034403c80610175025e0038011003a011402180070062025c0324043800e003c02186731add010e0218007001e15aa021c0b70086011206ac047237102de02285ff170a035405b40df801e371a05bc19d000d011613d8101020a011203ecacd033d011603e8101003a0104028804480d700747634051803a0142003c0b7000e01ac08040d9803a0812003c0d9000e19d407a887d01bd036607d80d900d6041a07dc06b032103d603580f501f6042a087c047039d042e003805901ea019405b812e820f02dc55140f580d6007405b8aa301b319b400380790c7e098c06c8001171219243fb8847159a08d410a829708950366003866d00f202ee05192c50b9d01ae03580d9194e03d403580d9000e02ec1b6888881eb036403580b701a33b843378ee680d701ac0038061016e19b401e8e6f01a2028c131810703a2186425283b90de503460308ac480d7001c030806b01a22b1403c40d181b2329c003806b06da0364068406b81b219b400380b700d6041c085810f01ea044e6dc801720c903d605b866d000e01ac08380d90cde36fc08580f5021f043c1aa410b816e33fc3378d04820f018403c80a304c64cf42e789690f5d0156030806b117612c41da81070c462d7c14d84cd00aa2c7c3f18e70820f01842588121021615f206cc01d01b2041a085c3b5018e159c942805481b3001c00e80d901762fb206cc01d01b2001c03081070e162322083c0d900ca02dc083866f025d041e06c818b00c903ee33a823e81b3001c07d809701f603646dd40fb81f635a405b86751ae903ee07d80b7156104060838f1d0cea3ce207dc0d9000e01645a5886e81eb005c83540df816e058206cc66d018e002c0238630816f02dc5e3800681ab007408940d1911202ee11080ab027902de06880bb016e001c06a80d901b7007476d40d983d201bc06c40d581a202ec05b801d000e33e43388cff046e4c8a068c0bb016e001c06880d5003a3b6c06cc01d0ce23b8206ac237081a068c15b825681a30cf400340bb816e001c3368e6f01a2035405d83e881ab001c05b81d50c7e098c48481ba81a3001c05b800101a207545c440d1800e02dc000866d1cde02ec0688215046a19240fa40d184c6001a05dc32d14b102de0038051000e02d603c8aea816702cc38b84ec816713b4277871b096d01f603c8ee10ce23b6a03dc2eb008e263203cc37d00950146020806700c90126289854d178a093c4924007800e00740248041143a001c00e804902260104022805100ca01e48038ce905ea) (ReplayFast.packedGroup 6 0x11c0e041218166035c05f8e97000600ac063803d018202cc06b8f0701661494001802b018e00f406b84430242234478291771e01035606a80b301ae3ba206ac0d5016602fc07d8e9481ab000c01580c7007a110c06a90a701b32e640ef40d581b204a477580030056031c01e80c109720f440e183f701aa050477b40d5820200ac063803d0006030422192c5258602cc864852501a90406063802b020200f206ac0c7005600f4059800b0242049443d84f124324adc06a90ca825302fc2138f6e8203039c398806e805700ac074c0ab1da900ae05580c31d52031c00580d5020202ac063802b071e3b9c07480b301560c8c5418ee11ac223b41578910805702ac76d802b01d303a40558ed88217031c00580d4805702ac54180b30a460404063800b0b1a00ac06a8ee102fa3b9a083c0d51b7d03a60748101815602cc06b8ed681e7058476d40e981562a0c05980ab09d6072c24484f101ba3b9206cc161016702cc06380ab1db902ce0638003007a030479580d90165039e063803d271a074c15d81a300060304962844301f207d41d88b4f0e2a4b3206cc0d9018e221c00180c7007a23c40e681d701d101fe10e807e81b3031c01e80030886029c06c80f30386039a079c0c7007a000c0cf81a101d3087414c807f80fe06e2073c0c71e52050479240d98006031c01e8443258a02fc1fb920907a22c7493080c71e4a031c78684051961030617280d88167031c77740af808e296a055c007030502a62c680d0814316340b840938a4602462c780d0805700ac5d44081804a012a03fc11d048a44a4083404f803a0eec67d80fb036501260278897018100be1d28389088d002603f867d0102241c0ab83030f7e039c017800910ca0e2c024836305020a3c160817504e6024a024c6bb0d6e132c97b402f81860074024802f130a2fc2024c0c308b6241c0ab83030092487403ec3e500f901260488a05003a19f40408048812319f404080c308b6241c0ab830301ce028405481f5129a07d433e80910dda3f540cb404980920352004c67d01020cfc3bb87930f2a04a419f80c3027e002406a4081867e030c38685ab01661dda03fc0c301e6210c22d80e880d701fc77282a9006a3b645be8ee3018e01ac15984c709e2053c76f808109d501fe5be8ee30776031c5128ee101a611a47734079874a0eb415b844a80d702fc1dd85851dca01ac773807f1db60664020811d015e381c8a79147114e176c6b08ea90bae164419084591dc22ea42f68edf0e6e01e4085877924521b6c327407f80d616140558ee11dce3b9408e914702563b54027889d015e229c07a91910ef607bc03f8edf07c23aa439b870109461bfc080806480d706940358eda834b02fc01388331daa008c2c28ee502963b84587836701de329c23b86eb0022485c0548ebe833b062476d41978d06011c36c41938bf202aa013c1891c0d001e0038026831f001c540418d800e2c520bcc00702f1062e003892c8313001c4054187800e1df20c2c00707e105de0038b3a82e7001c3084171800e28320b1c007062d05860038bba82bf001c46c4159800e182a0aac0070e05054e0038b74829f001c4c44149800e480a0a3c0070c110516003843e8287001c0f14141800e231209ec00702c504e600381a8826f001c71d4135800e493a099c00705e504c6003814e825f001c8a14125800e4a32090c00722bd047600391248217001c3b04107800e080a082c00700c21ae2055c0ab030a00d424f410189e248241fb82a90df6051a07dc007049103d600388a881e70eec06a40dd800e4ab2069cb7701ba131a068c007141501261e083bb077a0122067c0071625025e003818e812b001c5a44005800a383404a804b01a2031404b80cf1bee034a062d2c50c860b9415181a10542000c39281a2812f001470680950a460344067804b258a03cc04b80070c564a3442d84f107ba1c4c35592c3018903ce291804b1bee001c70b862b251a455442d84f107ba0fdc90480c481db18e407640d180960aec04a80051c1a034470840b9856e02e415340d181a2385a069cc9b1cfa034c73f40d98c86096c0e040d3800e076a067c0950192012c962801f03ae23c415b87ed019e011c0df40d1800e457c43d81550492382a067d2c505ba4d4c0fa409580960254700809ba58a02fc17186a30ed60a9a04ac09507e6380204ac0f5000a38340258e0100522cfc7088e19000e148464681731c25001602580950a9219140028a5b0136385c12f8007009600b41e884b9040e0fdc0e180d11c31026e2a492c50576025c53192d724560bf204bca4f006502561de80d480df0b748d74005812a3834037804b000a07640e1863f14b619ec646863f1c26001c2028815090a497c04b406f809600140ea826b07ca068c025800504d614c2002c0cf009600140d0819f013601bc11c8280819f18fc13582dd037503160628c96812f001c93a4095800e012c04b84b90386025470b83d107ee2de406780d1918a384a04bc04b0c7e025a067c3bd0cf64b7c70c4005800a012a060c3d103ba12e2057c0071141025e52d825e80ef001c28f404f800e227a020c0070c55004e00380130082013c0c78e06809f030402540418026010405780d11c0e007403280cf009e01dc14a404f81a6004c05780d11c0e0074079854301b2013c70b89f50b22)))) (q (q (ReplayFast.packedGroup 6 0x2ba200fc00f1112006e0078b77003601ac025401b803e035402a801b00a6004c01c850503da00ec04880b10a821fb201ccb77001e007c02a8ee30036014c009803900760adc5858503009a07d405881e5138e1fb421080ef008901360078ee30f5201160698ee68073003c00f80d516ee3b6c0b5846100e60adc12e804503ea1ea477389f500723eaa022c055003602c40f289c7009a1fb402284bd01c20262025c00f00a6044a01cc00f002e27d46c4401f89d6003e00782dd01022e1496787af0bea2772007c63f13a2020498c8b870cba039c4d6804b003e035c1598039010a02fc00782910aba017c30f86190b6a040a042d319009618fc56687c903e9017e585850300a602ec935405380be0304042805317d9021604e808500be001c76b40c1810a017c00383c104962fc202fc29300be2ddc042800700d5017e0638085000e35840608013002a017a063c09d010a001c1e0824b03263b5a04ec8fd010a001c5284085813a004c063808500a62b62063c0850186004c1e0895304964152042c2930139014e042805303ae007c1349192813b0274061c0131756004c0bf40c1818200d400980071dd5030647e8114801f0ccc007408193460b9435280b9010102ee01a888c80bf017c75f40b5823635b204ec0131da901fe76d89931dcd01564ac8b7d17d9004e000801d006a0f0405380c1013a004c03f810500a902761e080a70182027400a8055006a004c0c48d66814f0594000409d814e000400e806500b2040424d4055813a000400e80550935029e0bd80008147045c790409d83220002049c01d197203c41f740278002007402c810117d9003e16e80b2800302d400792c5004e000405a800f0d0e173c051408d82da0432037c28902de03ec5f24067806a05ba013c00f016a39bc34382630fee009c0d1816d0429009e007863f04c6211c05a8e6f046a009c0fa404f87760032022c0c70185009e324800f804e003c0198888804f009c022800f0066289c0798542801f003c013c10b1db9003e02780671dc6003c03780451db601947ca8b0d0b1a009c7f983bb01a2104c2918f4c804f011476d8133002e02ea007c04f00ce3b8c0078ea90d0e011476d858d004e13d4099801708b202ec350808c804f011476d858d00de009c8328237161a05e470340279b6601141cf8eda801f013c013800f008a024c76d4027809e011476d8027012705846c44027812601bc0228edb046e2c3401340938776013c037810b008a3b6c0498e0700b204042098cff013a2f5c23185230279024e053806e809f3584007810700ce024c445811100de042c0228edb1dc2130470381f7009d024e03281f70c49019e03780451db6065400880671112329c20181f71d26381c291818680cf00440ca806f008a3b6c2a1858d00ce3b9c0bc80931c0e016444481010776104c6604067808a3b6c2c6812f008a3b6c037848d00ce381a03ac83d1dcd01be574806f00ea3b62037ced9023e042c0ca806f1db9047e76c810b008e1b84275410b8216045601a8ed88217011476d810b020a381a085c3c1018213aa05dc0451db6367411b808c814f01140ce40558d1a01a402a4045814e02ec08a8045020f294476b40bb808a13aa053c0a7008a3b72001c003017502e600180b881a7000c0694073800601ca082c003030904060018b4a81e3000c50740eb80060b1a073c00315e90376001872a81af000c7234033800600ca06ac0031b75031e00192848187000c36340c18006267205fc00324390036001800c8167000c15340a7808a2c0c76c810500063a4c97a84ea813b2c9c2c68edc80bf0f5402f4037806e386a048c3b301e101fe6078ec4805f0e9c017406980d2027203cc01d1d4d01c60a6801b07cd01be0018ed7069e0194001806f133e3b6a037c00300663b8c01a83bd002e2a94083403b87660eb412093228057145c01e400b8c0217f493e400580ee3b92001c003018e002c023831a8007030c0638003005600f422180051d6a00ec05980c7005600f403881a10386001406b80c300de3ab403c84f124120fdc0a08eb880f302cc01d80dd00f101be00280b301ae030c75680030056039c16e80c7007a4b141d280712446030c03782550382040403c81a1034600ec060844301664b0c1e4871109e21acc34b83cf10f20fdc894816702623baa03cc0c7005600f403881a1038623c401d80050006110c05980d7017e030c4288f47197a01e40538f4880f305041ab83f707a23d12038c0c7005600f400280030886030c75a80050166035c0618eab1d5a00ac063803d0532000c038807f033d01c601580c7007a0aec154803b000a030c0e1818d1d7100ee00280030056031c01e80c114f900160388005018e00ac01e80bf00760a644788be48077031c01e92c500760adc03c82a080e30014063802b007a000c05f80712326075c5f2407184d600aa01dc003159a07d40cf82850371001605980710076048406a80c70056030c16c80eb160600141cd81611e4501c601d802b018e00f45cc800301822e9a01dc10b016600ec292807101223c5a038c0b300ee048201dc12101aa000c01580c7007a0304059810b024a163c1918f1511da21e401d87ef2252047c4d3821d00e20734644412581f643fa090c0030056031c01e92c50186048407382bb074a0b74037922304aa) (q (ReplayFast.packedGroup 6 0xc000801d00da0194409800f00060004008806d002e004c00e8b030d0e08642a1801900ca00540238021026e374200cc00f0026000c000801d002201b429780648027003c00880470dc2029c0014011801e006400180010046014400b8027002210d402087cf229e004c87488231cb209840bc80250af60dcc0ae8089048a090a009c023004e000c0008011002600640724013801e010442d843500060004028801702f223744be815f1f923dec33190ec8023004400b80271df9004600780030002009c00e801900ca14bc00180610d1a0004011801d0032019400881730025009e00780030002007400c80650046009c0148687005e018401a80c901e2004c6584035802a003c6b581731ab5004e030868700020074032818b0026024c751402f801e008c020916d000201446578f191e4600bc7588119014500be0078f1900ba1f0407d8e9a8053003c21a80270006000400e801900ca008c02880470d0e010407a918b0052073c1b48245247e050c64680371c222e8c7094029801e01048a78029091a098409a8f2c8053000c0668000804f000c00c80b700010096001804b000100660018001004e059200bc00f0006000400e801700320194518807910e2033c4aa4017800200740348204802710d408b400383be06ac00e8013000600bc0118095002e36c46e681d705da058c6bd4013801e3bba001c00f1dde003c0018bab2006007482a80af02a2000e0098035004a00d4017802301f63a54014809b05c6037415b80b30072067c0018383159900e6962819b107500d6007802f00460eec3238bab007a023c03280472372032c80980972022029401d402f801e2eac0178183011d00be06c8024805712e40ea81d3005a1914398808d01fa112a00dc1230275002e0168645001600bc0c040138026003c0238bab2016007401c801b01be343a009c01301d1009600e8ed48027004c149800f007a076498b819f258a007c01980ed0481004e0098ad680470a2401f800f00563b62009c00f008900260078043001200f476c800f0026002401e80350086014c02f800f007a3b6c290802303ee02a42a14023801e00f44444013801e010c02a80098026014c021803500123b6c012804d00b2008c67a404d80020104026905b160e07dc4cc8fb6809b00cc771804122da14840b488e51dae07dc754402580863b64004c009106e32b2004c035001201346574009804a004c02988370012016c66e80bd00ae333402781471a35016e0b080cf1a35002602985210152014c0218001002620dc012805b00d602f4655814717420022035c18f19a5016e01283bb0066056c66d889502a5004e009805b106e004c02d80530086000401a8edb00d607dc03881611f6101ae021805b00a63b6458380331dc605dc76b405b801e004c0298043006a00f476d805b1fea41bc21b81f702b2113202dc00f002600d4021803d1db6014c02d81f7089a16340b8800f007a017e7ff80151b79016e007803d00862222009c00f0086004c02ac03d194d008e1dd80fb02c206ca009c053008600d402a8d031db633f467b805919ea0eec093805b00463304045801280b71484027805718f633442c6911d0272458c2428459072633fa02ccd0302ee00cc771405580a600d401280550886348a02ac02500aa016493393190b0e0b8c0568cc9011634fa02cc0250885015601284431a5d002665e8ccf0012332c0a58cc280a7003c021805319f6348401e802500aa110c69a4055801e00f469d9267263203ac16182e31a7209b40a44053801e3b74026c00f106e00f2021c007030600ec0078043003a01344148cea809b003c02c801d020221ca021c00f042100ee01a8191006a00ec0558043014228c4025c00f003a043a021c0430156016465681011df5010e01a803b015600740c8804b0a42033c0218a310899012e02c807b001e28c43fe811d10ce05146b3403b800e00ec02580590305012e08082128077007410b4035807600d2022c2fb007900ee06a8952806b003c01a864700b600ec0228007009a0404034805316d634345e4804a809b0114003803b006a01540268069212d0156007806921350136290804d043e0102026c0070c8e2f24616804b8082148442d916d24ba0f7c26d84df0ab212d42f385bd1089011606a804501c633d2022c0e319ee003c0718cfb00b60efc89c80fb198100ee01d80d501c6340a01dc00701aa013201ac03501c6011406a804b0076340c003804d80d2344a01dc435019600ec0038053001e01340348d0c80a701a4684404d8082148410f891c8077003c67b803b19f5012e01a80e3086a011400c80ca808b0354007801d19ee340c67d8521008600ee03b8cf4806b00d4071803901aa007417f40398002415a01ac00701c6035467e401f801e00f417280b90189006e007809e80274b4c773400f801e030c003800f8072004c0078065003a29440098065003a003c76b801300ca0074007801b1db6381c01a81891db1006e0098065001e2df422f801d0bfe3b9c771805316ee042458582a909e2034c0aa908d0e6e4212009c0130036060c003801b801e014c00d801f1b7200547fd401f8026003c76a800f003e006c01c803b008a3b9c04180871ffd01160078d9d16fa155c771403b8036003c01c8d9d044e007c5be8ee31db606bc03f4039801e) (ReplayFast.packedGroup 3 0x12004c3d500ca002c0188008801700440078001000e000c76e80770002001c5c68003801e00f4019800f007a145c0078003007a002c0118727003e019c16a80b5001a2e9a005c00f0016003c01e8be502de28b405a82d5001a007c5d3400d801e00f403b80490045000e007803d0a2e0b8c001806e801703ec0b74003801e00f400182dd002604b2001c00f007a005425c81b105ba0b8c009800b001e000c016803d088612e40e98645098a0f44006802b1606156c031827100350056007803d015e0b8c007806e80232fb400881e680274b1407c82b700f9004628b8950801b0ef4016800c800707ec000c0130022))) (q (ReplayFast.packedGroup 2 0x8c02380fe801300140118b03006600440018005004600747718009079e0f4c5fb83f709e200344ed800a801b003c00e8003210241f40a78bfd0281002e001801d1dce0f4c27885ef01b50026008800508b200244ed80228013003c00e800301b63b7407b8ee6800b0044004800f003a000c76e801d0006) (q (ReplayFast.packedGroup 1 0x3400480110006002c06d801d077600142348074801b003c004801d0022000c76e400ba39a0012004c001000e00440018ebe800b003c0048011000a) (ReplayFast.packedGroup 0 0x3000e0002001c00515d2000a002c005001e00f2002c1950007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37007 : (runProg 6 (evenMask 217) (s37007,get4 s37007 0) p37007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h70 h74 h89 h114 h119 h121 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37007 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7500,(R u65 Z24 65)⟩,⟨(R Z1064 u17 17),Z5007,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1826,Z6314,Z1826,Z1826⟩,⟨(R u112 Z2436 112),(R (R Z7037 u10 10) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z320,Z3708,Z7616,Z320⟩,⟨(R u32 Z1218 32),Z5173,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1975 u70 70),(R Z6723 u70 70),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u113 Z2714 113),Z7158,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z590,Z4044,Z7798,Z590⟩,⟨(R u32 Z1432 32),Z5391,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,Z6815,Z2165,Z2165⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7251 u10 10) u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z775,Z4859,Z775,Z775⟩,⟨(R u96 Z1600 96),(R (R (R Z6035 u10 10) u70 70) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2304,(R Z6924 u70 70),Z2304,Z2304⟩,⟨Z3167,Z7365,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,Z7529,(R u65 Z118 65)⟩,⟨Z1101,Z5061,Z1101,Z1101⟩,⟨Z1857,Z6422,Z1857,Z1857⟩,⟨(R u112 Z2480 112),Z7058,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z354,Z3767,Z7651,Z354⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5211,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u119 Z2015 119),(R (R Z6748 u10 10) u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2759 u50 50),(R (R Z7185 u10 10) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4532,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1482,Z5551,Z1482,Z1482⟩,⟨Z2203,Z6849,Z2203,Z2203⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7270 u10 10) u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4915,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1640 32),Z6106,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2334,(R Z6949 u70 70),Z2334,Z2334⟩,⟨(R Z3210 u128 128),Z7405,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3613,Z7547,Z159⟩,⟨(R Z1145 u70 70),Z5083,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6534,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2615 113),Z7093,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3831,Z7670,(R u65 Z447 65)⟩,⟨(R Z1359 u74 74),Z5263,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2058 112),Z6766,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2819 119),(R (R Z7203 u10 10) u74 74),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z670,Z4762,Z670,Z670⟩,⟨Z1512,Z5776,Z1512,Z1512⟩,⟨Z2231,Z6876,Z2231,Z2231⟩,⟨Z3077,Z7294,Z3077,Z3077⟩⟩,⟨⟨(R Z988 u81 81),Z4935,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6174 u10 10) u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2351 48),(R Z6972 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z7431,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3656,Z7589,(R u65 Z239 65)⟩,⟨Z1186,Z5132,Z1186,Z1186⟩,⟨Z1932,Z6626,Z1932,Z1932⟩,⟨Z2674,Z7135,Z2674,Z2674⟩⟩,⟨⟨Z545,Z3863,Z7746,Z545⟩,⟨(R u89 Z1399 89),Z5303,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2110,Z6793,Z2110,Z2110⟩,⟨(R Z2862 u55 55),(R (R Z7222 u10 10) u74 74),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z736,Z4792,Z736,Z736⟩,⟨(R u96 Z1549 96),Z5969,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z6904 u10 10) u70 70) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3130 u57 57),Z7319,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1024,Z4977,Z1024,Z1024⟩,⟨Z1796,(R (R Z6226 u10 10) u74 74),Z1796,Z1796⟩,⟨(R u112 Z2389 112),(R Z7003 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3430,Z7471,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3501,Z7505,(R u65 Z30 65)⟩,⟨Z1070,Z5018,Z1070,Z1070⟩,⟨Z1834,Z6354,Z1834,Z1834⟩,⟨(R u48 Z2458 48),(R (R Z7041 u10 10) u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3724,Z7622,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5185,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1981,(R Z6729 u70 70),Z1981,Z1981⟩,⟨(R u113 Z2724 113),Z7166,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z613 u74 74),Z4084,Z7816,(R Z613 u74 74)⟩,⟨(R u96 Z1446 96),Z5404,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,Z6820,Z2176,Z2176⟩,⟨Z2985,(R (R Z7256 u10 10) u74 74),Z2985,Z2985⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4868,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),(R Z6047 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2311,(R Z6933 u70 70),Z2311,Z2311⟩,⟨Z3182,Z7371,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,Z7533,(R u65 Z128 65)⟩,⟨Z1114,Z5065,Z1114,Z1114⟩,⟨Z1865,Z6442,Z1865,Z1865⟩,⟨(R (R u112 Z2487 112) u128 128),Z7073,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩⟩,⟨⟨Z372,Z3774,Z7655,Z372⟩,⟨Z1307,Z5229,Z1307,Z1307⟩,⟨(R u119 Z2019 119),(R (R Z6752 u10 10) u74 74),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2769,(R (R Z7189 u10 10) u74 74),Z2769,Z2769⟩⟩,⟨⟨Z653,Z4680,Z653,Z653⟩,⟨(R u89 Z1498 89),Z5603,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2209,Z6854,Z2209,Z2209⟩,⟨(R u127 Z3032 127),(R (R Z7275 u10 10) u74 74),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4923,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1645 96),Z6122,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2339,(R Z6954 u70 70),Z2339,Z2339⟩,⟨(R u127 (R u119 Z3252 119) 127),Z7411,(R u127 (R u119 Z3252 119) 127),(R u127 (R u119 Z3252 119) 127)⟩⟩⟩,⟨⟨⟨Z186,Z3617,Z7555,Z186⟩,⟨Z1151,Z5092,Z1151,Z1151⟩,⟨Z1906,Z6546,Z1906,Z1906⟩,⟨Z2645,Z7108,Z2645,Z2645⟩⟩,⟨⟨Z512,Z3848,Z7685,Z512⟩,⟨Z1377,Z5269,Z1377,Z1377⟩,⟨(R u112 Z2067 112),Z6773,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2823 119),(R (R Z7208 u10 10) u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z692 u10 10),Z4770,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1521 32),Z5875,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2237,(R Z6888 u70 70),Z2237,Z2237⟩,⟨Z3087,Z7304,Z3087,Z3087⟩⟩,⟨⟨Z999,Z4958,Z999,Z999⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6185 u10 10) u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),(R Z6977 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z7445,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3666,Z7595,(R u2 Z260 2)⟩,⟨Z1191,Z5140,Z1191,Z1191⟩,⟨Z1948,Z6643,Z1948,Z1948⟩,⟨(R Z2678 u114 114),Z7139,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z556,Z3869,Z7753,Z556⟩,⟨Z1403,Z5330,Z1403,Z1403⟩,⟨Z2131,Z6798,Z2131,Z2131⟩,⟨(R u119 Z2867 119),(R (R Z7228 u10 10) u74 74),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z740,Z4799,Z740,Z740⟩,⟨(R u96 Z1559 96),Z5982,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z6909 u10 10) u70 70) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3135 127),Z7330,(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z1029,Z4985,Z1029,Z1029⟩,⟨Z1801,Z6258,Z1801,Z1801⟩,⟨(R u48 Z2405 48),(R Z7011 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,Z7480,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3510,Z7510,(R u2 (R u1 Z38 1) 2)⟩,⟨Z1082,Z5031,Z1082,Z1082⟩,⟨Z1846,Z6366,Z1846,Z1846⟩,⟨(R u48 Z2466 48),(R (R Z7046 u10 10) u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z346,Z3758,Z7630,Z346⟩,⟨(R u96 Z1244 96),Z5196,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z1998 u55 55),Z6734,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2736,(R (R Z7174 u10 10) u74 74),Z2736,Z2736⟩⟩,⟨⟨Z618,Z4172,Z7826,Z618⟩,⟨(R u96 Z1456 96),Z5425,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u74 74),Z6824,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7260 u10 10) u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4880,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6066 u70 70),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨Z2315,(R Z6939 u70 70),Z2315,Z2315⟩,⟨Z3191,Z7376,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z7538,Z141⟩,⟨Z1122,Z5069,Z1122,Z1122⟩,⟨Z1869,Z6462,Z1869,Z1869⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z7083,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨Z385,Z3799,Z7660,Z385⟩,⟨(R Z1333 u10 10),Z5247,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2025,(R (R Z6757 u10 10) u74 74),Z2025,Z2025⟩,⟨Z2776,(R (R Z7194 u10 10) u74 74),Z2776,Z2776⟩⟩,⟨⟨Z658,Z4739,Z658,Z658⟩,⟨(R u89 Z1503 89),Z5720,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2223,Z6858,Z2223,Z2223⟩,⟨Z3045,(R (R Z7281 u10 10) u74 74),Z3045,Z3045⟩⟩,⟨⟨Z967,Z4927,Z967,Z967⟩,⟨(R u96 Z1650 96),Z6142,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2343,(R Z6959 u70 70),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7417,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3639,Z7565,(R Z190 u66 66)⟩,⟨(R Z1172 u55 55),Z5104,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1919,Z6577,Z1919,Z1919⟩,⟨(R (R Z2650 u50 50) u51 51),Z7113,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z531,Z3855,Z7734,Z531⟩,⟨(R Z1381 u25 25),Z5277,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2074 112),Z6780,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u127 (R u119 Z2830 119) 127),(R (R Z7213 u10 10) u74 74),(R u127 (R u119 Z2830 119) 127),(R u127 (R u119 Z2830 119) 127)⟩⟩,⟨⟨(R Z697 u10 10),Z4776,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1531 32),Z5903,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2241,(R Z6893 u70 70),Z2241,Z2241⟩,⟨(R Z3100 u128 128),Z7310,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1015,Z4968,Z1015,Z1015⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6195 u10 10) u74 74),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2375 112),(R Z6993 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3394,Z7450,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u2 Z264 2),Z3677,Z7600,(R u2 Z264 2)⟩,⟨Z1195,Z5144,Z1195,Z1195⟩,⟨Z1955,Z6686,Z1955,Z1955⟩,⟨(R u49 Z2687 49),Z7144,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z560,Z3874,Z7771,Z560⟩,⟨Z1413,Z5353,Z1413,Z1413⟩,⟨Z2136,Z6803,Z2136,Z2136⟩,⟨(R u119 Z2873 119),(R (R Z7232 u10 10) u74 74),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z749,Z4816,Z749,Z749⟩,⟨Z1572,Z5998,Z1572,Z1572⟩,⟨(R u112 Z2281 112),(R (R (R Z6914 u10 10) u70 70) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u127 Z3145 127),Z7336,(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z1036,Z4995,Z1036,Z1036⟩,⟨Z1814,Z6282,Z1814,Z1814⟩,⟨(R u112 Z2428 112),(R Z7017 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,Z7489,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3519,Z7524,(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1093 u81 81),Z5057,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1852,Z6402,Z1852,Z1852⟩,⟨(R u112 Z2474 112),(R (R Z7051 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z350,Z3762,Z7644,Z350⟩,⟨(R u89 Z1283 89),Z5202,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2007,Z6739,Z2007,Z2007⟩,⟨Z2754,(R (R Z7179 u10 10) u74 74),Z2754,Z2754⟩⟩,⟨⟨Z634,Z4348,Z634,Z634⟩,⟨Z1466,Z5479,Z1466,Z1466⟩,⟨Z2189,Z6841,Z2189,Z2189⟩,⟨Z2999,(R (R Z7265 u10 10) u74 74),Z2999,Z2999⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4907,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1631 32),(R Z6089 u70 70),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2328,(R Z6944 u70 70),Z2328,Z2328⟩,⟨(R Z3205 u128 128),Z7401,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3589,Z7543,(R u2 Z155 2)⟩,⟨Z1134,Z5078,Z1134,Z1134⟩,⟨Z1885,Z6482,Z1885,Z1885⟩,⟨(R u113 Z2605 113),Z7088,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z403 u70 70),Z3823,Z7665,(R Z403 u70 70)⟩,⟨(R u89 Z1340 89),Z5259,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2045 48),(R (R Z6762 u10 10) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2783 u114 114),(R (R Z7199 u10 10) u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z666,Z4754,Z666,Z666⟩,⟨Z1508,Z5738,Z1508,Z1508⟩,⟨Z2227,Z6866,Z2227,Z2227⟩,⟨Z3055,(R (R Z7286 u10 10) u74 74),Z3055,Z3055⟩⟩,⟨⟨(R Z983 u81 81),Z4931,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6162,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2347,(R Z6966 u70 70),Z2347,Z2347⟩,⟨Z3322,Z7422,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3647,Z7573,(R u65 Z232 65)⟩,⟨Z1180,Z5110,Z1180,Z1180⟩,⟨Z1924,Z6602,Z1924,Z1924⟩,⟨Z2664,Z7130,Z2664,Z2664⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3859,Z7741,(R (R Z538 u3 3) u9 9)⟩,⟨Z1394,Z5289,Z1394,Z1394⟩,⟨(R (R Z2105 u9 9) u33 33),Z6787,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2836 119),(R (R Z7218 u10 10) u74 74),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R Z721 u70 70),Z4785,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1535 32),(R Z5954 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2253 48),(R Z6898 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,Z7314,Z3105,Z3105⟩⟩,⟨⟨Z1019,Z4972,Z1019,Z1019⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6209 u10 10) u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2385 112),(R Z6999 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3424,Z7455,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z300,Z3701,Z7609,Z300⟩,⟨(R u32 Z1209 32),Z5152,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1967,(R Z6717 u70 70),Z1967,Z1967⟩,⟨(R u49 Z2700 49),Z7150,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z564,Z3878,Z7785,Z564⟩,⟨(R u32 Z1425 32),Z5376,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2159 u10 10),Z6810,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2959,(R (R Z7237 u10 10) u74 74),Z2959,Z2959⟩⟩,⟨⟨Z771,Z4821,Z771,Z771⟩,⟨(R u32 Z1577 32),Z6022,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2292,(R Z6919 u70 70),Z2292,Z2292⟩,⟨Z3158,Z7360,Z3158,Z3158⟩⟩,⟨⟨Z1041,Z5000,Z1041,Z1041⟩,⟨Z1820,Z6295,Z1820,Z1820⟩,⟨(R u112 Z2432 112),(R Z7028 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,Z7494,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7502,(R u65 Z25 65)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5013,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1827,Z6315,Z1827,Z1827⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7038 u10 10) u74 74),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3710,Z7617,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5178,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1976 u70 70),(R Z6724 u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7162,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R Z591 u10 10),Z4056,Z7802,(R Z591 u10 10)⟩,⟨(R u96 Z1440 96),Z5393,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2167,Z6816,Z2167,Z2167⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7252 u10 10) u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z777,Z4860,Z777,Z777⟩,⟨(R u96 Z1601 96),(R Z6042 u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2305,(R Z6930 u70 70),Z2305,Z2305⟩,⟨Z3175,Z7367,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,Z7530,(R u65 Z125 65)⟩,⟨Z1102,Z5062,Z1102,Z1102⟩,⟨Z1859,Z6426,Z1859,Z1859⟩,⟨(R u112 Z2481 112),Z7062,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z359,Z3769,Z7652,Z359⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5217,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨Z2016,(R (R Z6749 u10 10) u74 74),Z2016,Z2016⟩,⟨Z2763,(R (R Z7186 u10 10) u74 74),Z2763,Z2763⟩⟩,⟨⟨Z650,Z4536,Z650,Z650⟩,⟨Z1486,Z5561,Z1486,Z1486⟩,⟨Z2204,Z6850,Z2204,Z2204⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R Z7271 u10 10) u74 74),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4916,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z6113,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,(R Z6950 u70 70),Z2335,Z2335⟩,⟨(R u127 (R u119 Z3248 119) 127),Z7406,(R u127 (R u119 Z3248 119) 127),(R u127 (R u119 Z3248 119) 127)⟩⟩⟩,⟨⟨⟨Z161,Z3614,Z7549,Z161⟩,⟨(R Z1147 u70 70),Z5086,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1899,Z6535,Z1899,Z1899⟩,⟨(R u113 Z2616 113),Z7094,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3832,Z7671,(R u89 (R u65 Z449 65) 89)⟩,⟨Z1360,Z5264,Z1360,Z1360⟩,⟨(R u112 Z2061 112),Z6767,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2820 119),(R (R Z7205 u10 10) u74 74),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z671,Z4763,Z671,Z671⟩,⟨Z1516,Z5808,Z1516,Z1516⟩,⟨Z2232,Z6883,Z2232,Z2232⟩,⟨Z3078,Z7297,Z3078,Z3078⟩⟩,⟨⟨Z989,Z4938,Z989,Z989⟩,⟨Z1712,(R (R Z6178 u10 10) u74 74),Z1712,Z1712⟩,⟨(R u48 Z2352 48),(R Z6974 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,Z7432,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3658,Z7590,(R Z244 u70 70)⟩,⟨(R u119 Z1187 119),Z5133,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1934,Z6630,Z1934,Z1934⟩,⟨(R Z2675 u114 114),Z7136,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z550,Z3864,Z7747,Z550⟩,⟨(R u89 Z1400 89),Z5304,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2116,Z6794,Z2116,Z2116⟩,⟨(R Z2864 u55 55),(R (R Z7224 u10 10) u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z737,Z4793,Z737,Z737⟩,⟨(R u96 Z1556 96),Z5970,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z6905 u10 10) u70 70) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3131 u57 57) u63 63),Z7323,(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩⟩,⟨⟨Z1025,Z4979,Z1025,Z1025⟩,⟨Z1797,(R (R Z6230 u10 10) u74 74),Z1797,Z1797⟩,⟨(R u112 Z2390 112),(R Z7006 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3433,Z7473,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3503,Z7506,(R u65 Z32 65)⟩,⟨Z1071,Z5019,Z1071,Z1071⟩,⟨Z1843,Z6361,Z1843,Z1843⟩,⟨(R u48 Z2461 48),(R (R Z7043 u10 10) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z329,Z3733,Z7624,Z329⟩,⟨(R u96 Z1238 96),Z5193,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1988,(R Z6730 u70 70),Z1988,Z1988⟩,⟨(R u113 Z2725 113),Z7171,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z614 u74 74),Z4092,Z7817,(R Z614 u74 74)⟩,⟨(R u96 Z1450 96),Z5406,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,Z6821,Z2179,Z2179⟩,⟨Z2988,(R (R Z7257 u10 10) u74 74),Z2988,Z2988⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4870,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z6050 u70 70),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2312,(R Z6934 u70 70),Z2312,Z2312⟩,⟨Z3184,Z7372,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3534,Z7534,(R u65 Z129 65)⟩,⟨Z1116,Z5066,Z1116,Z1116⟩,⟨Z1866,Z6454,Z1866,Z1866⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7076,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z377,Z3793,Z7657,Z377⟩,⟨(R (R Z1328 u10 10) u25 25),Z5230,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u119 Z2020 119),(R (R Z6754 u10 10) u74 74),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2770,(R (R Z7190 u10 10) u74 74),Z2770,Z2770⟩⟩,⟨⟨Z654,Z4716,Z654,Z654⟩,⟨(R u89 Z1499 89),Z5658,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2212,Z6855,Z2212,Z2212⟩,⟨Z3034,(R (R Z7276 u10 10) u74 74),Z3034,Z3034⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4924,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z6130,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2340,(R Z6956 u70 70),Z2340,Z2340⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7413,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩⟩,⟨⟨⟨Z187,Z3618,Z7558,Z187⟩,⟨Z1154,Z5097,Z1154,Z1154⟩,⟨Z1911,Z6550,Z1911,Z1911⟩,⟨Z2646,Z7110,Z2646,Z2646⟩⟩,⟨⟨Z518,Z3849,Z7686,Z518⟩,⟨Z1378,Z5271,Z1378,Z1378⟩,⟨(R u112 Z2070 112),Z6774,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u127 (R u119 Z2827 119) 127),(R (R Z7209 u10 10) u74 74),(R u127 (R u119 Z2827 119) 127),(R u127 (R u119 Z2827 119) 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4773,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1522 32),(R Z5879 u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2238,(R Z6889 u70 70),Z2238,Z2238⟩,⟨Z3092,Z7306,Z3092,Z3092⟩⟩,⟨⟨Z1002,Z4960,Z1002,Z1002⟩,⟨Z1749,(R (R Z6186 u10 10) u74 74),Z1749,Z1749⟩,⟨(R u48 Z2362 48),(R Z6979 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,Z7446,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z261,Z3668,Z7596,Z261⟩,⟨(R u119 Z1192 119),Z5141,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1950,Z6646,Z1950,Z1950⟩,⟨(R Z2680 u114 114),Z7140,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z557,Z3870,Z7762,Z557⟩,⟨Z1404,Z5332,Z1404,Z1404⟩,⟨(R Z2133 u121 121),Z6799,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R u119 Z2869 119),(R (R Z7229 u10 10) u74 74),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z741,Z4803,Z741,Z741⟩,⟨(R u96 Z1560 96),Z5983,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z6910 u10 10) u70 70) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3139,Z7333,Z3139,Z3139⟩⟩,⟨⟨Z1030,Z4992,Z1030,Z1030⟩,⟨Z1809,Z6262,Z1809,Z1809⟩,⟨(R u48 Z2406 48),(R Z7014 u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3439,Z7481,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3512,Z7511,(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1089 u81 81),Z5033,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1847,Z6367,Z1847,Z1847⟩,⟨(R u48 Z2471 48),(R (R Z7047 u10 10) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z347,Z3759,Z7631,Z347⟩,⟨(R u96 Z1245 96),Z5197,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1999,Z6735,Z1999,Z1999⟩,⟨Z2748,(R (R Z7175 u10 10) u74 74),Z2748,Z2748⟩⟩,⟨⟨Z621,Z4212,Z7848,Z621⟩,⟨(R u96 Z1457 96),Z5459,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2186 u74 74),Z6827,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7262 u10 10) u74 74),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4881,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),(R Z6070 u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2316,(R Z6940 u70 70),Z2316,Z2316⟩,⟨Z3192,Z7391,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3566,Z7539,(R u2 Z152 2)⟩,⟨Z1125,Z5070,Z1125,Z1125⟩,⟨Z1870,Z6466,Z1870,Z1870⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7085,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z386,Z3800,Z7661,Z386⟩,⟨(R u89 Z1335 89),Z5252,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2032 48),(R (R Z6758 u10 10) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2780,(R (R Z7195 u10 10) u74 74),Z2780,Z2780⟩⟩,⟨⟨Z660,Z4745,Z660,Z660⟩,⟨(R u89 Z1504 89),Z5727,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2224,Z6862,Z2224,Z2224⟩,⟨(R Z3049 u121 121),(R (R Z7282 u10 10) u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z968,Z4928,Z968,Z968⟩,⟨(R u96 Z1652 96),Z6146,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2344,(R Z6961 u70 70),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7418,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3642,Z7566,(R Z191 u66 66)⟩,⟨(R Z1173 u55 55),Z5106,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1920,Z6578,Z1920,Z1920⟩,⟨(R (R Z2651 u50 50) u51 51),Z7115,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3856,Z7735,(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1383 u25 25),Z5280,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2076 112),Z6783,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u127 (R u119 Z2831 119) 127),(R (R Z7214 u10 10) u74 74),(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4778,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u32 Z1532 32),Z5907,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2242,(R Z6894 u70 70),Z2242,Z2242⟩,⟨(R Z3101 u128 128),Z7311,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1016,Z4969,Z1016,Z1016⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6198 u10 10) u74 74),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2376 112),(R Z6994 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3395,Z7452,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3680,Z7603,(R u2 Z265 2)⟩,⟨Z1201,Z5145,Z1201,Z1201⟩,⟨Z1956,(R Z6713 u70 70),Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z7146,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z561,Z3875,Z7773,Z561⟩,⟨(R u32 Z1414 32),Z5368,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,Z6805,Z2138,Z2138⟩,⟨(R Z2892 u128 128),(R (R Z7233 u10 10) u74 74),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z761,Z4817,Z761,Z761⟩,⟨(R u32 Z1573 32),Z6002,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),(R (R (R Z6915 u10 10) u70 70) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3146 127),Z7342,(R u127 Z3146 127),(R u127 Z3146 127)⟩⟩,⟨⟨Z1037,Z4996,Z1037,Z1037⟩,⟨Z1815,Z6286,Z1815,Z1815⟩,⟨(R u112 Z2429 112),(R Z7019 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3447,Z7491,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3521,Z7525,(R u65 Z115 65)⟩,⟨(R Z1094 u81 81),Z5058,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1853,Z6410,Z1853,Z1853⟩,⟨(R u112 Z2476 112),(R (R Z7052 u10 10) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z351,Z3763,Z7645,Z351⟩,⟨(R u89 Z1286 89),Z5203,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u119 Z2009 119),Z6741,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2755 u50 50),(R (R Z7180 u10 10) u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4400,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1474,Z5537,Z1474,Z1474⟩,⟨Z2192,Z6846,Z2192,Z2192⟩,⟨Z3009,(R (R Z7266 u10 10) u74 74),Z3009,Z3009⟩⟩,⟨⟨Z920,Z4910,Z920,Z920⟩,⟨(R u32 Z1632 32),(R Z6090 u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2329,(R Z6945 u70 70),Z2329,Z2329⟩,⟨(R Z3206 u128 128),Z7402,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3591,Z7544,(R u2 Z156 2)⟩,⟨Z1139,Z5080,Z1139,Z1139⟩,⟨(R Z1892 u33 33),Z6486,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7089,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z405 u70 70),Z3827,Z7666,(R Z405 u70 70)⟩,⟨(R u89 Z1342 89),Z5260,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2047 48),(R (R Z6763 u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2785 u114 114),(R (R Z7200 u10 10) u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z667,Z4757,Z667,Z667⟩,⟨(R u89 Z1509 89),Z5743,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2228,Z6867,Z2228,Z2228⟩,⟨Z3060,(R (R Z7291 u10 10) u74 74),Z3060,Z3060⟩⟩,⟨⟨(R Z984 u81 81),Z4932,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6166,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2348,(R Z6968 u70 70),Z2348,Z2348⟩,⟨Z3324,Z7424,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3649,Z7576,(R u65 Z233 65)⟩,⟨(R u119 Z1181 119),Z5116,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1927,Z6606,Z1927,Z1927⟩,⟨Z2671,Z7131,Z2671,Z2671⟩⟩,⟨⟨Z541,Z3860,Z7742,Z541⟩,⟨Z1395,Z5290,Z1395,Z1395⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6790,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2840,(R (R Z7219 u10 10) u74 74),Z2840,Z2840⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4789,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1546 96),Z5958,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z6901 u10 10) u70 70) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,Z7315,Z3115,Z3115⟩⟩,⟨⟨Z1021,Z4973,Z1021,Z1021⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6210 u10 10) u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2386 112),(R Z7000 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3425,Z7458,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z308,Z3703,Z7610,Z308⟩,⟨(R u32 Z1210 32),Z5160,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1972 u70 70),(R Z6718 u70 70),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7151,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z565,Z3879,Z7790,Z565⟩,⟨(R u32 Z1426 32),Z5378,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2161 u10 10),Z6811,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2962,(R (R Z7248 u10 10) u74 74),Z2962,Z2962⟩⟩,⟨⟨Z772,Z4843,Z772,Z772⟩,⟨(R u32 Z1578 32),Z6026,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,(R Z6920 u70 70),Z2295,Z2295⟩,⟨Z3163,Z7361,Z3163,Z3163⟩⟩,⟨⟨Z1042,Z5002,Z1042,Z1042⟩,⟨Z1821,Z6309,Z1821,Z1821⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7029 u70 70),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3455,Z7496,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3496,Z7503,(R u65 Z27 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5014,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1828,Z6322,Z1828,Z1828⟩,⟨(R u48 Z2456 48),(R (R Z7039 u10 10) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3716,Z7618,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z5183,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,(R Z6725 u70 70),Z1977,Z1977⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7164,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z600,Z4068,Z7810,Z600⟩,⟨(R u96 Z1444 96),Z5395,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2168,Z6817,Z2168,Z2168⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7254 u10 10) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4862,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z6045 u70 70),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2306,(R Z6931 u70 70),Z2306,Z2306⟩,⟨Z3179,Z7368,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3530,Z7531,(R u65 Z126 65)⟩,⟨Z1104,Z5063,Z1104,Z1104⟩,⟨Z1860,Z6430,Z1860,Z1860⟩,⟨(R u112 Z2483 112),Z7068,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z360,Z3771,Z7653,Z360⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5224,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u119 Z2017 119),(R (R Z6750 u10 10) u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2764,(R (R Z7187 u10 10) u74 74),Z2764,Z2764⟩⟩,⟨⟨Z651,Z4652,Z651,Z651⟩,⟨(R Z1489 u25 25),Z5562,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2205,Z6851,Z2205,Z2205⟩,⟨(R u127 Z3030 127),(R (R Z7272 u10 10) u74 74),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z936,Z4921,Z936,Z936⟩,⟨(R u96 Z1643 96),Z6114,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2336,(R Z6952 u70 70),Z2336,Z2336⟩,⟨(R u127 Z3250 127),Z7408,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z184,Z3615,Z7550,Z184⟩,⟨Z1148,Z5088,Z1148,Z1148⟩,⟨Z1901,Z6538,Z1901,Z1901⟩,⟨(R u113 Z2617 113),Z7097,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3842,Z7672,(R u65 Z450 65)⟩,⟨Z1368,Z5265,Z1368,Z1368⟩,⟨(R u112 Z2064 112),Z6770,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 (R u119 Z2821 119) 127),(R (R Z7206 u10 10) u74 74),(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩⟩,⟨⟨Z679,Z4768,Z679,Z679⟩,⟨Z1519,Z5857,Z1519,Z1519⟩,⟨Z2235,(R (R (R Z6884 u10 10) u70 70) u74 74),Z2235,Z2235⟩,⟨Z3080,Z7298,Z3080,Z3080⟩⟩,⟨⟨Z992,Z4942,Z992,Z992⟩,⟨(R u2 Z1727 2),(R (R Z6181 u10 10) u74 74),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2359 48),(R Z6975 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,Z7433,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3663,Z7592,(R u2 Z258 2)⟩,⟨(R u119 Z1189 119),Z5138,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1943,Z6634,Z1943,Z1943⟩,⟨(R Z2676 u114 114),Z7137,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z551,Z3866,Z7748,Z551⟩,⟨(R u89 Z1401 89),Z5305,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2122,Z6796,Z2122,Z2122⟩,⟨(R Z2865 u55 55),(R (R Z7225 u10 10) u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z738,Z4794,Z738,Z738⟩,⟨(R u96 Z1557 96),Z5974,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z6907 u10 10) u70 70) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3133 127),Z7325,(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z1027,Z4981,Z1027,Z1027⟩,⟨Z1798,Z6242,Z1798,Z1798⟩,⟨(R u48 Z2402 48),(R Z7008 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,Z7474,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3505,Z7507,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1076,Z5029,Z1076,Z1076⟩,⟨Z1844,Z6362,Z1844,Z1844⟩,⟨(R u48 Z2462 48),(R (R Z7044 u10 10) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z330,Z3738,Z7625,Z330⟩,⟨(R u96 Z1241 96),Z5194,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1990,(R (R Z6731 u10 10) u74 74),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z7172,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z616,Z4124,Z7818,Z616⟩,⟨(R u96 Z1451 96),Z5413,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6822,Z2183,Z2183⟩,⟨Z2991,(R (R Z7258 u10 10) u74 74),Z2991,Z2991⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4877,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),(R Z6054 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2313,(R Z6936 u70 70),Z2313,Z2313⟩,⟨Z3189,Z7374,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,Z7536,(R u65 Z130 65)⟩,⟨Z1119,Z5067,Z1119,Z1119⟩,⟨Z1867,Z6455,Z1867,Z1867⟩,⟨(R u113 Z2511 113),Z7079,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z378,Z3794,Z7658,Z378⟩,⟨(R (R Z1330 u10 10) u25 25),Z5236,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2021,(R (R Z6755 u10 10) u74 74),Z2021,Z2021⟩,⟨Z2774,(R (R Z7192 u10 10) u74 74),Z2774,Z2774⟩⟩,⟨⟨Z656,Z4734,Z656,Z656⟩,⟨Z1501,Z5687,Z1501,Z1501⟩,⟨Z2217,Z6856,Z2217,Z2217⟩,⟨(R u127 Z3043 127),(R (R Z7277 u10 10) u74 74),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4925,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z6134,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2341,(R Z6957 u70 70),Z2341,Z2341⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7414,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3619,Z7559,(R Z188 u66 66)⟩,⟨Z1160,Z5100,Z1160,Z1160⟩,⟨Z1912,Z6570,Z1912,Z1912⟩,⟨Z2648,Z7111,Z2648,Z2648⟩⟩,⟨⟨Z519,Z3852,Z7687,Z519⟩,⟨Z1379,Z5272,Z1379,Z1379⟩,⟨(R u112 Z2071 112),Z6777,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u127 (R u119 Z2828 119) 127),(R (R Z7210 u10 10) u74 74),(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4774,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1523 32),Z5883,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2239,(R Z6891 u70 70),Z2239,Z2239⟩,⟨Z3094,Z7307,Z3094,Z3094⟩⟩,⟨⟨Z1004,Z4966,Z1004,Z1004⟩,⟨(R Z1759 u114 114),(R (R Z6193 u10 10) u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2363 48),(R Z6980 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,Z7447,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z262,Z3670,Z7598,Z262⟩,⟨(R u119 Z1193 119),Z5142,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1951,Z6650,Z1951,Z1951⟩,⟨Z2681,Z7142,Z2681,Z2681⟩⟩,⟨⟨Z558,Z3872,Z7768,Z558⟩,⟨Z1406,Z5338,Z1406,Z1406⟩,⟨(R Z2134 u121 121),Z6800,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R u119 Z2870 119),(R (R Z7230 u10 10) u74 74),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z742,Z4805,Z742,Z742⟩,⟨(R u96 Z1561 96),Z5990,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z6911 u10 10) u70 70) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3140,Z7334,Z3140,Z3140⟩⟩,⟨⟨Z1031,Z4993,Z1031,Z1031⟩,⟨Z1812,Z6266,Z1812,Z1812⟩,⟨(R u48 Z2408 48),(R Z7015 u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3443,Z7482,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3514,Z7522,(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1090 u81 81),Z5036,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1848,Z6370,Z1848,Z1848⟩,⟨(R u112 Z2472 112),(R (R Z7048 u10 10) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z348,Z3760,Z7632,Z348⟩,⟨(R u96 Z1247 96),Z5198,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2002 u55 55),Z6736,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2749,(R (R Z7176 u10 10) u74 74),Z2749,Z2749⟩⟩,⟨⟨Z622,Z4236,Z622,Z622⟩,⟨(R u96 Z1458 96),Z5464,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u74 74),Z6828,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7263 u10 10) u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z883,Z4891,Z883,Z883⟩,⟨(R u32 Z1628 32),(R Z6074 u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2326,(R Z6941 u70 70),Z2326,Z2326⟩,⟨Z3193,Z7398,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3572,Z7540,(R u2 Z153 2)⟩,⟨Z1126,Z5071,Z1126,Z1126⟩,⟨Z1871,Z6470,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z7086,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z400 u70 70),Z3810,Z7662,(R Z400 u70 70)⟩,⟨(R u89 Z1337 89),Z5253,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2035 48),(R (R Z6759 u10 10) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2781 u114 114),(R (R Z7196 u10 10) u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z664,Z4751,Z664,Z664⟩,⟨(R u89 Z1505 89),Z5732,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2225,Z6863,Z2225,Z2225⟩,⟨Z3052,(R (R Z7284 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z970,Z4929,Z970,Z970⟩,⟨(R u96 Z1653 96),Z6150,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2345,(R Z6964 u70 70),Z2345,Z2345⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7420,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3644,Z7568,(R Z193 u66 66)⟩,⟨Z1175,Z5107,Z1175,Z1175⟩,⟨Z1922,Z6579,Z1922,Z1922⟩,⟨(R (R Z2652 u50 50) u51 51),Z7117,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3857,Z7738,(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1388 89),Z5287,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2083,Z6784,Z2083,Z2083⟩,⟨(R u119 Z2832 119),(R (R Z7215 u10 10) u74 74),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4779,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u32 Z1533 32),Z5943,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),(R Z6895 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3103 u128 128),Z7312,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1017,Z4970,Z1017,Z1017⟩,⟨Z1765,(R (R Z6202 u10 10) u74 74),Z1765,Z1765⟩,⟨(R u112 Z2377 112),(R Z6995 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3397,Z7453,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u2 Z266 2),Z3684,Z7606,(R u2 Z266 2)⟩,⟨(R u32 Z1203 32),Z5146,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1958,(R (R (R Z6714 u10 10) u70 70) u74 74),Z1958,Z1958⟩,⟨(R u49 Z2698 49),Z7147,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z562,Z3876,Z7775,Z562⟩,⟨(R u32 Z1418 32),Z5374,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2144,Z6808,Z2144,Z2144⟩,⟨Z2946,(R (R Z7235 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z764,Z4818,Z764,Z764⟩,⟨(R u32 Z1574 32),Z6006,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z6916 u10 10) u70 70) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u127 Z3147 127),Z7353,(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z1039,Z4997,Z1039,Z1039⟩,⟨Z1817,Z6290,Z1817,Z1817⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7021 u70 70),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3451,Z7492,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3522,Z7526,(R u65 Z116 65)⟩,⟨Z1095,Z5059,Z1095,Z1095⟩,⟨Z1854,Z6414,Z1854,Z1854⟩,⟨(R u112 Z2477 112),Z7053,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z352,Z3764,Z7647,Z352⟩,⟨(R u89 Z1292 89),Z5206,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2010,Z6742,Z2010,Z2010⟩,⟨(R Z2756 u50 50),(R (R Z7181 u10 10) u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4408,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1476,Z5543,Z1476,Z1476⟩,⟨Z2197,Z6847,Z2197,Z2197⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R Z7267 u10 10) u74 74),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4911,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1633 32),(R Z6098 u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2332,(R Z6946 u70 70),Z2332,Z2332⟩,⟨(R Z3207 u128 128),Z7403,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3593,Z7545,(R u2 Z157 2)⟩,⟨(R Z1142 u70 70),Z5081,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6490,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7090,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R u65 Z443 65),Z3829,Z7667,(R u65 Z443 65)⟩,⟨Z1348,Z5261,Z1348,Z1348⟩,⟨(R u48 Z2048 48),Z6764,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2817 119),(R (R Z7201 u10 10) u74 74),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z668,Z4758,Z668,Z668⟩,⟨(R u89 Z1510 89),Z5744,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2229,Z6868,Z2229,Z2229⟩,⟨Z3061,(R (R Z7292 u10 10) u74 74),Z3061,Z3061⟩⟩,⟨⟨(R Z985 u81 81),Z4933,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6170 u10 10) u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2349 48),(R Z6969 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,Z7428,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3651,Z7577,(R u65 Z237 65)⟩,⟨(R u119 Z1184 119),Z5122,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1930,Z6610,Z1930,Z1930⟩,⟨Z2672,Z7132,Z2672,Z2672⟩⟩,⟨⟨Z542,Z3861,Z7743,Z542⟩,⟨(R u89 Z1397 89),Z5292,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6791,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2852,(R (R Z7220 u10 10) u74 74),Z2852,Z2852⟩⟩,⟨⟨Z724,Z4790,Z724,Z724⟩,⟨(R u96 Z1547 96),(R (R Z5962 u10 10) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z6902 u10 10) u70 70) u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3126 u57 57) u63 63),Z7317,(R (R Z3126 u57 57) u63 63),(R (R Z3126 u57 57) u63 63)⟩⟩,⟨⟨Z1022,Z4974,Z1022,Z1022⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6214 u10 10) u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2387 112),(R Z7001 u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3427,Z7460,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z309,Z3704,Z7612,Z309⟩,⟨(R u32 Z1212 32),Z5167,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1973 u70 70),(R Z6721 u70 70),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u113 Z2712 113),Z7152,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z586 u10 10),Z3881,Z7795,(R Z586 u10 10)⟩,⟨(R u32 Z1430 32),Z5379,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2162 u10 10),Z6812,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2965,(R (R Z7249 u10 10) u74 74),Z2965,Z2965⟩⟩,⟨⟨Z773,Z4853,Z773,Z773⟩,⟨(R u32 Z1580 32),(R Z6030 u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2300,(R Z6922 u70 70),Z2300,Z2300⟩,⟨Z3165,Z7362,Z3165,Z3165⟩⟩,⟨⟨Z1044,Z5004,Z1044,Z1044⟩,⟨Z1822,Z6310,Z1822,Z1822⟩,⟨(R u112 Z2434 112),(R Z7030 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,Z7498,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3500,Z7504,(R u65 Z28 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5015,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1830,Z6350,Z1830,Z1830⟩,⟨(R u48 Z2457 48),(R (R Z7040 u10 10) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3719,Z7621,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5184,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1978,(R Z6726 u70 70),Z1978,Z1978⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7165,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R Z612 u74 74),Z4072,Z7811,(R Z612 u74 74)⟩,⟨(R u96 Z1445 96),Z5401,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,Z6819,Z2170,Z2170⟩,⟨Z2984,(R (R Z7255 u10 10) u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4865,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),(R Z6046 u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2310,(R Z6932 u70 70),Z2310,Z2310⟩,⟨Z3181,Z7370,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,Z7532,(R u65 Z127 65)⟩,⟨Z1105,Z5064,Z1105,Z1105⟩,⟨Z1864,Z6438,Z1864,Z1864⟩,⟨(R u112 Z2485 112),Z7072,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z365,Z3773,Z7654,Z365⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5225,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2018,(R (R Z6751 u10 10) u74 74),Z2018,Z2018⟩,⟨Z2768,(R (R Z7188 u10 10) u74 74),Z2768,Z2768⟩⟩,⟨⟨Z652,Z4656,Z652,Z652⟩,⟨(R u89 Z1497 89),Z5564,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2208,Z6853,Z2208,Z2208⟩,⟨(R u127 Z3031 127),(R (R Z7273 u10 10) u74 74),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z941,Z4922,Z941,Z941⟩,⟨(R u96 Z1644 96),Z6118,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2338,(R Z6953 u70 70),Z2338,Z2338⟩,⟨(R u127 (R u119 Z3251 119) 127),Z7410,(R u127 (R u119 Z3251 119) 127),(R u127 (R u119 Z3251 119) 127)⟩⟩⟩,⟨⟨⟨Z185,Z3616,Z7551,Z185⟩,⟨Z1149,Z5091,Z1149,Z1149⟩,⟨Z1905,Z6542,Z1905,Z1905⟩,⟨Z2628,Z7100,Z2628,Z2628⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3847,Z7681,(R u89 (R u65 Z452 65) 89)⟩,⟨Z1369,Z5266,Z1369,Z1369⟩,⟨(R u112 Z2065 112),Z6772,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 (R u119 Z2822 119) 127),(R (R Z7207 u10 10) u74 74),(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z680,Z4769,Z680,Z680⟩,⟨(R u32 Z1520 32),Z5860,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2236,(R Z6887 u70 70),Z2236,Z2236⟩,⟨Z3086,Z7301,Z3086,Z3086⟩⟩,⟨⟨Z993,Z4944,Z993,Z993⟩,⟨(R u2 Z1730 2),(R (R Z6182 u10 10) u74 74),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2360 48),(R Z6976 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z7444,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3665,Z7594,(R u2 Z259 2)⟩,⟨(R u119 Z1190 119),Z5139,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1946,Z6641,Z1946,Z1946⟩,⟨(R Z2677 u114 114),Z7138,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z555,Z3868,Z7749,Z555⟩,⟨(R u89 Z1402 89),Z5318,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R Z2130 u121 121),Z6797,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2866,(R (R Z7226 u10 10) u74 74),Z2866,Z2866⟩⟩,⟨⟨Z739,Z4797,Z739,Z739⟩,⟨(R u96 Z1558 96),Z5978,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3134 127),Z7327,(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z1028,Z4983,Z1028,Z1028⟩,⟨Z1799,Z6246,Z1799,Z1799⟩,⟨(R u48 Z2403 48),(R Z7009 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3436,Z7478,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3506,Z7509,(R u2 (R u1 Z36 1) 2)⟩,⟨Z1077,Z5030,Z1077,Z1077⟩,⟨Z1845,Z6365,Z1845,Z1845⟩,⟨(R u48 Z2463 48),(R (R Z7045 u10 10) u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z341,Z3756,Z7626,Z341⟩,⟨(R u96 Z1242 96),Z5195,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1992,Z6732,Z1992,Z1992⟩,⟨Z2734,(R (R Z7173 u10 10) u74 74),Z2734,Z2734⟩⟩,⟨⟨(R Z617 u74 74),Z4148,Z7824,(R Z617 u74 74)⟩,⟨(R u96 Z1452 96),Z5422,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2184 u74 74),Z6823,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7259 u10 10) u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4878,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6062 u70 70),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2314,(R Z6937 u70 70),Z2314,Z2314⟩,⟨Z3190,Z7375,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z139,Z3540,Z7537,Z139⟩,⟨Z1121,Z5068,Z1121,Z1121⟩,⟨Z1868,Z6458,Z1868,Z1868⟩,⟨(R u113 Z2513 113),Z7081,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z379,Z3797,Z7659,Z379⟩,⟨(R (R Z1332 u10 10) u25 25),Z5239,(R (R Z1332 u10 10) u25 25),(R (R Z1332 u10 10) u25 25)⟩,⟨(R u119 Z2022 119),(R (R Z6756 u10 10) u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2775,(R (R Z7193 u10 10) u74 74),Z2775,Z2775⟩⟩,⟨⟨Z657,Z4737,Z657,Z657⟩,⟨Z1502,Z5712,Z1502,Z1502⟩,⟨Z2219,Z6857,Z2219,Z2219⟩,⟨(R u127 Z3044 127),(R (R Z7278 u10 10) u74 74),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4926,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z6138,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2342,(R Z6958 u70 70),Z2342,Z2342⟩,⟨(R (R u127 Z3260 127) u128 128),Z7416,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3620,Z7560,(R Z189 u66 66)⟩,⟨Z1165,Z5103,Z1165,Z1165⟩,⟨Z1918,Z6574,Z1918,Z1918⟩,⟨(R (R Z2649 u50 50) u51 51),Z7112,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z522,Z3854,Z7733,Z522⟩,⟨Z1380,Z5274,Z1380,Z1380⟩,⟨(R u112 Z2073 112),Z6778,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2829 119),(R (R Z7212 u10 10) u74 74),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z695,Z4775,Z695,Z695⟩,⟨(R u32 Z1530 32),(R (R Z5887 u10 10) u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2240,(R Z6892 u70 70),Z2240,Z2240⟩,⟨(R Z3099 u128 128),Z7308,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1005,Z4967,Z1005,Z1005⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6194 u10 10) u74 74),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2364 48),(R Z6981 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3388,Z7448,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z263,Z3675,Z7599,Z263⟩,⟨(R u119 Z1194 119),Z5143,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1953,Z6670,Z1953,Z1953⟩,⟨(R u49 Z2686 49),Z7143,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z559,Z3873,Z7769,Z559⟩,⟨Z1411,Z5342,Z1411,Z1411⟩,⟨(R Z2135 u121 121),Z6801,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R u119 Z2872 119),(R (R Z7231 u10 10) u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z747,Z4807,Z747,Z747⟩,⟨Z1570,Z5994,Z1570,Z1570⟩,⟨(R u112 Z2280 112),(R (R (R Z6912 u10 10) u70 70) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3141,Z7335,Z3141,Z3141⟩⟩,⟨⟨Z1035,Z4994,Z1035,Z1035⟩,⟨Z1813,Z6274,Z1813,Z1813⟩,⟨(R u48 Z2410 48),(R Z7016 u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3445,Z7488,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3515,Z7523,(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1091 u81 81),Z5044,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1851,Z6378,Z1851,Z1851⟩,⟨(R u112 Z2473 112),(R (R Z7050 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z349,Z3761,Z7643,Z349⟩,⟨(R u89 Z1281 89),Z5200,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u119 Z2006 119),Z6738,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2750,(R (R Z7178 u10 10) u74 74),Z2750,Z2750⟩⟩,⟨⟨Z628,Z4300,Z628,Z628⟩,⟨Z1463,Z5473,Z1463,Z1463⟩,⟨(R Z2188 u74 74),Z6840,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z2998 u114 114),(R (R Z7264 u10 10) u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u2 Z895 2),Z4904,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u32 Z1629 32),(R Z6077 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2327,(R Z6943 u70 70),Z2327,Z2327⟩,⟨Z3202,Z7399,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3578,Z7541,(R u2 Z154 2)⟩,⟨Z1128,Z5077,Z1128,Z1128⟩,⟨Z1873,Z6474,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z7087,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3813,Z7664,(R Z401 u70 70)⟩,⟨(R u89 Z1338 89),Z5258,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2039 48),(R (R Z6761 u10 10) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2782 u114 114),(R (R Z7197 u10 10) u74 74),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z665,Z4752,Z665,Z665⟩,⟨Z1507,Z5733,Z1507,Z1507⟩,⟨Z2226,Z6864,Z2226,Z2226⟩,⟨Z3054,(R (R Z7285 u10 10) u74 74),Z3054,Z3054⟩⟩,⟨⟨Z971,Z4930,Z971,Z971⟩,⟨(R u96 Z1655 96),Z6158,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2346,(R Z6965 u70 70),Z2346,Z2346⟩,⟨Z3320,Z7421,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3645,Z7572,(R u65 Z231 65)⟩,⟨(R u119 Z1178 119),Z5109,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1923,Z6582,Z1923,Z1923⟩,⟨Z2662,Z7128,Z2662,Z2662⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3858,Z7739,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1389 89),Z5288,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2084,Z6786,Z2084,Z2084⟩,⟨(R u127 (R u119 Z2833 119) 127),(R (R Z7217 u10 10) u74 74),(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩⟩,⟨⟨(R Z720 u74 74),Z4784,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1534 32),Z5951,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2249 48),(R Z6896 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3104 u128 128),Z7313,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1018,Z4971,Z1018,Z1018⟩,⟨Z1770,(R (R Z6206 u10 10) u74 74),Z1770,Z1770⟩,⟨(R u112 Z2378 112),(R Z6998 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3399,Z7454,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z267,Z3699,Z7607,Z267⟩,⟨(R u32 Z1206 32),Z5148,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1962,(R Z6715 u70 70),Z1962,Z1962⟩,⟨(R u49 Z2699 49),Z7149,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z563,Z3877,Z7781,Z563⟩,⟨(R u32 Z1419 32),Z5375,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2158 u10 10),Z6809,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2958,(R (R Z7236 u10 10) u74 74),Z2958,Z2958⟩⟩,⟨⟨Z768,Z4820,Z768,Z768⟩,⟨(R u32 Z1575 32),Z6018,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),(R Z6918 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3156 u121 121),Z7354,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1040,Z4999,Z1040,Z1040⟩,⟨Z1818,Z6293,Z1818,Z1818⟩,⟨(R u112 Z2431 112),(R Z7024 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,Z7493,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3524,Z7528,(R u65 Z117 65)⟩,⟨Z1099,Z5060,Z1099,Z1099⟩,⟨Z1856,Z6418,Z1856,Z1856⟩,⟨(R u112 Z2478 112),Z7054,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z353,Z3765,Z7650,Z353⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5208,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2014,Z6746,Z2014,Z2014⟩,⟨(R Z2757 u50 50),(R (R Z7182 u10 10) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4500,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1480,Z5548,Z1480,Z1480⟩,⟨Z2201,Z6848,Z2201,Z2201⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R Z7269 u10 10) u74 74),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4913,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1636 32),(R (R Z6102 u10 10) u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,(R Z6947 u70 70),Z2333,Z2333⟩,⟨(R Z3208 u128 128),Z7404,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3595,Z7546,Z158⟩,⟨Z1143,Z5082,Z1143,Z1143⟩,⟨(R (R Z1896 u5 5) u33 33),Z6533,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7092,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3830,Z7668,(R u89 (R u65 Z446 65) 89)⟩,⟨Z1351,Z5262,Z1351,Z1351⟩,⟨(R u48 Z2050 48),Z6765,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 (R u119 Z2818 119) 127),(R (R Z7202 u10 10) u74 74),(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨Z669,Z4760,Z669,Z669⟩,⟨(R u89 Z1511 89),Z5745,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2230,Z6873,Z2230,Z2230⟩,⟨Z3075,Z7293,Z3075,Z3075⟩⟩,⟨⟨(R Z986 u81 81),Z4934,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6171 u10 10) u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2350 48),(R Z6970 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z7429,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3654,Z7588,(R u65 Z238 65)⟩,⟨Z1185,Z5127,Z1185,Z1185⟩,⟨Z1931,Z6618,Z1931,Z1931⟩,⟨Z2673,Z7134,Z2673,Z2673⟩⟩,⟨⟨Z544,Z3862,Z7745,Z544⟩,⟨(R u89 Z1398 89),Z5298,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6792,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2853,(R (R Z7221 u10 10) u74 74),Z2853,Z2853⟩⟩,⟨⟨Z735,Z4791,Z735,Z735⟩,⟨(R u96 Z1548 96),Z5966,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z6903 u10 10) u70 70) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3127 u57 57) u63 63),Z7318,(R (R Z3127 u57 57) u63 63),(R (R Z3127 u57 57) u63 63)⟩⟩,⟨⟨Z1023,Z4976,Z1023,Z1023⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6222 u10 10) u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2388 112),(R Z7002 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3428,Z7469,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z310,Z3706,Z7613,Z310⟩,⟨(R u32 Z1215 32),Z5172,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1974 u70 70),(R Z6722 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u113 Z2713 113),Z7156,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z588 u10 10),Z4028,Z7796,(R Z588 u10 10)⟩,⟨(R u32 Z1431 32),Z5380,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,Z6813,Z2164,Z2164⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7250 u10 10) u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z774,Z4854,Z774,Z774⟩,⟨(R u96 Z1599 96),(R (R (R Z6034 u10 10) u70 70) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2302,(R Z6923 u70 70),Z2302,Z2302⟩,⟨Z3166,Z7364,Z3166,Z3166⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5006,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1824,Z6313,Z1824,Z1824⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7036 u70 70),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3460,Z7499,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37007 ok37007)
