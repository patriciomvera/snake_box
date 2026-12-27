import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371765739143089799212) (lf 57349) (lf 57349)) (node (lf 12550856885) (lf 891790798793261070) (lf 12550856885) (lf 12550856885)) (lf 14564384921) (lf 3424553)) (node (node (lf 112711552835723) (lf 9372026965513663807564) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107765) (lf 115462277578826) (lf 8389107765) (lf 8389107765)) (lf 958501) (lf 3506553)) (node (node (lf 963870386419859607) (lf 1157555955648282638) (lf 963870386419859607) (lf 963870386419859607)) (lf 113263121064130) (lf 139104664330421) (lf 9371864802941729341456)) (node (node (lf 2751766533) (lf 1157562556476244038) (lf 2751766533) (lf 2751766533)) (lf 7583965261) (lf 69827243729007) (lf 8855355975473992138780))) (node (node (node (lf 1543577607) (lf 8043618181331607306286) (lf 1543577607) (lf 1543577607)) (node (lf 65424767508503) (lf 135249997512726) (lf 65424767508503) (lf 65424767508503)) (lf 138003407855819) (lf 3522881)) (node (node (lf 96216999387275) (lf 9372081028500401651824) (lf 96216999387275) (lf 96216999387275)) (node (lf 8523341883) (lf 137454926381166) (lf 8523341883) (lf 8523341883)) (lf 68727060930637) (lf 878288799225069596)) (node (node (lf 85232590831888008332066826) (lf 891801247240732698) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1663051) (lf 140204310192311) (lf 9371864807339775852568)) (node (node (lf 1384489) (lf 1157560360539963508) (lf 1384489) (lf 1384489)) (lf 1522263958689046546) (lf 2105593) (lf 7895981169550786134046))) (node (node (node (lf 110512261177481) (lf 8043618185729653817398) (lf 110512261177481) (lf 110512261177481)) (node (lf 135801968320663) (lf 9002902905366661087258) (lf 135801968320663) (lf 135801968320663)) (lf 6241755165) (lf 3293523)) (node (node (lf 79724190736521) (lf 1157559253780561928) (lf 79724190736521) (lf 79724190736521)) (node (lf 516145) (lf 909835983628353606) (lf 516145) (lf 516145)) (lf 140203773255855) (lf 1144026468625399884)) (node (node (lf 10478164998020239958042) (lf 17248337958) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 42336231399437) (lf 69827377979483) (lf 8043492070646436053020)) (node (node (lf 103365905588388) (lf 135249057988616) (lf 103365905588388) (lf 103365905588388)) (lf 14295916741) (lf 3244301) (lf 8855274911780210950174))) (node (node (node (lf 13624254603) (lf 8855419042361449857082) (lf 13624254603) (lf 13624254603)) (node (lf 16711622837) (lf 134151559610406) (lf 16711622837) (lf 16711622837)) (lf 1056857) (lf 3211631)) (node (node (lf 14228553880) (lf 1107974028415385612) (lf 14228553880) (lf 14228553880)) (lf 9445588753034933305504) (lf 16577880275) (lf 6862900443329807499280)) (node (node (lf 7010483411371519295630) (lf 17248977012) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 61028197556239) (lf 9372081034555501002938) (lf 8043591149838238384156)) (node (node (lf 3288719377) (lf 134149814779916) (lf 3288719377) (lf 3288719377)) (lf 135804116066455) (lf 3424537) (lf 9150566932148176764958)))) (node (node (node (node (lf 155655) (lf 8043699245025388494892) (lf 155655) (lf 155655)) (node (lf 16241868982) (lf 1071934784022609934) (lf 16241868982) (lf 16241868982)) (lf 16711885001) (lf 3359023)) (node (node (lf 112711552966797) (lf 9372026966613175435342) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107381) (lf 135253487173706) (lf 12685107381) (lf 12685107381)) (lf 16174882985) (lf 3391869)) (node (node (lf 84628054252200188107210760) (lf 1125988427059118094) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 40136939708425) (lf 1135041812513849524) (lf 5829873772398985314328)) (node (node (lf 12081004709) (lf 1157559258209747018) (lf 12081004709) (lf 12081004709)) (lf 7583965201) (lf 115457138711704186097745982) (lf 8043744272225569259548))) (node (node (node (lf 2617368583) (lf 8855364992568851546158) (lf 2617368583) (lf 2617368583)) (node (lf 12416639143) (lf 8781532967083465801750) (lf 12416639143) (lf 12416639143)) (lf 137453652033738) (lf 3260743)) (node (node (lf 927837190414786698) (lf 137449759055994) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8523341855) (lf 7453376426261984362564) (lf 8523341855) (lf 8523341855)) (lf 1957999) (lf 981891931620196380)) (node (node (lf 102814874558603) (lf 141297579819034) (lf 102814874558603) (lf 102814874558603)) (lf 1486237360290619402) (lf 1144050661371592886) (lf 9372080980121890029592)) (node (node (lf 11342766245) (lf 76974940848136) (lf 11342766245) (lf 11342766245)) (lf 8929206034056162730178) (lf 3227907) (lf 8043564129339985739806))) (node (node (node (lf 109962438246537) (lf 8043744286519220420662) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639543) (lf 1125984577426128922) (lf 8120639543) (lf 8120639543)) (lf 8523604059) (lf 3473749)) (node (node (lf 7674638256168252850312) (lf 1157509776025010188) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564849) (lf 1071967769371443274) (lf 1564849) (lf 1564849)) (lf 1144046262788145326) (lf 5756068777307456864272)) (node (node (lf 12684861595) (lf 13154656324) (lf 12684861595) (lf 12684861595)) (lf 100344237589254090412032012) (lf 1702429936633724986) (lf 9371657643955939688476)) (node (node (lf 61026049777679) (lf 7748542312855034740744) (lf 61026049777679) (lf 61026049777679)) (lf 1761367) (lf 3293455) (lf 8043681222930297585694))) (node (node (node (lf 909811796654784651) (lf 9298239979323086733370) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 67624193450011) (lf 13154222148) (lf 67624193450011) (lf 67624193450011)) (lf 2105561) (lf 3441009)) (node (node (lf 17044108140551) (lf 10805690382) (lf 17044108140551) (lf 17044108140551)) (lf 1728707) (lf 1990867) (lf 6420241635954756255760)) (node (node (lf 855771900802154638) (lf 1157533969039278148) (lf 855771900802154638) (lf 855771900802154638)) (lf 114912858267791) (lf 2072701) (lf 7379535384781250838556)) (node (node (lf 3288670225) (lf 1125976880844734476) (lf 3288670225) (lf 3288670225)) (lf 1108004270018969750) (lf 3244315) (lf 9372080983420424912926)))) (node (node (node (node (lf 1589386) (lf 9371864818334892130348) (lf 1589386) (lf 1589386)) (node (lf 16443187381) (lf 693636813235109910) (lf 16443187381) (lf 16443187381)) (lf 67626206978075) (lf 3359031)) (node (node (lf 918828892453707914) (lf 9372026969911710318676) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685058221) (lf 134154512400466) (lf 12685058221) (lf 12685058221)) (lf 16107765928) (lf 3506557)) (node (node (lf 1269787) (lf 88520753250326) (lf 1269787) (lf 1269787)) (lf 110514274869385) (lf 69826975031351) (lf 8043483061248158040088)) (node (node (lf 1324083581899038726) (lf 1108000967859552338) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 14027432137) (lf 1153061708850118846) (lf 9371927859933582409756))) (node (node (node (lf 4765048839) (lf 9372026949020989390894) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669479) (lf 7231862351899992031258) (lf 135802102669479) (lf 135802102669479)) (lf 1126020317460381850) (lf 3244363)) (node (node (lf 44531361898509) (lf 1157507576733286408) (lf 44531361898509) (lf 44531361898509)) (node (lf 17114325179) (lf 7748542345840383574084) (lf 17114325179) (lf 17114325179)) (lf 69826438094895) (lf 927848737702264884)) (node (node (lf 981871590655615114) (lf 17248321572) (lf 981871590655615114) (lf 981871590655615114)) (lf 120410282221707) (lf 66528440393785) (lf 6641539521041959993372)) (node (node (lf 97318121808009) (lf 82472499068936) (lf 97318121808009) (lf 97318121808009)) (lf 1744981) (lf 3318163) (lf 8043600158137004769310))) (node (node (node (lf 1006739467) (lf 9372080996614564446262) (lf 1006739467) (lf 1006739467)) (node (lf 8120639529) (lf 107763145932836) (lf 8120639529) (lf 8120639529)) (lf 8523604047) (lf 3318163)) (node (node (lf 5570256915) (lf 882794047046451212) (lf 5570256915) (lf 5570256915)) (lf 1548465) (lf 13577380161132323012656) (lf 5829873768000938803216)) (node (node (lf 34636696870935) (lf 13557309514) (lf 34636696870935) (lf 34636696870935)) (lf 112713566560397) (lf 140204578857179) (lf 7600833263271384809500)) (node (node (lf 105015105872015) (lf 82472767504396) (lf 105015105872015) (lf 105015105872015)) (lf 65426780905495) (lf 3457297) (lf 9298077834343338311710))) (node (node (node (lf 42334217707533) (lf 9372026963314640552008) (lf 42334217707533) (lf 42334217707533)) (node (lf 16845856923) (lf 137452107808836) (lf 16845856923) (lf 16845856923)) (lf 140751985574048) (lf 3539313)) (node (node (lf 47832447049751) (lf 891801246435426318) (lf 47832447049751) (lf 47832447049751)) (lf 116561655931074) (lf 68727597867061) (lf 9371720687753653223440)) (node (node (lf 270361) (lf 909835987185123398) (lf 270361) (lf 270361)) (lf 1071971074416656582) (lf 68727329366109) (lf 7896044218846057807900)) (node (node (lf 11879702697) (lf 9530343438) (lf 11879702697) (lf 11879702697)) (lf 8120901717) (lf 3473693) (lf 9371864816135868874792)))) (node (node (node (node (lf 2483134469) (lf 9298140892434703007788) (lf 2483134469) (lf 2483134469)) (node (lf 16443154597) (lf 115458787917846) (lf 16443154597) (lf 16443154597)) (lf 67626072694859) (lf 3408193)) (node (node (lf 43432789811215) (lf 9298239996915272777818) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091053) (lf 16509747308) (lf 16980091053) (lf 16980091053)) (lf 16040943819) (lf 3441023)) (node (node (lf 50029859659795) (lf 1157560354231730198) (lf 50029859659795) (lf 50029859659795)) (lf 13490512009) (lf 140204444672183) (lf 7527046284777389129752)) (node (node (lf 100067236446375) (lf 141304022384748) (lf 100067236446375) (lf 100067236446375)) (lf 14027399313) (lf 1056889) (lf 8043537107742221467678))) (node (node (node (lf 22541666230281) (lf 8855337974269622157364) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282290327) (lf 7453367395972985421850) (lf 12282290327) (lf 12282290327)) (lf 6241869853) (lf 3391821)) (node (node (lf 44533509398537) (lf 891801246032773128) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819226783) (lf 1098986069003436100) (lf 12819226783) (lf 12819226783)) (lf 140203907735759) (lf 1135014320695902262)) (node (node (lf 1286173) (lf 1157560355171254308) (lf 1286173) (lf 1286173)) (lf 8634058123378647646346) (lf 16712130805) (lf 7526983236581629083676)) (node (node (lf 1417261) (lf 115457848393736) (lf 1417261) (lf 1417261)) (lf 12544308438262711230532) (lf 3449251) (lf 7600896314765679738910))) (node (node (node (lf 5033287691) (lf 9371864826031473524794) (lf 5033287691) (lf 5033287691)) (node (lf 12416639129) (lf 137449960325156) (lf 12416639129) (lf 12416639129)) (lf 778321) (lf 3473761)) (node (node (lf 14295670941) (lf 945844441829752844) (lf 14295670941) (lf 14295670941)) (lf 2105529) (lf 16846332147) (lf 7895909104260166680592)) (node (node (lf 34636696838159) (lf 1319020) (lf 34636696838159) (lf 34636696838159)) (lf 114362968211596) (lf 138005018534075) (lf 6862972507520915324956)) (node (node (lf 1071953480082833550) (lf 108861046964236) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 119311441748119) (lf 3277079) (lf 9298086841542593069086))) (node (node (node (lf 95117487743115) (lf 9371900864724097204300) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094124077) (lf 130855172161606) (lf 4094124077) (lf 4094124077)) (lf 958573) (lf 3408249)) (node (node (lf 118209782161559) (lf 945844441963970574) (lf 118209782161559) (lf 118209782161559)) (lf 1468220762355195910) (lf 139104664576181) (lf 9371765723749927010320)) (node (node (lf 1319065) (lf 1157555959406379078) (lf 1319065) (lf 1319065)) (lf 1071970524325265550) (lf 114852675792889672121417788) (lf 9297996768450533867548)) (node (node (lf 11879686289) (lf 7453367389375915655182) (lf 11879686289) (lf 11879686289)) (lf 8120901657) (lf 3490079) (lf 7600842279266732589100))))) (node (node (node (node (node (lf 90117) (lf 7527109346167288709164) (lf 90117) (lf 90117)) (node (lf 12483739828) (lf 909805197302775822) (lf 12483739828) (lf 12483739828)) (lf 14564368585) (lf 3457321)) (node (node (lf 95118293082253) (lf 9372062994310682837068) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094009373) (lf 13556875338) (lf 4094009373) (lf 4094009373)) (lf 565285) (lf 3539321)) (node (node (lf 117659959230615) (lf 1098966829294845966) (lf 117659959230615) (lf 117659959230615)) (lf 117661167575234) (lf 1135043461982863572) (lf 8855364976076177129488)) (node (node (lf 99517413531813) (lf 945866983227408458) (lf 99517413531813) (lf 99517413531813)) (lf 5436448785) (lf 69826975227999) (lf 9298077833243826683932))) (node (node (node (lf 2617319431) (lf 9297996778346138517550) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 137449020801046) (lf 65424633159703) (lf 65424633159703)) (lf 120410684874907) (lf 3547567)) (node (node (lf 113810124955787) (lf 9372081032898448162936) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228309023) (lf 135256305746036) (lf 4228309023) (lf 4228309023)) (lf 68727060930605) (lf 878300893853155356)) (node (node (lf 85232590957989897410068490) (lf 909815645750247450) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 50033081294923) (lf 1144050661371822294) (lf 7896134288639582126104)) (node (node (lf 22542605918217) (lf 1157562559563251828) (lf 22542605918217) (lf 22542605918217)) (lf 1522266157712302098) (lf 2105585) (lf 8043555122140730982430))) (node (node (node (lf 110512261243017) (lf 9371864823832450269238) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076653869361651826838) (lf 9002920919765170602010) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369885) (lf 3342675)) (node (node (lf 97316510998665) (lf 1157560353292206088) (lf 97316510998665) (lf 97316510998665)) (node (lf 466993) (lf 945864780647383110) (lf 466993) (lf 466993)) (lf 1144046262788374734) (lf 981902379597906006)) (node (node (lf 85837127663781805736280076) (lf 1157532867514368038) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 59928551710733) (lf 69827377979451) (lf 8855148809891132719132)) (node (node (lf 103365905588364) (lf 137448081276936) (lf 103365905588364) (lf 103365905588364)) (lf 16443416787) (lf 3326221) (lf 9150422816960100646942))) (node (node (node (lf 10403045515) (lf 9150566947541339553850) (lf 10403045515) (lf 10403045515)) (node (lf 16711622825) (lf 108864805060676) (lf 16711622825) (lf 16711622825)) (lf 729121) (lf 3244399)) (node (node (lf 14228553884) (lf 1157560353560641548) (lf 14228553884) (lf 14228553884)) (lf 1614019) (lf 2023667) (lf 7526983229984559317008)) (node (node (lf 720663361889681550) (lf 17248993398) (lf 720663361889681550) (lf 720663361889681550)) (lf 61028197523471) (lf 9372081034554964132026) (lf 6863008536317934354460)) (node (node (lf 7583703087) (lf 137448349712396) (lf 7583703087) (lf 7583703087)) (lf 1108004270019068102) (lf 3473689) (lf 9298140884738121613342)))) (node (node (node (node (lf 155659) (lf 8855355984270085161004) (lf 155659) (lf 155659)) (node (lf 1387172460931514421) (lf 1098956382189486094) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 14564270233) (lf 3375413)) (node (node (lf 774704907479523466) (lf 9372081009808703979598) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12685107373) (lf 137452510462026) (lf 12685107373) (lf 12685107373)) (lf 16711753897) (lf 3416479)) (node (node (lf 10330573028833030774792) (lf 1157562552718147598) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 114912455614661) (lf 1135043461982617780) (lf 6346382606463792283672)) (node (node (lf 1368103) (lf 1107996569813041226) (lf 1368103) (lf 1368103)) (lf 14027448525) (lf 140204578889967) (lf 8855419025868775440412))) (node (node (node (lf 4764852231) (lf 9298086850338686091310) (lf 4764852231) (lf 4764852231)) (node (lf 12416639127) (lf 9076680872263355498518) (lf 12416639127) (lf 12416639127)) (lf 120410617757850) (lf 3293511)) (node (node (lf 927837191354318991) (lf 725156514947497992) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819325111) (lf 891820485607211076) (lf 12819325111) (lf 12819325111)) (lf 69826572574799) (lf 878304192522305566)) (node (node (lf 120407060603019) (lf 1157559254988521498) (lf 120407060603019) (lf 120407060603019)) (lf 120410416455883) (lf 1144050111280234678) (lf 6198817663272125448220)) (node (node (lf 11879653543) (lf 630578721870413832) (lf 11879653543) (lf 11879653543)) (lf 1089988771796639938) (lf 3260675) (lf 6862999530218191224862))) (node (node (node (lf 109962438312073) (lf 9371909859828724056118) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825639449) (lf 9076897047244492931098) (lf 3825639449) (lf 3825639449)) (lf 6376087583) (lf 3359063)) (node (node (lf 7674638256168252833928) (lf 738678858970333196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564833) (lf 1098989367538319434) (lf 1564833) (lf 1564833)) (lf 1974385) (lf 6346364587667236257808)) (node (node (lf 846764701413228684) (lf 17248583748) (lf 846764701413228684) (lf 846764701413228684)) (lf 100344827939109294114897932) (lf 140204713140459) (lf 6862945485923151052828)) (node (node (lf 11142328850567662002190) (lf 909801898767892488) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 65426781003847) (lf 3375377) (lf 7600977379558972555294))) (node (node (node (lf 1155085) (lf 9372026955618059157562) (lf 1155085) (lf 1155085)) (node (lf 11585104751533025091610) (lf 130855037943876) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1777825) (lf 3457393)) (node (node (lf 30238650343447) (lf 17248141326) (lf 30238650343447) (lf 30238650343447)) (lf 1613893) (lf 2007157) (lf 7527046280379342618640)) (node (node (lf 1318945) (lf 141300398391364) (lf 1318945) (lf 1318945)) (lf 131405532717255) (lf 68727732084845) (lf 7527109337371195686940)) (node (node (lf 7583703081) (lf 82472901722126) (lf 7583703081) (lf 7583703081)) (lf 1108003719927611542) (lf 3277083) (lf 7600842277067709333544)))) (node (node (node (node (lf 872488965) (lf 8855364991469339918380) (lf 872488965) (lf 872488965)) (node (lf 1548469) (lf 107762206408726) (lf 1548469) (lf 1548469)) (lf 52232909905947) (lf 3359035)) (node (node (lf 918828892453732493) (lf 9372081013107238862932) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058205) (lf 135254024044626) (lf 12685058205) (lf 12685058205)) (lf 16644636840) (lf 3539325)) (node (node (lf 32437673631771) (lf 141297311383574) (lf 32437673631771) (lf 32437673631771)) (lf 14027399367) (lf 1684415537855774774) (lf 6862900447727854010392)) (node (node (lf 1324087979945549830) (lf 141303619682412) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 16174948557) (lf 2105473) (lf 9372026939125384740892))) (node (node (node (lf 1122313) (lf 9372080992216517935150) (lf 1122313) (lf 1122313)) (node (lf 12819292327) (lf 107762474844186) (lf 12819292327) (lf 12819292327)) (lf 6241869909) (lf 3260747)) (node (node (lf 26939175854089) (lf 738678858701897736) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819292335) (lf 909834884116725828) (lf 12819292335) (lf 12819292335)) (lf 1648386740299874350) (lf 954870335466537012)) (node (node (lf 981886983952629915) (lf 1157532867380150308) (lf 981886983952629915) (lf 981886983952629915)) (lf 120410416439435) (lf 113643749955258445950812216) (lf 6715326497336932417564)) (node (node (lf 11342749833) (lf 107761266884616) (lf 11342749833) (lf 11342749833)) (lf 64327135158341) (lf 3326211) (lf 9371765731446508404766))) (node (node (node (lf 1812045835) (lf 8043681238323460374586) (lf 1812045835) (lf 1812045835)) (node (lf 8120639513) (lf 115459727441956) (lf 8120639513) (lf 8120639513)) (lf 6375989279) (lf 3375457)) (node (node (lf 12147990681) (lf 1157532865769537548) (lf 12147990681) (lf 12147990681)) (lf 1548449) (lf 13577380161132188794928) (lf 6420169578360718196752)) (node (node (lf 52228882915351) (lf 17248632906) (lf 52228882915351) (lf 52228882915351)) (lf 114362968260804) (lf 140204578791643) (lf 8043555121041219354652)) (node (node (lf 131403384938639) (lf 90169349013516) (lf 131403384938639) (lf 131403384938639)) (lf 103366625961301253300994070) (lf 3490065) (lf 9371864810638310735902))) (node (node (node (lf 42334217805837) (lf 8855365009061525962828) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126004373065261210) (lf 111063962566726) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1990891) (lf 3252619)) (node (node (lf 84023517546408279781031942) (lf 1157533965415399438) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 116561924366530) (lf 66528305913909) (lf 7527055287578597376016)) (node (node (lf 270353) (lf 1157536168196784198) (lf 270353) (lf 270353)) (lf 936862535504150670) (lf 68727329366077) (lf 8043618171436002656284)) (node (node (lf 11879702673) (lf 134149948997646) (lf 11879702673) (lf 11879702673)) (lf 5973385241) (lf 3490077) (lf 9372026945722454507560)))) (node (node (node (node (lf 4630618117) (lf 9371927868729675431980) (lf 4630618117) (lf 4630618117)) (node (lf 2007221) (lf 10067214358) (lf 2007221) (lf 2007221)) (lf 50033349713947) (lf 3440961)) (node (node (lf 43433863553039) (lf 9372026973210245202010) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341815) (lf 16778215532) (lf 4228341815) (lf 4228341815)) (lf 16846250187) (lf 3473791)) (node (node (lf 50029859659787) (lf 1125988427595989014) (lf 50029859659787) (lf 50029859659787)) (lf 13490495625) (lf 136905775308983) (lf 7600842268271616311320)) (node (node (lf 11678318759) (lf 1157560360137310318) (lf 11678318759) (lf 11678318759)) (lf 1728595) (lf 1056881) (lf 6862963501421172195358))) (node (node (node (lf 40133852274697) (lf 9371864822732938641460) (lf 40133852274697) (lf 40133852274697)) (node (lf 16577388711) (lf 7748515301152875118618) (lf 16577388711) (lf 16577388711)) (lf 8389369941) (lf 3195219)) (node (node (lf 82209907429036952849072140) (lf 909815644542287880) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325167) (lf 9224444001326417690692) (lf 17114325167) (lf 17114325167)) (lf 140203907735727) (lf 1144021519950659638)) (node (node (lf 33537051025421) (lf 1125990077601628196) (lf 33537051025421) (lf 33537051025421)) (lf 8634058124478159274122) (lf 16712130745) (lf 7600770212876601507868)) (node (node (lf 59926403915789) (lf 9127690248) (lf 59926403915789) (lf 59926403915789)) (lf 119311307530437) (lf 3482023) (lf 7822257243650597011486))) (node (node (node (lf 5033385995) (lf 8043708259921224646714) (lf 5033385995) (lf 5033385995)) (node (lf 16711622839) (lf 7453367401470543560740) (lf 16711622839) (lf 16711622839)) (lf 761945) (lf 3490145)) (node (node (lf 12080873624) (lf 1157540562351046668) (lf 12080873624) (lf 12080873624)) (lf 1450145) (lf 16443662547) (lf 8043483056850111528976)) (node (node (lf 52228882882575) (lf 2105452) (lf 52228882882575) (lf 52228882882575)) (lf 1695823) (lf 138004481663163) (lf 7527055294175667142684)) (node (node (lf 1071961176731410574) (lf 111060070252556) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 119311441649815) (lf 3326231) (lf 8043735266125826129950))) (node (node (node (lf 112709673787531) (lf 8855419052257054507084) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094124061) (lf 134153707094086) (lf 4094124061) (lf 4094124061)) (lf 892997) (lf 3424633)) (node (node (lf 118209782210711) (lf 1157540562485264398) (lf 118209782210711) (lf 118209782210711)) (lf 1468220762757849094) (lf 139104933028053) (lf 8043618164838932889616)) (node (node (lf 1319057) (lf 1107994370789785670) (lf 1319057) (lf 1319057)) (lf 5436465225) (lf 114852675792886373586534460) (lf 9371783744745506291740)) (node (node (lf 16174686381) (lf 882783599538503694) (lf 16174686381) (lf 16174686381)) (lf 14564384981) (lf 3211559) (lf 8855220876281263800364))))) (node (node (node (node (node (lf 155653) (lf 8043618180232095678508) (lf 155653) (lf 155653)) (node (lf 16241836212) (lf 9002920913168100835342) (lf 16241836212) (lf 16241836212)) (lf 16711885013) (lf 3506473)) (node (node (lf 112710479126669) (lf 9372081008709192351820) (lf 112710479126669) (lf 112710479126669)) (node (lf 8389107757) (lf 130855440597066) (lf 8389107757) (lf 8389107757)) (lf 16712081609) (lf 3219847)) (node (node (lf 117659959279767) (lf 1157559254183215118) (lf 117659959279767) (lf 117659959279767)) (lf 117661570228418) (lf 1135043461982863540) (lf 9372026932528314974224)) (node (node (lf 11544101029) (lf 1157555959674814538) (lf 11544101029) (lf 11544101029)) (lf 7583965257) (lf 115457138711704186634747966) (lf 9371864809538799108124))) (node (node (node (lf 4764803079) (lf 9371783754641110941742) (lf 4764803079) (lf 4764803079)) (node (lf 11437260579666835849238) (lf 7453367393773962166294) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 138003407855771) (lf 3211591)) (node (node (lf 783713206245908618) (lf 88520216551438) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228243487) (lf 137455329034356) (lf 4228243487) (lf 4228243487)) (lf 62129722466349) (lf 878301993364799516)) (node (node (lf 102815008792731) (lf 1157536165243994138) (lf 102815008792731) (lf 102815008792731)) (lf 1486230763086635018) (lf 1144050661371822262) (lf 8043744270026546003992)) (node (node (lf 10920724719606218145800) (lf 1126035157578367094) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1522266157846519826) (lf 3195139) (lf 6862972508620426952734))) (node (node (node (lf 92369178460297) (lf 9371873831031705026614) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825655861) (lf 9002956948562189631514) (lf 3825655861) (lf 3825655861)) (lf 6376087639) (lf 3391829)) (node (node (lf 114908697043081) (lf 1125988426656464904) (lf 114908697043081) (lf 114908697043081)) (node (lf 96718788214909369626001440) (lf 8781596043866528170054) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1144046262788374702) (lf 1144046259834699888)) (node (node (lf 10478164998020239958028) (lf 141298385125414) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 44535388872717) (lf 68727731871803) (lf 9150296715071022415900)) (node (node (lf 846773498580074636) (lf 7305793433487435923464) (lf 846773498580074636) (lf 846773498580074636)) (lf 16443416773) (lf 3211535) (lf 9297996769550045495326))) (node (node (node (lf 13624270987) (lf 9298140900131284402234) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 111063828348996) (lf 1531963) (lf 1531963)) (lf 106390194915959185433296928) (lf 3285391)) (node (node (lf 1237015) (lf 1157562552583929868) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 16846315731) (lf 7895918111459421437968)) (node (node (lf 855771900802187414) (lf 16778535034) (lf 855771900802187414) (lf 855771900802187414)) (lf 114912858300615) (lf 9298289549712696230074) (lf 8043600157037493141532)) (node (node (lf 3288702993) (lf 7453367388276404027404) (lf 3288702993) (lf 3288702993)) (lf 972895731106496662) (lf 3490073) (lf 9371927861033094037534)))) (node (node (node (node (lf 1161938600137375748) (lf 9150503889449974857772) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11363716799950966136868) (lf 1107963581578444814) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 16711884953) (lf 3391797)) (node (node (lf 918820095555379338) (lf 9298140914424935563348) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685107357) (lf 14093746258) (lf 12685107357) (lf 12685107357)) (lf 16644964552) (lf 3441021)) (node (node (lf 10268893321) (lf 10805755926) (lf 10268893321) (lf 10268893321)) (lf 119310502125765) (lf 2023543) (lf 6862891440528599253016)) (node (node (lf 10846928735012546469894) (lf 141301337915474) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 14027448521) (lf 1153061709118619838) (lf 9150566931048665137180))) (node (node (node (lf 2617434119) (lf 9371927869829187059758) (lf 2617434119) (lf 2617434119)) (node (lf 16577405111) (lf 7748524306153106620438) (lf 16577405111) (lf 16577405111)) (lf 137453652033690) (lf 3342663)) (node (node (lf 9346855575561) (lf 1157502079175065608) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325103) (lf 8781541999571487998020) (lf 12819325103) (lf 12819325103)) (lf 69826572574767) (lf 981891931754414110)) (node (node (lf 102815008776331) (lf 1107974029354909722) (lf 102815008776331) (lf 102815008776331)) (lf 129206509478091) (lf 2039929) (lf 6346391615862070296604)) (node (node (lf 12416524455) (lf 78074452492296) (lf 12416524455) (lf 12416524455)) (lf 1089990970819895490) (lf 3285391) (lf 8043591150937750011934))) (node (node (node (lf 900812294652559497) (lf 9372026953419035902006) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639541) (lf 9224470999834437779482) (lf 8120639541) (lf 8120639541)) (lf 8523604055) (lf 3424599)) (node (node (lf 1812127763) (lf 10805673996) (lf 1812127763) (lf 1812127763)) (node (lf 2105535) (lf 1126030756914511980) (lf 2105535) (lf 2105535)) (lf 13577380161132323242032) (lf 7526956208386795044880)) (node (node (lf 1302559) (lf 13288874054) (lf 1302559) (lf 1302559)) (lf 114912724082885) (lf 140204713140443) (lf 8043537106642709839900)) (node (node (lf 97318524477583) (lf 8781559980984648679432) (lf 97318524477583) (lf 97318524477583)) (lf 47834326425623) (lf 3408145) (lf 7896125284738862252062))) (node (node (node (lf 24740957921293) (lf 9372080998813587701818) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845873339) (lf 134153572876356) (lf 16845873339) (lf 16845873339)) (lf 2105553) (lf 3482023)) (node (node (lf 47830836387863) (lf 882794047180668942) (lf 47830836387863) (lf 47830836387863)) (lf 117111747322053) (lf 8389599349) (lf 7600833256674315042832)) (node (node (lf 270367) (lf 1157559257807093828) (lf 270367) (lf 270367)) (lf 113813078204559) (lf 68727732019293) (lf 7600896313666168111132)) (node (node (lf 7583703057) (lf 675618016679084046) (lf 7583703057) (lf 7583703057)) (lf 8120901719) (lf 3391773) (lf 9371765736944066543656)))) (node (node (node (node (lf 2483101701) (lf 9371873825534146887724) (lf 2483101701) (lf 2483101701)) (node (lf 16443220149) (lf 108861718052886) (lf 16443220149) (lf 16443220149)) (lf 52232909840411) (lf 3350935)) (node (node (lf 1171471) (lf 9372026971011221946454) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 15972810860) (lf 16980091061) (lf 16980091061)) (lf 136355549610152) (lf 3359103)) (node (node (lf 50029859676187) (lf 1098966829831716886) (lf 50029859676187) (lf 50029859676187)) (lf 114912455614601) (lf 136905775538391) (lf 7895918115857467949080)) (node (node (lf 1324087980348203014) (lf 141303753916524) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 14027432081) (lf 1056895) (lf 9372080982320913285148))) (node (node (node (lf 13745036271623) (lf 9371765743541136310324) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819292311) (lf 10335649818) (lf 12819292311) (lf 12819292311)) (lf 6241869901) (lf 3293515)) (node (node (lf 44531361898505) (lf 10805641224) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292319) (lf 9224281871739832057924) (lf 12819292319) (lf 12819292319)) (lf 140203907735787) (lf 1080971125033140276)) (node (node (lf 981886983818403978) (lf 1157533966891794468) (lf 981886983818403978) (lf 981886983818403978)) (lf 8634058124478226456770) (lf 13872528070710259286072) (lf 6862900449926877265948)) (node (node (lf 11879653513) (lf 108860778528776) (lf 11879653513) (lf 11879653513)) (lf 12544200349672429731908) (lf 3350935) (lf 7379535385880762466334))) (node (node (node (lf 5033271307) (lf 8855355991966666555450) (lf 5033271307) (lf 5033271307)) (node (lf 12416639157) (lf 11006738468) (lf 12416639157) (lf 12416639157)) (lf 8523603999) (lf 3408225)) (node (node (lf 14295474329) (lf 891801246301208588) (lf 14295474329) (lf 14295474329)) (lf 2105533) (lf 1153054011731607728) (lf 6862891436130552741904)) (node (node (lf 34636696870927) (lf 14094180434) (lf 34636696870927) (lf 34636696870927)) (lf 936861435992506508) (lf 140204578791611) (lf 9371720694350722990108)) (node (node (lf 855780697969049742) (lf 7453223273088327909388) (lf 855780697969049742) (lf 855780697969049742)) (lf 103367511432038939215151126) (lf 3522833) (lf 8043708244528061857822))) (node (node (node (lf 81000834017446539126980612) (lf 9298086866831360507980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1548349) (lf 115462009143366) (lf 1548349) (lf 1548349)) (lf 1925315) (lf 3277175)) (node (node (lf 100615985504407) (lf 909815644944941070) (lf 100615985504407) (lf 100615985504407)) (lf 1630279) (lf 68727329169461) (lf 7600842263873569800208)) (node (node (lf 1319071) (lf 945864784204152902) (lf 1319071) (lf 1319071)) (lf 1071971074416656526) (lf 68727329235005) (lf 8855274910680699322396)) (node (node (lf 16174686383) (lf 137448483930126) (lf 16174686383) (lf 16174686383)) (lf 8120901705) (lf 3359007) (lf 9372080988917983051816)))) (node (node (node (node (lf 4630814725) (lf 9372026947921477763116) (lf 4630814725) (lf 4630814725)) (node (lf 16443154597) (lf 130851950936086) (lf 16443154597) (lf 16443154597)) (lf 67626072694811) (lf 3473729)) (node (node (lf 43433863667727) (lf 9372081016405773746266) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341807) (lf 134156391448686) (lf 4228341807) (lf 4228341807)) (lf 137454927306954) (lf 3506559)) (node (node (lf 50031738740763) (lf 10805788698) (lf 50031738740763) (lf 50031738740763)) (lf 14027399305) (lf 140204310421719) (lf 9371765728147973521432)) (node (node (lf 12215189671) (lf 1126030759531855982) (lf 12215189671) (lf 12215189671)) (lf 1522266157846528083) (lf 2105599) (lf 7527046288075924013086))) (node (node (node (lf 92919001391241) (lf 9372026952319524274228) (lf 92919001391241) (lf 92919001391241)) (node (lf 16577388695) (lf 882790196608270362) (lf 16577388695) (lf 16577388695)) (lf 6241820701) (lf 3227987)) (node (node (lf 82209907429036952849072136) (lf 1157540562082611208) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516157) (lf 9224480030123436720196) (lf 516157) (lf 516157)) (lf 132507191861423) (lf 981891933633462330)) (node (node (lf 51129237069837) (lf 1157562554194542628) (lf 51129237069837) (lf 51129237069837)) (lf 1679437) (lf 9445854497302812229816) (lf 7822131141761518780444)) (node (node (lf 90673421238059478307602444) (lf 130851011411976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14564368595) (lf 3514795) (lf 7896044219945569435678))) (node (node (node (lf 9597722763) (lf 8043735281518988918842) (lf 9597722763) (lf 9597722763)) (node (lf 12416622761) (lf 107763280150566) (lf 12416622761) (lf 12416622761)) (lf 761937) (lf 3514795)) (node (node (lf 14228357272) (lf 141296640294924) (lf 14228357272) (lf 14228357272)) (lf 2105521) (lf 2007283) (lf 9371648630159615164432)) (node (node (lf 86441664369572614550798350) (lf 15973228654) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 61028197556295) (lf 9372081034555501134042) (lf 7600842270470639566876)) (node (node (lf 8781505959783715618958) (lf 9396125708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 135804116164807) (lf 3375385) (lf 8043744273325080887326))) (node (node (node (lf 95118293049483) (lf 9298140910026889052236) (lf 95118293049483) (lf 95118293049483)) (node (lf 8389107771) (lf 135253218738246) (lf 8389107771) (lf 8389107771)) (lf 892965) (lf 3449251)) (node (node (lf 100066162573463) (lf 88520216379406) (lf 100066162573463) (lf 100066162573463)) (lf 118211393167559) (lf 139104933028021) (lf 7600977371862391160848)) (node (node (lf 1351717) (lf 1157560357452955718) (lf 1351717) (lf 1351717)) (lf 7583965263) (lf 140754468946108) (lf 8043681221830785957916)) (node (node (lf 11879653521) (lf 8781532962685419290638) (lf 11879653521) (lf 11879653521)) (lf 14564384969) (lf 3309863) (lf 9297942734051098345516))))) (node (node (node (node (node (lf 90119) (lf 7600977387255553949740) (lf 90119) (lf 90119)) (node (lf 16241868980) (lf 945833994321805326) (lf 16241868980) (lf 16241868980)) (lf 14564368537) (lf 3391789)) (node (node (lf 112711552868493) (lf 9298239990318203011150) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107741) (lf 134153975529546) (lf 8389107741) (lf 8389107741)) (lf 16712081577) (lf 3244411)) (node (node (lf 10330573028833030774806) (lf 1107974028549603342) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1646665) (lf 1117027414004367540) (lf 9372080975723843518480)) (node (node (lf 12080971941) (lf 1098989370558283850) (lf 12080971941) (lf 12080971941)) (lf 5436416017) (lf 115457138711704186634616894) (lf 8043708243428550230044))) (node (node (node (lf 1543626759) (lf 8855355985369596788782) (lf 1543626759) (lf 1543626759)) (node (lf 11437512784544570728470) (lf 882787997585014806) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 138003407790235) (lf 3227975)) (node (node (lf 927828394321764490) (lf 17247862817) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8523341871) (lf 137455463252086) (lf 8523341871) (lf 8523341871)) (lf 68726792233005) (lf 878304192388087836)) (node (node (lf 120407194837147) (lf 945844442769276954) (lf 120407194837147) (lf 120407194837147)) (lf 1486237360156401674) (lf 1117028513516011702) (lf 9372026936926361485336)) (node (node (lf 10920724719606218129416) (lf 6051162634893771505672) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 120410953392339) (lf 3219847) (lf 7600842271570151194654))) (node (node (node (lf 109961364504713) (lf 9371900852629469298742) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825655833) (lf 1098962979259252762) (lf 3825655833) (lf 3825655833)) (lf 6376087631) (lf 3424597)) (node (node (lf 7674638256168252850316) (lf 1157507577001721868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564861) (lf 9224471024023693590598) (lf 1564861) (lf 1564861)) (lf 1080995317913600174) (lf 1144052856904466556)) (node (node (lf 10537361549) (lf 1125991177113255974) (lf 10537361549) (lf 10537361549)) (lf 59928551661581) (lf 69827243499579) (lf 9297870667660967264284)) (node (node (lf 1433647) (lf 891787500258377736) (lf 1433647) (lf 1433647)) (lf 1098997070630109380) (lf 3244303) (lf 9371783745845017919518))) (node (node (node (lf 13624369291) (lf 9371927876426256826426) (lf 13624369291) (lf 13624369291)) (node (lf 67624059232283) (lf 115461874925636) (lf 67624059232283) (lf 67624059232283)) (lf 1777873) (lf 3408241)) (node (node (lf 17044108140563) (lf 725164211931660302) (lf 17044108140563) (lf 17044108140563)) (lf 1663171) (lf 2056435) (lf 8043492064049366286352)) (node (node (lf 855771900802187406) (lf 17249026170) (lf 855771900802187406) (lf 855771900802187406)) (lf 131405666967751) (lf 9372076526007534436538) (lf 9371765730346996776988)) (node (node (lf 7583703085) (lf 9002893890470824935436) (lf 7583703085) (lf 7583703085)) (lf 1108004270019068054) (lf 3522841) (lf 9372026940224896368670)))) (node (node (node (node (lf 1597579) (lf 9298077842039919706156) (lf 1597579) (lf 1597579)) (node (lf 1515701) (lf 84672461881366) (lf 1515701) (lf 1515701)) (lf 1794139) (lf 3424565)) (node (node (lf 918828891648401546) (lf 9371927890719907987540) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16980091067) (lf 130855977467986) (lf 16980091067) (lf 16980091067)) (lf 16644964520) (lf 3473789)) (node (node (lf 7969822190145161576584) (lf 17248206870) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 13490512069) (lf 66528440148023) (lf 7526974227183351070744)) (node (node (lf 1324087980348211239) (lf 1157559258746617938) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 16174948559) (lf 1153061709118554302) (lf 9298140883638609985564))) (node (node (node (lf 4764917767) (lf 9298239972726016966702) (lf 4764917767) (lf 4764917767)) (node (lf 101717107859607) (lf 90170288537626) (lf 101717107859607) (lf 101717107859607)) (lf 137453651968154) (lf 3195211)) (node (node (lf 26939175854093) (lf 725157614459142152) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819325087) (lf 9224263857341322543172) (lf 12819325087) (lf 12819325087)) (lf 62129856700463) (lf 878300894926897196)) (node (node (lf 837756402579759242) (lf 11007172644) (lf 837756402579759242) (lf 837756402579759242)) (lf 129207314784459) (lf 66528440393817) (lf 6420178592157042720796)) (node (node (lf 11342766217) (lf 639585921125171208) (lf 11342766217) (lf 11342766217)) (lf 1089990970954113218) (lf 3293443) (lf 6863008537417445982238))) (node (node (node (lf 1138699) (lf 9372062982216054931510) (lf 1138699) (lf 1138699)) (node (lf 3825541145) (lf 91270471270436) (lf 3825541145) (lf 3825541145)) (lf 6376054815) (lf 3539287)) (node (node (lf 5570224147) (lf 17248124940) (lf 5570224147) (lf 5570224147)) (lf 1548473) (lf 111225898279995991998988336) (lf 7895891089861657165840)) (node (node (lf 17044242358287) (lf 17248600134) (lf 17044242358287) (lf 17044242358287)) (lf 114912724082829) (lf 139105067032763) (lf 7527046286976412385308)) (node (node (lf 131403519221927) (lf 9002956938666584981512) (lf 131403519221927) (lf 131403519221927)) (lf 65426781003799) (lf 3440913) (lf 8855355976573503766558))) (node (node (node (lf 42333143965709) (lf 9371864833728054919240) (lf 42333143965709) (lf 42333143965709)) (node (lf 16845889723) (lf 135253084520516) (lf 16845889723) (lf 16845889723)) (lf 1712289) (lf 3506545)) (node (node (lf 47832447000599) (lf 1157532865903755278) (lf 47832447000599) (lf 47832447000599)) (lf 112163609419970) (lf 68727597867093) (lf 7895981161854204739600)) (node (node (lf 270365) (lf 1157560357318737988) (lf 270365) (lf 270365)) (lf 131405532717199) (lf 68727732019261) (lf 7822257242551085383708)) (node (node (lf 11879702701) (lf 107761669537806) (lf 11879702701) (lf 11879702701)) (lf 5973401625) (lf 3440925) (lf 8043618178033072422952)))) (node (node (node (node (lf 4630585349) (lf 8855419034664868462636) (lf 4630585349) (lf 4630585349)) (node (lf 1482917) (lf 111060741341206) (lf 1482917) (lf 1482917)) (lf 67626341195803) (lf 3375425)) (node (node (lf 25840603766799) (lf 9372081014206750490710) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992669) (lf 16375513196) (lf 12684992669) (lf 12684992669)) (lf 16846282987) (lf 3383707)) (node (node (lf 50031738724379) (lf 1157559254720086038) (lf 50031738724379) (lf 50031738724379)) (lf 14564270279) (lf 140204444672215) (lf 8043492068447412797464)) (node (node (lf 100617059377319) (lf 137449758998636) (lf 100617059377319) (lf 100617059377319)) (lf 16174948553) (lf 1056893) (lf 6862945487022662680606))) (node (node (node (lf 13745036271621) (lf 8043618184630142189620) (lf 13745036271621) (lf 13745036271621)) (node (lf 16577454263) (lf 134150754304026) (lf 16577454263) (lf 16577454263)) (lf 8389369947) (lf 3342667)) (node (node (lf 44531361882121) (lf 1157532865501102088) (lf 44531361882121) (lf 44531361882121)) (node (lf 17114325175) (lf 9224317900536851087428) (lf 17114325175) (lf 17114325175)) (lf 132507192090799) (lf 1135014320561684532)) (node (node (lf 981886983952621706) (lf 141298250907684) (lf 981886983952621706) (lf 981886983952621706)) (lf 8634004080183119200394) (lf 13872528070710125068344) (lf 7379409283991684235292)) (node (node (lf 6789194545579406164104) (lf 111059801817096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12544308438262711230546) (lf 3416479) (lf 7527109338470707314718))) (node (node (node (lf 1812062219) (lf 9298077849736501100602) (lf 1812062219) (lf 1812062219)) (node (lf 12416639145) (lf 134151425392676) (lf 12416639145) (lf 12416639145)) (lf 778329) (lf 3440993)) (node (node (lf 14295670937) (lf 909815644810723340) (lf 14295670937) (lf 14295670937)) (lf 1515681) (lf 16577896691) (lf 7600761199080276983824)) (node (node (lf 52231030431771) (lf 17248698450) (lf 52231030431771) (lf 52231030431771)) (lf 114362968260748) (lf 140204578660539) (lf 6715398554930970476572)) (node (node (lf 1071961176731410598) (lf 107761535320076) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 119311441748167) (lf 3211543) (lf 8855364983772758523934))) (node (node (node (lf 86321394720907) (lf 8043735291414593568844) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094124085) (lf 13288439878) (lf 4094124085) (lf 4094124085)) (lf 16242262210) (lf 3375481)) (node (node (lf 118208171548823) (lf 1157536164438687758) (lf 118208171548823) (lf 118208171548823)) (lf 1468216364308684806) (lf 139104664576213) (lf 8855247882485865283600)) (node (node (lf 1319069) (lf 141300532609094) (lf 1319069) (lf 1319069)) (lf 1071971074416623758) (lf 114852675792889672658288700) (lf 9150422815860589019164)) (node (node (lf 11879686313) (lf 7305793436785970806798) (lf 11879686313) (lf 11879686313)) (lf 5973286937) (lf 3408159) (lf 7527055302971760164908)))) (node (node (node (node (lf 1006706695) (lf 9372080991117006307372) (lf 1006706695) (lf 1006706695)) (node (lf 1499191) (lf 134150485868566) (lf 1499191) (lf 1499191)) (lf 67626072629275) (lf 3506497)) (node (node (lf 81605370723245044522893318) (lf 9372063014101892137072) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4228341791) (lf 135255903092846) (lf 4228341791) (lf 4228341791)) (lf 8389533805) (lf 3539327)) (node (node (lf 85231410240267290920763402) (lf 17248239642) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 7969930299079227113608) (lf 135805995245751) (lf 8043618169236979400728)) (node (node (lf 12215238823) (lf 1157562559160598638) (lf 12215238823) (lf 12215238823)) (lf 12470404365078758055954) (lf 2105597) (lf 7600833264370896437278))) (node (node (node (lf 110511187435657) (lf 9372080995515052818484) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015642742935) (lf 9224254827052323602458) (lf 105015642742935) (lf 105015642742935)) (lf 8389369933) (lf 3277139)) (node (node (lf 82209907429036952849055752) (lf 141296371859464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 516153) (lf 7748542346939895201862) (lf 516153) (lf 516153)) (lf 140203773485231) (lf 1135014320964337722)) (node (node (lf 10478020867438799962124) (lf 11141390374) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 59928551710789) (lf 2056315) (lf 7895918118056491204636)) (node (node (lf 846773498580074636) (lf 134149546344456) (lf 846773498580074636) (lf 846773498580074636)) (lf 134704470319301) (lf 3547567) (lf 8043618172535514284062))) (node (node (node (lf 10403029131) (lf 8043744288718243676218) (lf 10403029131) (lf 10403029131)) (node (lf 12416622745) (lf 11140956198) (lf 12416622745) (lf 12416622745)) (lf 729169) (lf 3539297)) (node (node (lf 116560313417880) (lf 1157559254048997388) (lf 116560313417880) (lf 116560313417880)) (lf 2105505) (lf 16846348531) (lf 6346391609265000529936)) (node (node (lf 86441664369572614550765582) (lf 17248927854) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 43435743043599) (lf 9372081034555501134010) (lf 8043564128240474112028)) (node (node (lf 1071961176664227982) (lf 130851279847436) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 118211661586583) (lf 3408153) (lf 8855419026968287068190))) (node (node (node (lf 112710479093899) (lf 9371927886321861476428) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094074909) (lf 137452242026566) (lf 4094074909) (lf 4094074909)) (lf 958533) (lf 3473785)) (node (node (lf 117658348617879) (lf 141296774512654) (lf 117658348617879) (lf 117658348617879)) (lf 963883583378350274) (lf 136905641074869) (lf 7896125277042280857616)) (node (node (lf 24741763391493) (lf 1126008769299300422) (lf 24741763391493) (lf 24741763391493)) (lf 5436465169) (lf 140754468896956) (lf 7600977378459460927516)) (node (node (lf 16174686377) (lf 9002893891570336563214) (lf 16174686377) (lf 16174686377)) (lf 16711885015) (lf 3326247) (lf 9371729710346070769708))))))
set_option maxRecDepth 524288 in
private def p17923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16742d1884d0102210c1c0859f10a2128421f86bb0b260b7c16e871d00d60d2c31c85b70cce134c0f686f915b6032238ec59d0102210c044803308da0b7c16e871c8ecf16740408843011200cc23682df05ba1d9c38ec0cb0e3a1be23b3c089006611a4236831f0ece16742d1884d0b3e2144040884309420224019846d05be0b7402f805d16ea24a406488ff0f661be40a780991226211417e810481030204400899308da211c176883506b1211e2ce85a10b3e11a4285850309ae136c4ca898d108e25ac187897707c60f2c42548478906087449b483588da0bb41a980610ecd20062ce85a1109e167c42886bb08da13bc42382ed100102062ce86bb08da0204400c35306b21fb603080108ecf167435d8010810316742cf885101021684427859305d60bb442384ef07e210ec29b86790b6e19141dc471d8b3a168c426859f10a2128416e82d511ba01c40e18800899b019c00840898b3a168c426859f10a211b426684a309422004421808117122e4c1ac806b010e022437c876702e607b422182870e3a17342db85ed028902062ce85a3109a167c42884a11086128c40085a1109e1aec16e82d504a209343f68835030607140408010971316742d0884f108e0fc42cf885109de168c42684cd0942210c25188010b260b7416a85370cf616e42e78b911712230437c81ed0a161c745c281c4972316742d0884f108e0fc42cf885109de164c29b867b0b72173c2d1884d099a128442184a3100211b45cb871d06360d6238ec06b010e1be40b98b90899b16742d0884f0b4621342cf88510b2622fc18c831b172e133433485b90cf62e5438e884709de2e2e1f885368e3b16742d0884f117e2e5418c831b0b4621345cb84cd0cd216e4300896b17160fe438e80430fda120c0d34b9584a2094c3f680430e392e2e45f8319063616742d1884d172e133433485b90cf6178445385a1109e167c42885930a6e14d42788b95106a04245c544cd8b3a168c426859308da134c266838106fa0e242548843108a1be41ac80c106ed2e5e0f581ed0fda010437c4b9581ca14342ce8469063225dc1f483d110952e4e2ce85a3109a167c42882ed1086128418d88be97230e2405f4b8f83da0e242694b8d8d161a225c5c0d70e392e2623682df05ba021c0654b4789de0fc421d8537076e2d1c33c4b8789b62bda2f3c5bf0bcd2e160c1848e9707110c0a24b8189ce09c4104499f80b20c924c0c98106ba267a56fc4dd15bd2dfe1d2863f801a18fc33285aa96bf09c409745ff8b4616842ce8b5f098516d62ff85b505f12df61ef830496f7018c0084b7988320e8a5bbc12b029504b6157812d02cd0c16172830496cf0e445b34b578b3a2d5a5bac2cd02cd2dce0948010969f11945a7865696e311942c386950ca52dbe2db860d04192db60bb847096d7136423b4b6983de070a5b3c2ed063d2d9602f8010861b189417c42f385c60e3418684710656100c17948d191a2234c1704b638c320b125b0c39108e12d7e2398522861b0e341868470801f003c033830306e52d7617182f0968b2d141624b5b85c60bca186c30d06e52d66172801096af0dcc1bb849909892d56271820696a7017c0454b518b7e197a5a7c535169b16e433d4b4b88ca17b434586549693067c0db4b478d16191232dc5bd0cb611925a2c6170d2b1a5c34a45d78d0a175a0b1c17502c517a633985e896870fc41dc4b4188ee13641e34b3f8272036a59ec26f0466139c1044b3b830606fa49ec2ed078d24ee49d893d05c12ce60bc8b2708d20b8259bc18303812cd60a2820d0bde19f43074b3389be11da0b0c17502c12cc649f894105c12cbe24d8476965b11e45434b2b81b62cac0714b1785c62c5a2d6c2650b592cae2038b269653085c06d4b2782f2043a31ec2e308ed18c6318863c964b2b4c1d24b2389ce2c82309c6970c252c8624b8476963f0b8c00842ff85ca0bfa58ec58b092e130a58dc68b0bd92c662cd84d1058a19ac336861c962f0f041d645ad800a000c09185eb0b5a18cc1944b158d16199a343c6730d0d2c4e271847696231a5c3254b0f843a06222ecc6650bb118ae2d1859f0b3a222c25688868b63194431545af801a16c42d74ae395c60bda586c5ff05f616d62da862c8b8b1a142e24b0b8062168c2d0848d091e0c1c0d082f703222c2631586510bf9169e31285a70c5e0ca2583c3a5160b2b4c17d4b03892e168c2ce84c296030f2c17d8ad115a71894342863a8c6319cc318494b8b3e1674569894b09ce15724a5c94b08560b9c5698aff89ce11da57ec2e706a20bca57dc93108fa256a320c6510c812be6332863e93430c3c246499b805207240ca496f93420ecc4b7494b89ca252a4bec99b06ba25f257bc5a10b3e0f0c2814af5864e2bce006863115e319cc2d44adf8b42167c10c85049297252c4ad47fd8b46167c56f87fc8c6b194431a4aef867e0c9a576c05b0651252e4a58aeb88f22582574c35d15cf0ca4572c2fb15c72b5c317494b8b42167c28183bf08f6252a570c2ed06a52b7e2d1859f094a129c41747fd8ffa12843fd4ad395be2b4c4b04adf88e616842cf8add8436141256dc05d00212b662d185a105ba0b6423d847d12661234247831b036d2b5e342862495ab11d423983df075d226625284a711312b4e23c895a8bf71a142fd4ad181a20e92567c0310329) (ReplayFast.packedGroup 6 0x2be2d1859d08d20b6416081e9015e1fcc0af80430fce03dc59340b38b3a168c2d0889f10020fd443883ed112a115c2ef85750e4e093430c85f70b3e2284143816f01aa164c46380f701f21f9c04082a3058a057c0f480b30fe6010c45648018b3a168c2d0889f049a167c45084f1100115d6126816f07f2041a06ac59f0b3a168c45085a1113e01ac06a872702e20fe412988110aea212a3c2c171088619ea2bac59d0b461b14008859f0b3a168c45085a1113e15d441e84f100fa01fc40e8083050a1e12408c5a30b3a035439388590fce03b444a80e50b3e22842d0889f0aea20f427888310d8a11a43b383e709d2004459f879300fa01fc40e8af70f0a020a3b3c5a10b3a08ec27185248aeb16742d085a3113e035439382530d8a086c008805f00c21d9c2ba88908ecf167c2ce85a31142168444f859309de2d1c49589890736106c215889a8aeb16842d18831091a05642ba830f0b3a11b416e82df0d8a086c008805d01921c1443c88590fce227c06a872704a60fe40b8806b0b3e22842c9846901b20f1c3c982870cf617b42db85df020e03b444a82fd074e222444d837f0ecd15d62ce85a308da0b7416f86c50436004402e80c90e0a018443c88590fce168444f80d50e4e0fe40b8806b0b3e22842c9857506e62224229809908ca241432a84ef0b6e204444846038cda180a306c1710c1921e62cf859d0b462284221843b0f26036444845038b42167c1df84db0a0521be33e85e090b3181c427c59d0b461b14008484b8f26110c33d868b020d186e30d82c48c0f0b7c02e8606906316742d186c50022168c2ce82df05ba0b3402e805f109607545ba88310fce025c382807b00f22136041828112b5212e2cf859d0b46228416a82cd00ba017c030894b04e610bc485886b0a8a226a423c5a30b3a11b45ab84c8908b05c408580bf1087178433e85ce9077224406c883c906b107c44d481181b217b433d87928aeb16742d1846d05ba0b7c064870508d20dfc1c38383111221c4041837306a20c7a06ac5a30b3a1b14008805d00be018406a87930fe20a142ba47f18b3e16742d188a10b42227c27784f11122035c41e47d38d2e18422bac59d0b460b7c5ba87e71256045444d894b085d03562cf859d0b4622842d0889f01aa15d403f807d1122020c40e84ef0f0b129c4c9476782de04542258b4b02851c8632e85e48e03019400846c181f22c9a33dc287028919a62f0867d0cad16ee2dd85d08c1b042c34581448c0f017c5ba45d58366061a2e6c5cd12d50e162d185a109190a062d1859f0b3a0a041c288a0850b16842cf82848b9b120c49b45bf81961c122bac5a10b3e0354069850a89a716842cf859d1146143c44b443f88ca14dc5a68656870b129440f42818b461674140434b8b46168424a42818942129c40e40918b4616842368469063e1232041c5a30b3a22042cf8885093e020c49b859d0d820244241896b02b70c6c17741598b4616840d7848e812304e4041859d0d820b7c0ad8159047200441a5806100be0174048843f16ea266407e84e701a608120acc1390b3a1b0456d815882b722fc04189370b3a0b7416c828082b3168c2ce888108da0b7416f80c90e0207b42c9838909a619ac2dd86590c3a19a42dc867b11fe229c2d088830b3e221416c82d5059a244c59c81690e421f4c1fc825302b6056429b84650aea0b12142c4dd15b90a060db894503461fc20dec5bf0ba904e616e80830b3a167c44285a311020b540e288110946256a041c7b3027201ac0be859d0b42220c2cf88850b4622042c9808310de0fd41c281bd1022060c41d84f10502093429b8b6f0cf106f60f384a3050a06f42698b150c0d020e09c806b02fa16742cf88850b462204041803300821c040b981ed071202fc2e685b70c0e183441d81831022128c14281bc8c1b167404180430e42010438085a11106167c44284f10ecd020e09c859d0b42220c2cf8885010613c4277883b10f2060c06c809188da0b7c16e8093012201740644083827201ac0be85a10b3a220c2cf888508da0b7c16e860d0e02032402e80830f0a02442218287030620ec126816f1669020e09c859d0b3e22142d18881010620442518b0f132518362ce859f110a168c440860d03062044251821d132518362d1859d11020e240f68173027201ac0be85a11106167c442859310760a0412687670e420834306860f0b6e16e42e686190bde02ec162883517061e1241ac0950b42167c2ce82df028e03545ba850b0fa6055449548018b2619e429b47678b42167444183f9049a167c44282810b4622041c481ed02e604e4035817d0b260b7c166820d0c1a16dc2e685df0c3202ec08382c5012a03940ac81690fa51be623682df05ba010406541398b421674441859f110a168c44086f910761d9c3d98183027220443c284a31326036427788788f67168c2d0848e8ecf167437c821d107504e62ce86f91076167c44285a3110211b416f82dd030606cc40880cb02721c0238ec5a30b4206a424746f98b421674441859f110a13c437c8adf13251be62ce859f110a168c24f88808d1717b434585de8d7716ec335443f8a7e16742cf888505aa0b34139842f10b2151443f434b85ba0b540e04139827206e4251806d01262372044c5a30b42123c021848c8103168c2d0848d08da0224019876705d6)) (q (ReplayFast.packedGroup 6 0x117c22e838907021c1c44280c7008200fc043808500d61fd4394881f0f2a09441fac2830c1907ae01e859f0b3a07ac0f687f500821c1a0eec46d05ba0b340ee43ed812e075441941dd86ee07741dcc59f0b3a222c01e8833095e167c2ce888b0b4620cc264809b12010ede33783838cba174a1aac1ed071202ea1a5c5a10b3a148a1a4c25104a61fd40218728868b06dc3d9415d82e6026422980bb0b96174434b866d0bea17c40ae82bd027d0cae2d185a108da12341878352816f02dc04142818b3e16742698281112d0c4632e85f285e3135c23b428181de246206ac0d50f221dec08e874881ab03543e3811510cd083617284768287137410d820682730bb41ac40b381060a0405940d5822e044c3f240b38b3a0b7416a88dd038602cc36e80730de102ce03780710ea902c6172830f05e102061888046807b0a1416a80d505be16742d1803d0f2602040a586c50022050c4c940818b3a168c01e87930b3e22842d0889f09de13c441d403d81aa167c2ce85a31142168444f846d05be0b7416c82d5059a00f407280b101962ce438287270102020c03788ad00721fcc14288df09e220f405980b785022372059c2dd05aa2cea040c46d01aa02041ab40b18b3a168c0198139112202cc393859f1142110c14380b10b42227c1fc80b681f324941a188c8816702c4040859f0b3a168c4508287088605bc06a85a1113e164c23682dd05aa1fc406b883d028217bc2f985b90b7a183c34880b30af605f40e280f88163020401e80e501aa168c2ce846d05be0b3408881650fce044c08a886b113610bc215855b0ab202c439387f115ee0f0446f896d13120d541a080828273020401e80e50b3e16742d188a1050e110c2d0889f0b260b7c16684ef07e204e408881650fce045444d842f085614fc1cd85770d1a16e410641398b3a16842d1889f07e2167c45084ef01020a1c221816f01aa164c23681410bde17cc2dc85bd0c8e1a441dc857b05d60d540418285068e237a05bc16f04a6042c3458140816b026447f40818102019c4274081807a039406a85a30b3a0b7c16681650fce020444d81150896232405a87270b3a16842d1889f04a60fe42cf88a1050e110c0b780d50b2611b416f82dd028217b42db85df0caa042c2328033016e16fa05ac59d0b460b3401e80e505be05943f38115016902062ce85a30272020439380b58fe20a144954081827216742d182cd007a039416f81650fce167c45085a1113e11a407680eb112a020405a832b11220e9c21683e70936147c2af432b8b42167c1d8832a816b16742d185a1113e04e42cf88a1016a02c4448832b89de24ac10d850a841b191c1db41398b3a168c166803d01ca0b7c0b287e705aa054c089886b041a224409c853f04e508362ce85a3059a00f407282df02ca1f9c089886b016a02c4393814f0fe2213c0328285120902c62ce85a3059a00f407282df02ca1f9c362846901da03ac44a8081074e02c41f341398b3e16742d188a1050e110c0b780d50b42227c2c9846d05be0b7427783f10aee1a2434686910b6e16e42de85df0caa191c2f98465077219ec1a28139065622241bf837b0e0a21c406586f9007e00cc3f9872704a2042a0a2c2d505ba06fc42640b585aa0b3424d82728163147c23b403d807a16dc2f680b512b616742d180d505aa0b7405881c5103a06ec49840b1816200f42db86450b3e16742d188a1088603542d0889f08da05141ac82eb05da22442778b42828b020c0a2803d0b6e17b405a414581aa168c2ce82dd05aa01cc0e1881c828711b416e82d500ce070c07cc3570502020a058c0b103660d2a059c4f1049a0832058c03d0b6e17b42cf859d0b462284221816f01aa168444f846d05be0b74065870501f213c441e867b00da20740c1834b0b3a168c01e85b7016202cc44840f98b46167401e85b70162224434485ed0b3e228414384430b2615dc29f859d0b4611b416e82df01aa032c382859f11420a1c221816f0cf60504037811102720d641e283c1085a263c20e889a816316742d1846d05ba0b7c06a80cb0e0a19142f6859f1142110c0b785a1113e13bc1f8867b077201bc17580b0816b16742d1859f11420a1c057c443015d02ce2ce85a308da0b7416f80d501961c1401e85b70c7217b42cf88a1050e110c0b780b305d60bb4041806f0706050c1a4811112960c84472842f106902ce2ce85a308da0b7416f80d501961c1401e85b70bda167c4508287088602bc03780b186b204e2057c16f028900f62ce85a302de168444f85df007a1c9c1fc8253020d00f62ce85a3015e20f401e87f10436245a01ec0d50b3a16842d1846d05be0b740588705019600f401f8494816316742d085a3113e02cc44a83ed0caa17dc2cf88a1088605bc06a859301f20afc124808101ea04343f3844f08ca057c05a80b1115903e633c859d0b4602bc41e85a1113e02cc44a83ed01f218642cf88a1050e05bc2c982c50fe214cc287808101ea1f9c14f820110d503e6161859d0b42168c44f85930fe214da059c59d0b4602bc41e86790b42227c2c980f9010209243f880d717162242057c6190bee177c2cf859d0b462284143816f01aa168444f859308da0b7c16e84f1049a15d4393880108ae0fb41fa889510e2204407b80f90fce020415182c502be02540638705015e02ca408c285122d) (ReplayFast.packedGroup 6 0x16de32a84648b67194c23242c58c3e0b122d5c61d058900362d9800c8b4b1694006416d85c62b6a05ec1730179057e0b6815e827f05ec09f435582e60d522d4c59b171d16460bb8b76825b05d4096458f850a18aa065c17b019503260bd80c885df0b8c17740c782f6031a0a5c17702950cde173833682d305d40b4416582ea059226ac5a309a90eae17483aa87530ba41d4430385ca0c0a180c2e506010eb617483ac875f0ba41d7433585ce0cd219dc2e706750ce617383388aff167c2bf458d8b3a164229ec5a10a79059e0ba81668afb16742c7457b8b3a16322bac59f0af9056e171815a8ab319f43004549858a11945a886208593185c162408f858a188c310400b80ba0304047400787961064005800700120ca40efc6310749002e1e5841903be002c58341df8796106457341d983b20b240ef422580ae08920acc46d06a623dc47f88ef067e08d2048c159012114a60a787a68a3f1a5c304450f86a2071227bc02b15cd13ce2d5800c89a710741d144d18b4216742928523043e0f240ca44b18ca21722257c3d105f5129e2d4800c892b199433a445d88ba258a1fac2d5059a252c13943f187ea0fc44bc445f928207244af445d92ae0f2c4a744418ad600fa1fac36106c625ca1f8c35f13090e161c282fa87db2bcc19443d3807e0ee624f803c876b16042a44195806206521c2c6270b0219cc33184b287030f34017834b85f6003431286850b490c36342830c86931a143304195961a06521a2c5470a8a00fa175c5810b3a00fc416854510490b7e3fd84ab0ff10af6402854310310a1625884af00790a0637986fd013a1b8a130c09901361ea2128c21701c5092643e887b0946202211ac0830b46167c43984ab100e128c43a40798c0e168c2cf88290fae221c04b870300f601e443984a710250896066814f004e027c0068af10b8d07ae0b7824f0215057601d81e500da21120a2c4f708ed04fe0fc80c6824b08d410482af01f9043e2cd84d081ef167c13084fd0a7902de1438578816b121424380488167136c17483c30759010e12983f908ca19a4083403f816600fc02e8042816711b40598359007e167c2ce86c705be0b7416a88850386207c05b80730f2a2dec0a540b38b3a167c01f804300c60b5416f805d029611b416e86c700ca02d4065846d05ba0b540e18357016502d618d835705dd010e2cf859d0d8e004201fc8eb007e167c2ce86c70b420b7c236846905ba0b6416683850632032438380b5021e010c0b380f701ea214429484d3118602b45b288e28087010c01f838506320b6416e83450b3e16743f48385007e11b416e82df06320324383809911160bf416c8469016a043c08280971066065c3d940b58b3a167c23682dd05be00fc1c2831901921c1c187804308d20b641668729028a02d401c87f5036e1d9c092816907ce1fa4140809710a2065c419412580860b6416e803f070a0c642ce859f0e5211b416f80c90e0e0c3c0a280b500721fd40db818b015a168445183f904a605cc16680e50472041c42880fd0bba17840b386970cfa044430885ef044a0af414d813f10da04943ca41458b3e16742d088a30e520fe4129803f070a0c6401e846d05ba0b7c0648707071207b40b982f50b260b341cd814501ca0f7c5be8107112e03fc2ee85e502ce1a5c32e864b0cde0f4c2688445095222742118374828b16742cf846d05ba0b7c01f83850632032438382d9059a05a43f48097013220cc44582fd112e051407682811162214401c8243032e1fd2021c385007e0a141878043120a11fc4774043807e0c3c38e859f0b3a1b1c008815d08da0b7416f804301921c1c16680ad03d6181c1f687e883d70a14469847f11bd0576021803f02ba0776187838482bb0a14460847f116d0516270834a816b22dc14288c10b3e167423488bd078e0ecc449407784a2069a021c03f06320e1201fc5a30b4200fc021848c807f0b74166859d0b3e11b416f803f01921c1c1bb81db0771010e2d1859d0b3e11b416e82df007e032438380b500ee16840ae848f05d6010c01e838903da05cc451859308d212a442384d1032e19ac428866d0492051433f85e30c922d9c44983f10a6a14dc28684d309e60fa41f1883f01ca0e6c08383b50e5210f4069879482bb0b7401f85a30b420b640db848e816b16742cf846d05ba0b7c01f80c90e0e0b3438e81dd03aa211a03bc03f0121010e2cf859d0d8e010c03b87e88087167c2ce86c70fda167c2ce80430f2a01ac01e846d05ba0b7c01f80c90e0e0e240f685a306e6222c04c815d11ee044408a8113113a21b421788f306ba156c2618900810b0d44030808c8087167c2ce86c7010a1fa40218010810b167c2ce86c700ef181c00840438b3a167c23682dd05be00fc0648707007a018403e807f06e6207c442888b094a02d201fc59f0b3a1684451838506920e142ce859f007e1c1c0b9803300ee19742f285a1114602143fa80430e520fe4085408583421eca03bc59d0b3e00fc3838385010a07ac01985a1114600f42c986050cde134425481dd031606bc3fa8251034900fe1c280330b3e16742d088a305be11b416e80c7008200fc3fa872904a216742cf8381110a168445183f900d61b1c008807700f21e5440f844107e90e062cf859d0d8e01ec00840858066167c2ce85a1114600f416f846d05ba))) (q (q (ReplayFast.packedGroup 6 0x1394307837503b6247c18283a716b6257c16f81dd00f205620eec2850ffa078a094c729037202444a9895b0016167c2ce82dd05aa0b342b08129029601fc03e84e70112183c0ed891f08360774191895f03c7168c14286c683bb11b41ba895b03ba053c03c879e83bb11b41ba88fb12022c5c0ac40798b3e053c03c84a30fb100ce019896683730394166816902ca018c0a0417388f2268a0a0cb59001502a63488311028102461e9895a81071e5404140898b46167c04488091032128440b40898372168c2cf8899049100ce005809100660774044847d126502460198adf08f6002c0ee847912d9022623d80338112024456f8953131a106429f8429001607744b5846d06a6167c2ce846913260f1c1d98877111e223419f854300662172048c00b03ba1732044c00b03ba25ac23f8b87132500ce00582e505aa0b345b28272801700cc00587d10316168c2d0846d08d20b74166848f091a06cc0d08307063e02240e381d701220d6c4a78031032217f42d8861f079217fc4ad847908ba140c4b04089815200cc00587d7085e1f441fa846d0b4616842468469091e06cc18f830712a605cc254849d0c7a138c04484a9050a2604175897c82e7168c2ce809106b613244af409192a61f44054803300161f5c2d185a1091a0c1c044c94f12ce247c01882f700b6107c2d340338fa2062c2d1859d08da0b74166837303aa13241f886dc80170b5416e81c10fa2062c4a985a30b4211b416c80950112123c24686f1036e00cc18d835300160cfc3a487f70dd6020c40581e3095a0e2408783b7017902263e881c70112062c2d185a105ba0b64247848d161606dc49a831b09060242044c7d103160b7416681d70b4616741ad84c308ea02240b98b7b07e90226054867507ea10bc0444173815210a4044c2d505ba07043e8818b12a6168c2d0859f0b2611b416c848f091a1bc40db808906360d4c005833f0e921bac38c88090106200c406880f101605cc1bf81ed07f2094c2238437054209f42a440a98fa2168c2ce80a91606125c26281c706b62c2c4a740a988be1f943e8894b00c6062c23682dd059a0dc40eb80a90de3168c2d082dd05b2123c2468041036d117e3e8818b08da0dcc581894f08be23aa1f8c9530de20fc448047e592961f5e03185a30b4211b4234848f091a06cc58f831e8fa30b7416c82d5059a2cc438e8afa8f8f137c307434190ca044c3c742498b46167c124433f85ba0b6416a82cd06820d0c468833f068325ac1a088dc8f6708e407e47af88360e8a37cc03f0b46167c37c882a828f051c0714795807a128401f47938f7a1ebc07787128883259c379844112c11e460308351066d129625284a310ad1e0e0e0808a846b11b416e82d503860d5c4678343046a257a3bdc36112bd1d562b985488bef016c2fb474992b624c40dd88ce8e530b5402e80630295024604889691616250a379c6f312bd1c9e2d1859d05ba0b340eb81d506de130a383c14f013d1c160e4802903211c0e5c685b68df312ac417407580a201d22dfc0510b7d1bce4b3858112c5117e1f8845e8de30d841ae88f28dbb0b7416c82d5059a253c4758b3108bf117c58542df8b46167416f469b8d761a6a363c4ab104d0b7e36382df0ffd1b1e14285a30b3a204c25688148d8b13042c642c382e616f42dc85bb10de02f4161810a8527052c14980e08d2f139c10b82068d1b0a5c0e1468b862e0c0c1ff848c83eb07d426a46898fa2044c3c142b98572059a342c40307f60bfa2e1c5c30c6d19f62bb8b8d16c519ee1e08b5a8cf3122c283467585d22dea090c4f30b820482339c21d030d07be14881ef05c119b646d88d905c119ae0fd84d48cd310041f146658ae610dc2a446638352066a330cb450b11197e1d883a2827f0e5409f465d860e2d7232cc3bf075919465a4819887bf0f7c5be8303071a1944181465789ca0eac1eb84708cab0334006425b84b614f2329c36706270c4c1804651862e11c2326c30f05dd192e20783c90c891926131853c8c8f0efc1d5464589ca0eba117c1ad045e067231cc3290c6318c41d1462b804a0be20d5c1ab033518965b681308beb106c2fa462386362d722b1c30f060115862b184730ac118861c582ee8b97172c162461f80620be230ec30f060518661e28b5c8c2f2d741fd84708c2b0ec45ae461189ce183e24b820c8c1b0434025460980560d7c57283248c0f007c2d7440d881a0382056c679171a15da03ac0ad00e9180601782f88bf30f241ad83048bef106c180830306b60f242fac3290c6217422f9c1d3033516fe00f80ad0026129c2df80748be308e40cf45ef89ce08e410445ed80be2c7a2f5c28b0385179632d869c8bc30d6c19245df89ce09c410345dd860e0cf4177430d861a16920b8c02b02e1176e1728b648ba70d0c19245d188362b420b8c35f05f505761c3815c808705c402144af805e12ba007c063001d07ae1f981ea816f165c05b416f82de19ea29bc5990a6d14d62cc8534828305bc0a045878b2a161a2c4c5950b1116162ca85848a67166429940bf82e602fa05dc1730175042e0b8810a820f05c4083410982e204222bbc5970aed15e62cb8578899f166c26745cb8cba17e2006c6150019172630a85da8b8718542e145c78cfa19322e0c6650bd516fe33985c088cb197c23245bd8cb211922dcc65708c9) (ReplayFast.packedGroup 6 0x12e43dc426982ea05dc0bc870d022a1c4a133c4170822089e0b5815e810714fc165803d0af614342be82d30aea05d40bb808304ce09a427682270f1a044c3f04227857a14340bd816b02ee166412983f90a6a19dc33f86830fa61aec047854302be151c0898453089e054c36d87870f12089c0f084c10a421d5a2a3c4a902f605d4373846d03c21f7c25d87a88a8712a40bd81750a82044c373846d06fe1f7c25c87d48a8312a40bd81770db611b41bf878b09721e1a276c2d30a7e15d40ba817705861e3c2b689588587044c22187e2857b05d40bb81790e2e044c388415f8b32094c1fc8b4e810712a40bd817502d605dc0bc87bf0df621943b9871f10c6165c221825307f214d433f86810d7611b443084b910b6114c1bf865a807b0b4c29f857502f605d40bb846f02f203542ca80830a821efc37d88650ee61c7c22a844302be13b40f281ed03d2078415e88610fde00f43358487091212f4431885310b60fe401d838701320b0a276c1770ee60b4c29f857510ca110c14381750f7e115415481790e3e05ec37d859502d6150c04786830a8e21842768863090a214c1c383f70a9113b6169853f0aea21940bc871f07f213b429b454782d6023c338817b08da1bea2a1c1750f7e11540bc871f02f61bec2ca816b049e094c3f78863090e21841c4848b021e214c33783f70cb5057e169853f0aea05d40bb80d5010615043b98865050e1efc22a82a902f61bec2ca846f05b612a426a8861095a07b41c4803d02f21c7c0bd86fb02ea1efc0b582db0596075c0ed809502be21040cb87ef0072093c05ec0bd0b7616aa0afc0eb048e172c0af408382ea05dc2a38543010515060ba81770a8201f603e87c48b27138c10445918af60b542c641f983f2032a2c7c031001914ce00f836107d905a6155818902d2061a291c38b09ca191417583ac811b148c29984c502da02322adc30f09210236027846f06a60232299c4d10a470b9c0278010811b05ec0bb808c8a2305ec0bb82d305b61e0a282c8cd00a223a2281c17b02ea029a1b6c17b02ea0db405344f9810a134e4a4847b12b113464a8805911d1133e4a8805b12391316466805512a112de437861a89670a1c2bb425d89ba081212ac25d04aa0672252c217030d127618c8300891f1b9407586ce88eb00ac1af834a88e309540c3446d83da0e24087446984a60fe4084884301790abe274846904120abc0b34469856a059a231c0d109a5117e239845d833e06741028209055a07c412e8215012108fe11f819e85670f341d0400b833a0acc12a800a88830aec36244038ac2159c26c857e87eb2d6c1778403071a028a1f8c30106520c121efc4190c710f4e381857687730fec1f443b783a6067a148c1850522061a1d2c38b06e90d161e585f4867f1084322432f835e066a194c3fd02510a2e1b0832882d3095c14540fb856a03ec0b4428b83ee0a2c048432b82ea05e43d9432382ee05e4594431f82ee05e406e42fb82f605d40bc87230d9e026438a42f381e60bec2e4862c85d70fec05142e18b16148a16fc42106710b76273820685b3139c10241e78946079a16ac49716d50b3622d846108c6150c150867c849b0934278853283cf079c2674299853215d2142c4b709a9092626a82358aea125c0f7cb6b0afd078e27c829508ee125c2ba400b801607ba0eec00b07bd06e6005861682e7002c31241598016195a094c00b16c103e600582f28147002c238409180160b82019c5110965002e00580330113126c1738afe8067256c23e800b006611cc2d1859d01121314393871d12610226048895b00661bcc26b8aea81070d043f1407d822a1de2019c03312b500f641188250a822082019c033007901e65c281c0807f1a6c087403d80f2002c1738476806700cc01e803f0a820ee201fc033007a0d1425485a30b42167c2ce803f0de6149403e84ad10d208042828aea80fb12a401f86f30b46168416e82cd00fa075c041835b091a16742d0852309520b7416c82d5059a075c598808309a20bf44a7407d8ece00cc01f85810e3a01f2041c58f0df101f623e8938807b002c17384770952167416e82d5011211043798adf007a00fc04181c1094601f2044c76708f22b6456f896080fb0cbc40d4079801612644af4033933205cc4cc82dd05b20b54166847d15be24ea005c03302b2256c00582e512a60b7416c82d5059a0044094805d00c6070c03c834301f20cfc5ad83c1085619b420d808880f3002c17280110252018c273847705ba0b5402e81c30e52256c0ac807900fa2df456a80a30ab6077448f407d80160b94008812900c60b7416a805d00f904a6094894b0016176c11a41598656002a03cc079121d050622a82a916e101e603c814080fb070c236835712b6254c2158159011101e603c81b90066252c03e840f04e204ca03ec00b00fa00cc4a5806305ba0b540e1846d06ae013c4a9895b011210940f183270c662be411a87c70c1e255c26c80cf07460e941d883cf16b625ba11ac46d06ea23ac4ad89530ef608d20f1c95b12a60d0c46741dd8b46167c0ee81e3094a21520f1c5a30b3e1a2425187cf02261e020eec8030e9e044c3ce415992ae106c48f412b8e5a1e8c08b879a82531844005407d8066017c4a54079837202444ad800b08da0b7416a82cd0066050439481290b2204ac03f807d0856)) (q (ReplayFast.packedGroup 6 0x20c0bb877302f61bec0ba87bf02d60b4c16d81ed0712010c1a085750afe03c4083827f050604ec41b8805108a00e459b87ee81e31af40ba87bf02ee0aa407880d4820f044c1c481ed0a920b1409e83830e420d540a78106822707b4089404383da0fe412982870086044e0ab8153058a1c840834043850e110c1c481ed07f2094c2a48151008501e604180770d7a05e438f81770ee605ec37d81750f7e00f423582d702d60b4c0f28079049e091c12587ef108220dc243841110c203541c48455022615fc29e848b06821434429844307ee0502089c1790e3e05dc3b981750f7e05ac27584ff09fa21741a0843d07e60f4a041c0770d7a05d43df803d02ee0b4c2ca8597115203541a0854b03dd01e603b81e903ca01e40bc871f02ee1dcc0bd86fb02ea1efc01e816b05a60b6c1628b630c360e0c3908109171a156442981130fde00e40f5885d010615fc1a08485088602dc0d3886102fa0e2425180bf100a01ac0e2411380ee07a40f28079022507a635e81750f7e05dc15482a301aa104442041e582ee01dc3b981750f7e0b4c13f8287106e113c1a0411382f21c7c0bd86fb02d60b14084848b10a5042639083f70395020e27584fb0682110c2bb407982f61bec0f481ed0fde121c4304077807a05ec0ba816b02ee0af403c811304f61ab4373807708ae118422d83f307de0fdc1fc87db0fba1f243f0808301ee035408481e5011e07a40f6879909121f7a0f2c175049e122c3cc410988d60b5c0ba869f0d26161c286853d09d613ec13340f788d60b5c1658517017b164429e408382ea1ab40bb829b05421ec420880d480ef05d403c811302f61b9c356827b057a05ac0bb80830f3200e40f4824f01ee035405e87df0b360e24084829b0f6210443f08845049e07a401c817502ee0b4c16d806b00da04ac08581c50bc605f430180768213093c08440bd82f605d4373816b08de0b6c26a84b904f21f5405587a906fe098414e88a5017903de15e824f02f605d408986e704f605ac2ca82a10211020e0ba8079022605ec37386ad057a00f40b5817705a6020c0f282bf048e094c12587b10fc21eb424387df0712104406a80f70a1a146c3ee844d0b0e1a7432d82c3089f13f42bf40f782ea05dc08986ad082203540bd86e7071209ec235816b01ee096c16187e30ac213ac4d285770d1e1a4435d865b0b0611b2208c46b059614642c8825a83cb01e408981750d5a00f40bb81e5053a0a6c15087a90f6203540cb82790fbe0a7c3f182c9097e104420bc2cb0af6139c2b244118b160f5624f899685930b6c16581d6853f0b4c2ba828581e215fa13cc46f05b612ec26a41e580f2044c041817b02ea1b9c01e816b02ee0b4c23782db03ca07840f687a90fbe0a1426a8489095212f425d87c90faa0354201838708a215d42c482c30bc9079603c8113010605ec0ba86e704f60af40b5861b10de072c3e481e509161f82133c5770fc5079603c811302ea0af40bd86e702d6020c13d861b10de072c3e484890fbe023c349868305a607942bf84eb0a6d079603c827b022600f40ba817705a60b6c16187e3016e15dc27884a30f5a2cdc09541cb8076042a041c1750b3616643ef84870fc101e60bb82d302f2020c3c7857f00f2037e27e84fb01bd042601c81e9096e042a03cc17701061e3c15e878d04a60fe40bb878d0b320b4c2ba857f09d605d43a0829f02f61b6c354816b08de0b6c16a853709aa1a0c3c581ed011e09e413b875300f21d82078c2cb0a960bc42c8408382ea05dc3a0829f02f61b6c15e846f0ad209f4041878d04a60fe40788561021207940f081ed0ea61d7c3c584bb0cd504262b4856107f2094c2cb817702f61b6c0ba874102d60b2c04782c90d0619c428f85350a1a1634254854116321e2c25c84bb0f0e1d7c04c81ca81e305dc0ba803d0596265c078857b01aa05d40bb874108aa165c0bd86db02d604243c581ed0712023c2a486830ae214da084c17502ee1d0422a859702f61b6c0b5846f05b6135425485890d321a7434f8b4d011e14dc0f085710ebe196c25e837f0f0d03c62cb817702f61b6c01e817502d611bc28685350cee1a0c34a808f03ca07840f687530ebe1e2c33584bb0952161406a40838ad20af40418561007a05dc0bd86db01de231401d80390efa122c3a640ef82f605e4077848b008903be0bd8179008d02e602680391189020e2b4846b05ae0b2c041858d0af614f424b84d90ac9020e0ba81770e820af40bc85190a2e1d9408080eb121900f60ba8177059605e429f803d0af6020c28c8517020202e408482bd01de044c3c4876501e22432077c17502f204043d887dd01de2432084c17502f20404169853f0aea1efc432885f108203c4488856b0a72245205cc53f059615ec286857d05a615d40ba816b02f2104420e841704ce09a403e85970172045422787930f7a0fbc2dc85c707a902e62cb817502f204040bd816b02ee1cd436a87630ee203ac12382a307de0f54488864f162215bc2f382c90b6602e4084426782ea05dc2a14083807a0b4c29f857502ea05dc04182670a87047408b85450e8d099e29f82cb0af614342be817b02ee13b4133844f022a1b541c4837f0eea12e43b6426784ce09a2290c17b02ea1b840f687c089db05d40bb87c3022a1dda03ec17502ee01f2227c17b02ea1b841c4837f0f82) (ReplayFast.packedGroup 6 0xd408b811d02ea05dc23782db09aa00dc224844701aa12e439d4037808600d408e811700ee00dc0ba81770d4211bc16d84d501e21d1c13e84370b2e05ec36881790e1200f423582d702d6196c23286910bce15dc27580790e6e00ec03e8745090e14f402688c50b16158203ec17502f205dc3848253021501e603b817502ee05ec36881790e12121424487450e56094c01c810a80ef05d40bc81770e120fdc1fc8737090a1d1201bc03502ea010c08e811702ee1a8423782db09aa03c43a3827d0b2e12a40bd86d102f21c2401e816b08b20dfc1c3873b0e6e01dc25e848501aa1cbc3a282a103c2094c3304035808600f40bd817502d605dc169846f05b609a401a86ab0e6a1b8405c803709da094c03c845907120dfc3e087b909aa01dc25e8249095203543d2807d054e0784143866080f3010c134803709da0fe412980b902ea05dc01a8735087205ec370816b00f2035422484650bce020c0e580af0f6a00e424487968107010c134803709da0fe40b5817502ee00d439a8439017201e406a84490cb619bc340825302f61b843e0853708f216a203cc04304d200dc276817502ee00d439a843902d60b2c03c80830b1a14340af40838172010c134803709da0fe40ba8177006a1cd421c816b00f211942f381bd0cb61a04129817b0dc21aac05e87b9016e09e407887a50a6e01f40f0809b09de072c05d87bb01061ed205bc175006a12a405c804304d200dc27683f902ee1cd421c816b00f2196c33780b6817b12a405c804304d200dc27683f902ea05dc01a8735087205ac03c865b0cde01dc05bc7c10a42043a057c5e7021502b62c6857d0a3a2cbc237837107ba260a03cc03502ea010c22387b900ee11143de8269006e13b41fc825302f61b8435582d308de0b2c03c858d0afa143428e85350d0204243da82fd06e2126c178857f0ac901e601a81750f82010c134803709da0fe412981770e6a10e40bd86e10d5600f425480f108da01f43378667050e0c445c680ad016e13bc27884a109461eec3d587b700f204aa03bc46f05b612e426a4037817205d401a86ab008605dc03b80af006e111422487bd01ee035205cc175006a1aac01e817705a616542cb88a901aa0a143e240af82ea00d40bb86ab008609a41f983ef07ee1eec3de87b501ee035404184850a4205d43e0807702f61b8416d82cb09161e5c01c824f017e173c1c185590cde0694087818b095212b40eb87a4810705d40bd86e102ee1cd4237806b00de04e43db407782ea05ec3708389070e1f0424287b4806f010c0ba8177006a1cd421c817b0dc209a40b5865b0b6e119434886051636179c01b87c1090e12143cb87b5049e072a01bc04302ea05dc01a8735087205ec3708269007a0b4c23784cb03da00dc275857f00fa02dc25084a30f6e04ac03b87bb00f21eac1258785039601ac09c87b480f305d40bb8735050e01e403580ae80f30b4c23782db038a0d640c182ed092101de0ba817b0dc205dc39a82d305b613d40b787ab00d607140be81830f2e00e412781a6806f05d40bb873505a605e425987c501be15fa01ac04302ee0b4c0bc80350afe00dc06f84ec806f05dc021811500ee112c0ba803701aa165416980350afe13ac2ba8403093609a412983f90a5a05ec0bb86d50eea0e240b5846f091a14dc340865b086a10cc3b58ae10edd00d60bd81770086045436a80770eea0e240f68175006e03542ca8035089609a401e816b00fa158421b899700f213b412983f90a92196c2b986810a6d01e60bd81770daa03bc462803b00721da4245874a807f00fc2c4407782ea05dc01b80d50b2a00d40bd8043022a1b54353844b04d200f423782db02f2135425480f10b1201f42b086990d3a1a7c21b8997169a01dc2768487090a02e43a5407782f605dc36a816b04a60fe429b865b0ae60dfc047876d03c212f43ac4037806a05ec0bb8043022a1b54353844b007a11ac16b817502d611bc16d80370eea135413c84b9096a03c43ac876d015601dc03e81e1012e0dfc47e89090b2e162c16a89070a7a240c276852f0a621d5201bc177008604543538269007a11ac16b8175059605e403c803709da104407b8763020203ac48d858b017900de254817b02ee045436a838903da166c225826902d60fe401b81770d4e10dc078877880f3010c08a8177006a0b2c2c6857d0a1a01e42768083086e1de42a580768107010c134817b02ee045436a83890896089a03cc2cb0b1a05ec0bb81150daa0e240f6859b0d4e112c134817502d60b4c0bc841101ee1d8c080877101d6091c48883ef0a7215fc48a866500f901de0bb86a705a610dc21987790ede05142bf40378cb619bc087403582f605dc02181150daa1a9c08c811b04d200f40ba82c1055205540a882a5054603543ac876304f210443ba84ed071211a401a8039006e16bc3a585fd053e065c0c682c9128e12fc2c58416808705d40bb80770f7e010c430807905520a9406a8279104101e60bb80770ee605d43df86bd08de0b6c021886109aa03c41a08287088612a40bc871f00f2218c1fc8253010605ec37d803d02d6041c06a84550b121a7434f865b011e0dfc0f0885b097a2082083c46f05b613540bd86fb02ea1efc0b582790972208442d81e108a60dfc2a440ad815a14da078c2d30469010e0bc80770e3e01e443183f904a6)))) (q (q (q (ReplayFast.packedGroup 6 0x99401a434188d605d4169846f0596139c2748429006a0454139433b89c6081215ac3070925091607783b9062d07f611d8163833a07c40cf415789c6055a065c1fd0195040e15a810302c5082e122820a85bb09b416e433985ce133209ac1f70d1903ee30a815c81b30804077831701b204cc09a806301f50cb612c832c85fb137422e422d845a083c10241a98786136c1d581a905fa0fa219bc4dd040d0cb620086c086530ca4196841b083a2ad2196cab7083e2ac2194ca3f1476106451c431789d20eb20fac38f097a07d2188c4e3047614aa0b2c16501490c2627482048433137410c820502d2081a0b9c49702e50bce1798b5c85fb103428342f788fa297a179c32916b50b861a882ee85bf29ac0e48a5c859b06cc25242c988f626ea0afc0d102bd096e02c825a8497034412540df8936037a162c4e102ad07be03381ee825b102c0964137881e04da161c2e515b50b060308154857f0dac182427f88fe09fa14fc483053d09a60a08268857b06bc0ce40d58a720352159c2e70e010aa61ae811283df126c0f74253805e094a153c49303fe1352129c05b0c7e094a152c5fd0e090a8e20d8aec819307f406442a189ba11da14fc47b14a90a7623d8a5e850b12044e7428388f62a320afc41b0c62057a13fc47b152d09f602c853284f7015c013814f01e703cc279426780ae009c0a7826709e503ce2ec80f28353135c29c85068017198c0d48187001606120c8c49b0321055624c815484f30da405142698836190c31b85d107920c141ad8aec83d3009c0f442678b82048a130c1bb0b7d097e02d841b15dd057e02d815e84b70d7c27b4253879a1742127c57f0abd0936571832484970ecc3d74249803a006c4ea4227829e089a123c58b0acd073e0e78ad302b908d64e9801b14a108961b181c90449089e1e880f283df109c19d41ed805607a20f5cb05074107a602b800c83cb0f3459281ce83c7009418482f6823b106c02d811c83c308ec29341df88360504321839e839f0f3430041cb8452067a0c8c0610322028c1b28336838b08f408141bd885a0cea0d3c25f08022c9a0d2c17702f6022a0ccc0cf079a00bc5834195847606620c8c34f01450636184862a83070aac156819e82e7162c2ae416f82f205dc06d416b857615f20afc41b064d057606782b282af08ec102415586d6054e1f8833682a30c5c1ed8302828b0f1c20380da8283016c32a413d87b20eaa06fc42101be148c19d413b86320c0a09cc41b00b62bd2096c40105fd04ae1b5849c823b18fc1d1411b80b211d208bc02f05e5045602f81728227016c1a2410f87ea0cda085c0590c1104261fb815c816f0e2c05b410789b6191a080c25708e101d6009807481ef125c59940f1888612ca077c4e9075d037e24d82de81ab137c17040bf8062064205ec06506d902ee2748208817313a410340b7871a0bba057c36303920652056c1cf033d023e086812d01f9020e1e882f880fb09040cf407989c608f410240778cbe0372035c0610671010e26d8658807f1604289403582ea05dc0998035123900f60d98184806f077c193403582f605d40bb803d008600d408e81170da200dc3a181ed071201dc03584a900f20354150803e80f301ac254807702ee010c01a811d02f605d408b86d1006e1d0c1c4859b0d4205ac169808308da19bc32d843708661d1c39e85750afe152c0a2406b80ee05dc0218035023a05ec0ba81170da200dc3a1838903da166c35081790e1200f423582d705a611bc03c857f0e8e10dc13e806b01aa15841508997133a128425587390e7601f41f983ef07ee0fe439e873f0e6e1d14176853d0a2a0d4c196847680fb05d40bc81770e1211ac0b585b30a921a5412382530b0e1ccc3a2850d04b501ae0bb8043006a04740ba811700fa1cc4169857f0e8e09f421b807702f61b4401b8743071207b42cd81790e1200f40b5846f05b60b2c2c6857d0106137c2b285b70b7a126c5c685bb0af21284251873902560d5c0e0806b030602fc01c872a80fb00d40ba8043023a045c0bb82d30afe1d1c13e843700ee05ec36880370e860e240f6859b0d4205e4384816b0596092c03e858d0a1a020c2dc8549169a0a6c126873308221d12041c17702ea1a840bc870907de0fe439f80f70e8901f60218035023a05d40bb811705a615fc3a380370e8600f42b083d480f301dc0bb8043006a04740bd8175022e1b4401b8743071207b42cd86a102f21c2401e816b09d601e43a3843704fa15dc348865b07e60fbc1fc873d0e7e1d1427f80f70e62035412582cc80f313ac03b8177008600d408e817b02ea045c36880370e860e242cd81790e1205ac03c84fd0a021d1439e825307f210cc21f407985a615d403b8177008600d408e817b02ea045c36880370e8607b42cd81790e1200f40b5846f05b60b2c3988277049601e406a84030542126c162808f07061a7c2c484ad0e5e076c04a835500d60d5c0e1873900e204aa03cc17702ea0b4c2ba84d90d42152c23b4077808600d408e817702ea045c35082cb088a112420a8413088e1cfc06a873b015a05dc0218035022e04740ba86a105a601dc13e82770e8e1cc40f1857e80ef00d4021811d022e05d40bb844901aa111c39d84c10e5e0a7425481790e121a84222873f01ee1d14129817b0da200dc3a1838903da05ac58c40378086) (ReplayFast.packedGroup 6 0x292053c4d302f605e4040840109a2029a036c4d307aa05e4269817b012e11ac03683e5010210a401a817508de080408a84c50802029e18f83b112aa029601c83c7019e18fc1cf4083819e2dfa036c42902f21c941e381750fba03ac05288488077020c269403589a600ec16982cb04e600d41ea842c807701b40eb82d712420f1c01784d302ee05ec01d808503b611ac04b83e900720cfc1988927068213cc1838af901f501b60eb846b012e0b5c1f4803b00da0cfc03283c7019a134c0bb817b010a076c01c817501d20e3c017834b06b6029a074c2d71299020e1d981b680db075c235809705ae0fa401d84d302ee05ec04281db010601b407483c7019a00e40f4864307aa25d41e78353074103a61e3814f004e0334269817702f6021401c83d1023e0c3413d822102ea05ec37281790e2a0b4c16d810903861e82036c3c70106053c06684d302ee05ec01d808503b6075c235809705ae0fa401c817512f6238408f83d5071e1b94037806d0f9a1e84191835481070f1c06684d302ee05ec01d808503b6075c235809705ae0fa401c88f1120e00bc1e885a509e60c3456b8af9060e0cfc47c83a107620f1c1e8802f02f605e4023818c8077075c235809705ae0fa401c84d3078e03a41ec833d034a042c066803b11e223d448388fd005e050409c862d11f2041c23c816e80770f1c08580cd05ae075c01c81e90c6e00ec4c5897b06be267a01dc039078e009c16b810b019a015c2d285d703d218dc316846f06e6075c235809707d200ec4b88139064e25d420780ee80770f1c01380cd007205ec0ba8179044e0f44041848f02360bec183803b008e22ea085c2d703ae0f1c49689211246239c1e8810a834b01741a781a481d3134c1ea80e882df0f1c1e8898702e2240a074c1db02de0ec416b81d708d6025c1f48039078e05d40bc833108560be44bd8975124225c41e781df08361c9407487dc83b7076c48e42f983ae0f1c1c7802f066200e42798af9074225520b7c1d708d6025c16b83e902de0ccc4a684cf078e0cc40eb8039005e0e3c2d28ad7078e00bc269865d05f10d0601c83c7005e0e3c186433389ca0ea20b7c16f09a50b5e04b846b03ae06fc1f3861d09a5075e0df891d03ae25520edc0531199075e26984e303b60f4c1e3833103b610ac26781d709a6099e17180f683af2544269817b08de05e420d81d706b60dc40408039078e22d401083ec83af00d4269809708d605ec0ba82db0596099c05581d705ae158c1f242d789c6134c18885550c79099e1e3803504ca00e420d826711d1076e16982cb077206fe1ea84d2836f0f1c0178021117100e616b81b7006a06fc201832309a605dc0bd808507b20b5c1c1834100720b8c0bc82d907aa0c7c10d8333008e0da40ed847685af0c8c201805f0a2106de20184d302ee05ec042816f87aa10aa01cc4d307aa134c0bb817b0806021416d83d90646101c16b817902de037410d8333008e06dc01c84030646134c0bb817b010a0b6c16981c116a60e0c205c2e31645101e474832308060174288440389a60c8c201801900260ecc45944038646134c4658015076622aa0e7c3b1039d100620083c680e701cc36543f382f605dc0bc81210e1601c4364411f878e009c27985c1023d0f660bd817707b10d1620183f2824305dc0bc870f02f605e438c806d0d99047e0a7811f068a0482201c17b02ea05dc201873900da1b8a201c17b02ea05dc03980710da110060108027115d0fe61e68b7e877309cc1dc43f7881e099a1fac3cf16fd0fce0bd817502ee1e74396806f0dbd0fc60bd81770dfa201c036877e87df05dc0bc870b00de1c62090c027029e04821dcc03502ea05dc21683b90851076e1a782db0596125c0ed805d03490d5e2378356878f025c486436d82ea05dc1b6412f82ea05dc09743a388460802097c063025d0db6211806702610cce235893c8663033c066892680ab01542e9432b959e00c42da428186c20a8a100c17502ee0e8a04bc17502f203f404b80a5837e00d204bc17b02ea0b6c165832b06da029404b41bf840205ba04ec40f16fd025e1b6817b02ee13e416d82d3012e0c8c0df409b8db21bbc03986fe812f0b6c165832b03aa0db4173801106620ccc47488cd02f605d40bb809d0502025c3fb806d0eb5025e04b809b0f950db6195846b02ea05dc0bc836d085610a45af8b810bbe018c10f823d01fe0f8c1e4831f127e0ec4207846b02f605e44aa88e9073a00a431d85fb0646086c0c9892f078e068c04088b486a70ec418f418d915e0be40c6830716ba23b2052c065014e0d4c052436d82ea05dc0bc836c87b30d3c04943d582ee05e41e080dc87a7126c31e43b980ce04ba1d9c17b02f20c6c02343878a4a12d4246409d82f605d41c383b3077201cc36f809d0dd10ee60bd817502ee1b4c04e86d0876705d40bb8071013201bc3964387875a01bc1c343ad82f605dc37680730dad0e8e0318130871f0f341e88990871303b41a54039807225721c3c17502ee1d7404b873a87070b4c1658273085e00d21a7c323069d0dbe2158271085100e623784a9012a0dd416d82cb03ae0b5c1698951116a2cc41b081c902f605e438d86f500721faa1b6c0ff074e03721b4c2d705b619421aac2d305b6143a133c0cd04cd05ce26f817286a70dbc0eb434f85a60b6c0e04345881e)) (q (ReplayFast.packedGroup 6 0x10aa075c2e905ce03ac21581050222049c07886b901521a92020c2e905ce1ac402086b50d6e079c075842b020a044409380a90d45079e35b82750d6610ec2bb868f0d76079c357829701c508a62a8847680830df41bd837f1072010437b41c5821a07120cfc211045105ce2bf829505b903be077817304da15fa098c21b026104fe1af8006820f041c02183c9033d021e043813e835b11cc11781ad0a76149c249829387fa0f92115c363095d08a616e82d9045201b2107c20100da083c11582d8851f015c0138706850f0a9c246427b85be27ba0b4c40902d10796066827a82f3033c0f2413981a204e208ec0d1023902a614380a882df139c0b74131878a05e2064c01d026101061cc804101910a2e23e8a8284fb11f44fd427988fa27c213bc36306be2b22135c48113e5082e2408a7a817f00c405f40f184ee0a6c105860b0c2609aa054c0f1088602a2131c40f15d1013618d86230baa06cc0264183858a08ec0c1421581a2106c13e421184220854036425584360f0c07041658936108419a40d7819e0fd2065c3930cd501960328090809b035c026405d80ba03040b24035806a032c1cc82ee848f0c3c2468405016102be1e88223015d08fe086804683770054303407583760d0c03a422d890628a2113c4e90472060c102422188ce0f9210cc481137d084e34b8217011a0b620ffc029135902960528304830702ec0b1c2890306058c0ff420184260b720d2c217034907fe12a806c825f136c2a7812e83fb08ec5c041f98b1a15720f9c483136507a618783191365077e1f3830283bb0f0405841db872602020ebc4e9014d074627280a6810b018404241bf843609720dcc21709c6069410b8b54836f0f8415f41a5811a08120cfc40f04b5066e0e8823e832313941748b20831b11e45484049835e01220abc0590515031e271822d02ae08ec0fe82090282067a05bc13b0c4612741fd80b700dd027618783dd09c20bfc058809d075d028623f8a688093066c171831b02b601241ca8011014201ec063417b85ce1fb207dc61d01f6158a09ec3bd027905e626e850905c60cdc071828f16e6052a0b3c4c702ce130a06ec29301b905de067838082eb07fc12b806c82df09bc2b382b7041105a623383ff06060dda063c1f3018d05462b1815106ca01ba0b3c2bb0af5057623e8a46828b0ba4171814501c50566320839c82ab124424681f104c601b20a9c4db07860eaa01ac3950069050614482ad00d902f611c80bc810b12641a88084826703445bf4131802e006c4d3412f874e1422094c481154504861b3806e8207040c0b34115822a295208fc48314e1045623d8a50821f290c52284191499042e52b847f14a1029e1e080a681b310945c080d90bbd042606681e8813b0eec04e806f00e2188207fc10d01fd03be26f8497048d039e07780e70c3a03ee18780f985de0e2c04040ef890611f42b18a3c81db0c6402440eb87f60f8a074c48314cd039e2418a32814f029c1d540bf961a02fa06fc38d072e2c72007c00f043102f600782fc814f003c17940a5801e0baa005c00f0015028e0078152813b003c13c409b801e064204cc00f01bd025e00782c08123003c0aa408d801e05a2045c00f08bd0216007810e8107003c0ee4081801e06e203bc00f02b101ce007812880e3003c07c406f801e028a036c00f012100ee185834d05dd00de20c8036807308f42c94035810e07e2007c17702f6003c01a805f069e022a007c08d006a00e41e3817702f201b4031808300e203741d8800d0c86003c0ae80a4801f01bc039800f006a134c1ea817702ea00ec207813312ea1064138897e80df003c01c803500da018c0418071011a003431b806f067a1782039c4d300de05e40bb80dd05da0c02007c039006a01b4031808300e2023403384d307aa0034321817902ee037403782ed07620f1c237898302ba0e844b883c9001e0bfa038c4d307aa01dc1e3406d878e01b406780a480db01bc1ab803506da255403883c7005e0f340364071807600d40ba817700e101b60468039013a01b2038c40f026101be04088e9014e00e41e3806f11aa06fc46c80cf079a01c408d88d680e3029c46a83c7079a033c0408083011a00e404e808480df029c0408083006a025c23582d305b601bc1b6808507ca103c0e1803b011a00e41e3834500e6026403880e7071101be269809708d611bc1a78373068a01bc04c807307aa0f92039c3c7068a01cc076817b02ee026a053c2f500760294207808502ea05dc01a813312a210641388964814b134c1ea895480e705ec0bc812100e60fca042c03500ce01b2041c4d3078e05ec0bc802f0149020601a806302ea05dc0988081010606fc1b74071824201c41f7406f82ee0fc41d6807100de1d42041c12f006902061e3803500c601b4207803b0a060d6c1d18081079a2552040c03b078e00bc0468039069601de067895480db00d40ba8177026100ee046806d09a60f1c040803b019e020a01dc03b0072003403b408387aa25d203bc06d0102190c269817702f20f5403b89748103134c1e4861c807701b41e484d30c3a00ea036c94d00da134c0bb817b010a02f428281790102100401c83c7010600d41b68954814b009c200808111e101b6036803502ea05dc052806316bd02961e3817702f213440df80a711e225d401380dd0762) (ReplayFast.packedGroup 6 0x5405781c906c202fc14785c50c5e038c4cf40bf816e28b203dc2e300f502be55f80b71391006e011811d015e106c00d800106be2c04092808901fe0b8c00a8111017e05fc08180f7138102fe05f89bc82ff099c510410385c6022403d40bf8836006c0448a1d05c6044403dc01100f601a2057c0af0112008c08e840b01fd01ee0ad831b00f502be0448023023a03fc17a818b06f2076405780be811f0b8c01c808f002102fe00a8a85151226dc08180b9034205fc05f819e82070f241e681c5142d02be00a8089079602bc08189cc815f022400c80af13b5040e0c080b8815f022454280af008a285a07fc015003a001400081ed06be106c0cc8b07079204444d98a13021a040c07f41ed803a29920b8c58b09be125c127411d804604743088170835707a42fb417189ce125c31e801d14c5047608e8125002a007453c8a6b016e26f2092c2810c5e17ec0c08704823b022400a801d08fa2b044e580b7156501e650c8079043606aa011c023036d035624b863c806707241af8ad70bf60d240b880331335008e011811d011203440f8805b0b1e18dc321812505460d74240847d0ba2282c50483c901a904960f8805b0062106c0cb847d14190476044802301a207b431b828b06be0a8a011c023036d03b624e80ed018a0dd2022c4e7021a0494022820e816311e44f94023823a02240f88165037a008c05841e7890627e208ec029011204740fc80b108fa034402b8029001a18dc14082e501a213cc57c81e7152a092c16a8a9683f303ec04481f6827311f42408aca823b00a40fc8a73023a0ec45ad833d027107e60fa80d100ae00a4006863714ee097c53141f7890629920fac483155107c623e8a02804702dc01141ef89022812058c11d076202c20f3c1e709022ae20f3c2e505aa29aa0f2c483034d078600e8a6683ab139c11b826f041106f624189ee837712044f041b788fa2a320d5c481152106a623e8a9882df139c24d8421008605ba0d3c47d14d1023e11e808e833f0d8c0e487f8833b06445354173890229b2020c3d1008105be0b9816f03f1065e1e58132830b12044f34179890227fa038c9b314d605244f74023804607fa035c3510f2201ac03882ee82d711f453b41678906058a0b2c47d1401058e23e8aaa82bb11f4503415588fa2b0a0a5c483155905260d181bb0549051600e801913ad04ae059812b02a501f626b853900f904b61e2861916b60c1c19e824c82570f2413141278bba05e2010c02101ad03f60e681aa815302a41f640f1835e0cbc18c849d03ea1242075c34b0c960fb2064c4e7047203242f7402f805e0fe2073c31b0c19038e19e815a81c3156c4d082470c91001e1ae800680ef12040ae406580ca01da065c1c702aa0c1c19540818a72135c11d80bd03c208841498387050d01f6292852702d601f411082930101030e59e819e817f056c18d80cb092101ee03d823e81730d8c0e480be80ff0b8c10d8143078a038c1468b5b00fe0042022c0c3036a0112046c217011900ee01d821b03510236184808d0171012e18480b90556090c12b82590095037e12082bc8193058c10240a98bf22dfa03fc07f029502962418a268147120c509409788fa271a048c2990aea0a540c4407383ee17aa032c30b16b900ee086825480370f3412d401780ca12641b5803b00e6005c1808091036e0c1404b804f00ce02941e48489093a037c054801b0192028c06880e1083a2dfc23d801f93e2007c4dd40e1938629644f189f515360d1c13040a389320dac00b8097060206dc052848901be02440338061945e11f451a401b8036039c518401b893a0c141e4830101a229c420e89ef01d6007c0f4401786d6126400b80610145005e078836b00ca049c00b8027004212744d6401781fa11ec51a80fd06d600ec24c807307360afc0de8127019e013c1e4801716fe11fc20e80e11549005e00d8017093a26a2093c36b00761264039839b01fa0afc0de804f0792019450789d1144627ac068841d00362dfc00f849d136103f60548a1300ca27bc0138073007629c40788a33083a03441b5849d0122018415f83c901d503c6033809081d727bc4d989d7002601445bf40e186d61264039839b057e0c041fe82e705e20f9a06fc185052203aa06ec2090512081204dc49905ce0a82039c07301360a0a052c03b06d612640b3407380e6026e01d836b09320c0415f83fd07ba01bc1cb816680e702a453340418446079201dc36b09320b9c01d833506020afc1fe806f072e08a4261403b82f60104095803b06d607bc15f809b034e0372020c36b060a0f6c039403b86d600ec16382d1059e03f4070812d008201ce039830080830dac096849900ca0cd418082bf00de0e5c18a80df098e130c593832d03aa1544020819c81370c041768126807703c41b5809b0076029204dc0f106d61a1404d849905ce049c0b28b40824f0c041c8835881fb0dac32980a481e30dac0f780e101c604b404d814a81d72da40e181fb098d02a61b58562811708e40454041857616340e98553032e11dc10682e901fa0ae4093804109d60512020c2bb0b1a074c0cb8553041a11dc17480fd0572049c08885570a9a14fc02086a701521afa020c1f1057601b42a681970aa6083423b82e90b1a074c25d82e7095214fc220804101d603c207ec0fd0cd20412078c0e30292))) (q (q (ReplayFast.packedGroup 6 0x124171802709320112013ca7f14fa29cc50a89b500b2035a00bc01701f603a200bc03b004a03ec0298017004e0102029c0fb023d009e02c8027019e0282028c20b01022c4a01dc03b02d50116150820a8077009401d80fb01d2010401380cf023e07dc02c80a0807700ec0494041814602f4029403b813a158c18780c702a2077c0b48286804b139c012861101aa298a012c089034e0324024803b14ea28544da8a7314ee29e401380cf042a01641b08061004a07f41388b8113b229f410f805f008100ee06480c700c900e60968218805f006400a821908fa00bc4e5402b85ea2a0c54a802b07960f3454c807d143500ae1b1802b01a607ac02883b115fa2772017c0b5135500b6173849908ed009602a85c300e9008602b80c4803b01240b3401b803a00544e2400d88fa029c0524007817e001c01180fd0185001e0318007001a12042418a9100fe299a006ca53000f0a7c03180c7000e0b0c1598061008a003407d832914ca17dc00d8a6f028a284c01081e8803717c411c819b039a038401d400d800e03ec5284007818e018c1598431017e018400381d3076e17cc0e5823907d600341948a630472031c01686c315b608e4022801b005e061400c8024805f08cc11c821b028609cc14681af1655009601c8a128037023c0178a24801b0edc11c807f163e013c02e820b027200dc00d4007818e001c0068a63018e0094532400d955e2ad455d82a91579001e063807f02da0034105812909022a1c0038a9c801b038c4f180190019038e2408ac681bf004c0cb404580b60112012ca6b000e29ba006ca8b0072288c550835d001a044c0128aa701be270a06bc4190041018e0318b1f01250196187861d03be01943454041879e03cc02080d681c3084412e40d380560d8c1a540bf817e024a01bc3cd019e106409380368197051c09840c58c7e118a060c067163d01f6120807c817f030403f80be818317b409880bf94aa11e452b40b985c22bf418381ce816f00c41b181c9070902d61e28afc81670f0418b40af86a219ea054c1c7031d028620c80a8813f023404f404b84fe012a04fc1dd012502761b28312802f005c0fb409383ca0452047c24913ca006452d408393660054528407b88f22a9203cc187026a0622038c101048501be11881ac805f033c0174069828a08d2002c17d0009019618781db0c9901762408aa480a700ec085400d80b603440064039819e094a00dc481143d00160f28005003600ce0318b1e803700cc0e8801b036d00ce2418039006605ca022c05313b500e600d80e8805b0f2c1e68a2a8037022403080050036005400c801d00060004100802d083600e40d58069008a0b8c591805d079a2ba456d89de80bb2b6c4e84045802a00740a28a1313660f34022804b94da11e45344045818206fc0a1821f0556019402e4039803200e403f816d037500e600a801d028a01144d9402d94ca05b44ed401b8112018401c804b00b60344241802d00d2163c31b801b04a6284c2058a1c805b03ec509802d04d101a6531807f041501960e380cb065602d40ba82b480730224030804b0836016c068848300ca00c42c78197094e190c31b85e9003601a401c823d04ca048c0a6810507921742034ca6f08162a7a032c065041603ec0d3406580fe069a025c48314ca01fc09c404788fa26ba020c14d026d00ee23e80a1152d0016002806104e2050c011c47d09022a5a00dc35d054500360068637054500160118031000a006c272803b00b6029c24180408077001400d8089007501060bc84e5014e0ba416a812b13f900ee27280a703cd008e00d80050076008c0de403b89ca120c05389f6806702cc0a98143043604ba002c005003600ec020804709ca068c01984e5014e120c0ce40478112006c002803b00821394053819103462a1453283630e0a2c240f1404189ca029c0f9403b8076001400d8089019a139405380410346012c02381910296020c116404780ae00a40e48361008e1c12025c4e5014e03340fa8083142d01060668040808f17f42588635013e04640ab4041936a020c4d8403b8036001427280a70076015c0a4819100e211ec54a403b89ca029c02b8191059201c2019c705017217f41e48635075e103c0ab4023813a01941df83bb01c201bc1c9864c800b00cc00d808900820074023835f000a080408882af05ea13940c580a7004600ec509814f009601a453780ef02e2103c2d6406987a2088c08b404b86f2076413d87a6808f010400e801b011213940538a648083006c044804109ca04440538023008e0334051404786be015c01480ea8083006c044820105ea0444011803b142e011c0208a8902e203bc13283f6808f285c1128a848067006c27280a70112006c088818b02ce020c18c849d02760f5c1ee8b59024201bc03480ed074a03140da80470402012c0e080d30125008e27282e9002204f4034806f063a031411f401b8036057400d8023002a26b400d8023003a02244f7815b0c460cf41d8815f063618640f7401b8036008c00a89b90036008c0f0840b0046006c03d808903c2062c0ec82f506f200cc540835f02222a4c547808f03aa01e40e481610a5100ce0448a8100060d7c0ad833d064a18bc0198a8e80f7006c01181e108160224011801b03c20054088807b00fe0a1203dc11100f602bc05b8ac4815f) (ReplayFast.packedGroup 5 0x3c02580038006001405f82130005001e26c83c50c3219cc10e86788007075c004817d0006001a004c01b002e008a003c01d0566062c00e8007001211cc10b82e300d601e412883b10022019c54d8a8d13e2007c4dd8a3513ba004c00a401d81f606e417182cd003a29dc54d8a8d15062a644dd8031083200445bd8adb009e28d406f89dc803b06e407d8a7715362a3454189f1027e2a62004c2170011006e52a80038036000c05f40078372085c00e8186800700640018021000d00260d28206800f00640584003831a001c07d807b016200cc5968479143e28dc0018a7a800f063403d800701f60b8c0dc8217094a06240d080b100222dec56d804f00e601e401a820304a2036c10f83b101ea11e40048a8716f20f7c31d835b0bf602a40554009801203440c98a4b1482043c2fe83cb02b100861718700803b05ec0d88217031201e403981c301b6080c163810d00e1006e05f8021003206340148019004a025407d8b2d003a006c23c8aa314f626fc1e580b7153a02144f0801300820ce451b40258032063419080fb003211e4551802514f500860dc80be803b056c01e80870099006e03d8019878a1864339821d0916024428540078366039a000c0070001005e1e2821b019601fa00ac0d1004100360eb80928007016c01b4001817e005c0de8003000213a4016801b01260a2c083802280070004001822709d20032001c001030606a400d80010006027c07283d104b6103c1224003890611f400180171565000e00d83d10002000c00a8423016629a200aca6907a202bc00a8a950456189c31484810d0e125401f821f017609941da840f00862a5a00acacd002a29244f480190211000e06c809902de013c0018a3314d60334069401b8906000423e809f09d2029c555401783ae00062418000802b18b4115400382f601a2000c093002e006c0248015008e00540018001005e0d7c01c401b836e005c17a801b003a138c11d863d00de02b419d820901ba0504036819505620c44292848b090e03e4264401d84f2005c00d801d05c6102c01184dd08ee022c0138a23144204fc50b4027819e0f3408d828a803b026c011401b802e006c00e4025950e04fc552401d84f211f40118a8304ee02f402c81771435006e00d801d08fa09ac05e89ec803b005c13580b90261006e00b801b019e034423e801d017a28442f68130803b030403b401b81120c8423e802b0045005e00b8025004e007400d4027802a012404b402581f6005c0788082802f005c0b2801701f609f200bc01702aa005c012816305c60142012c0170076009401381668083015c20e8132804f009c05e820a804f)) (q (ReplayFast.packedGroup 1 0x4006800314be0024003800e800300340058000801300340be800100120bda006c08d0019001e23c8a61000e0062007c001149d00260018092800b) (ReplayFast.packedGroup 0 0x3800500020a740014007853e000e0048001000629740028a508007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17923 : (runProg 6 (evenMask 217) (s17923,get4 s17923 0) p17923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h73 h74 h85 h89 h110 h111 h115 h116 h118
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s17923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5453,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u89 Z1281 89),(R Z7140 u118 118),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2275 112),Z3510⟩,⟨⟨Z283,Z5813,Z283,Z283⟩,⟨(R u32 Z1532 32),(R (R Z7660 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3863⟩,⟨⟨(R Z561 u73 73),Z6156,(R Z561 u73 73),(R Z561 u73 73)⟩,(R (R Z1814 u67 67) u115 115),Z2991,Z4875⟩,⟨⟨(R u50 Z899 50),Z6600,(R u50 Z899 50),(R u50 Z899 50)⟩,(R u48 Z2044 48),Z3222,Z5161⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5537,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1370,(R (R Z7341 u21 21) u85 85),Z1370,Z1370⟩,Z2338,Z3619⟩,⟨⟨Z329,Z5871,Z329,Z329⟩,⟨(R u32 Z1576 32),(R (R Z7684 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2748,Z4124⟩,⟨⟨Z640,Z6314,Z640,Z640⟩,Z1871,Z3044,Z5028⟩,⟨⟨Z989,Z6704,Z989,Z989⟩,(R (R Z2107 u33 33) u57 57),(R u112 (R u96 Z3309 96) 112),Z5216⟩⟩,⟨⟨⟨Z186,Z5658,Z186,Z186⟩,⟨Z1406,Z7458,Z1406,Z1406⟩,(R u48 Z2363 48),Z3704⟩,⟨⟨Z380,Z6020,Z380,Z380⟩,⟨(R u32 Z1629 32),(R Z7771 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2833,Z4620⟩,⟨⟨(R Z694 u10 10),(R (R Z6404 u21 21) u85 85),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1931,Z3108,Z5068⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z6827 u21 21) u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u74 Z2171 74),Z3375,Z5264⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5743,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1452 96),(R (R Z7575 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2466 48),Z3820⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6094,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u96 Z1658 96),(R u113 Z2933 113),Z4773⟩,⟨⟨Z771,(R (R Z6484 u21 21) u85 85),Z771,Z771⟩,Z1993,Z3154,Z5122⟩,⟨⟨(R u32 Z1209 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2235,Z3434,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5476,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),(R Z7163 u118 118),(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,(R u112 Z2285 112),Z3536⟩,⟨⟨Z293,Z5834,Z293,Z293⟩,⟨(R u96 Z1546 96),(R (R Z7665 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u116 Z2673 116),Z3874⟩,⟨⟨Z590,Z6166,Z590,Z590⟩,Z1822,(R Z2997 u114 114),Z4904⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6620,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u48 Z2050 48),Z3235,Z5178⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5562,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u89 Z1388 89),Z7358,(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R (R Z2342 u110 110) u111 111),Z3647⟩,⟨⟨(R Z349 u67 67),Z5951,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1582 32),Z7733,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2787,Z4172⟩,⟨⟨Z652,(R Z6332 u118 118),Z652,Z652⟩,(R (R Z1897 u33 33) u53 53),(R Z3050 u115 115),Z5056⟩,⟨⟨(R u116 Z1019 116),(R (R Z6719 u21 21) u85 85),(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z2130,Z3321,Z5230⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5693,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),(R Z7482 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2404 48),Z3712⟩,⟨⟨Z404,Z6044,Z404,Z404⟩,⟨(R u96 Z1645 96),(R Z7808 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2838 u115 115),Z4733⟩,⟨⟨(R u74 Z703 74),(R (R Z6454 u21 21) u85 85),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1946,(R (R Z3131 u53 53) u57 57),Z5072⟩,⟨⟨Z1167,Z6856,Z1167,Z1167⟩,Z2189,Z3388,Z5272⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5748,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1482,(R (R (R Z7647 u21 21) u85 85) u118 118),Z1482,Z1482⟩,(R u112 Z2482 112),Z3828⟩,⟨⟨Z517,(R (R Z6122 u21 21) u85 85),Z517,Z517⟩,(R u113 (R u65 Z1705 65) 113),(R u113 (R u89 Z2939 89) 113),Z4799⟩,⟨⟨(R Z775 u111 111),Z6536,(R Z775 u111 111),(R Z775 u111 111)⟩,Z2010,Z3158,Z5138⟩,⟨⟨(R u32 Z1218 32),(R Z7030 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2240 u111 111),Z3445,Z5312⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5480,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u89 Z1337 89),(R Z7302 u118 118),(R u89 Z1337 89),(R u89 Z1337 89)⟩,Z2305,Z3572⟩,⟨⟨(R Z298 u66 66),Z5849,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1556 96),(R (R Z7670 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3878⟩,⟨⟨Z618,(R Z6274 u118 118),Z618,Z618⟩,Z1848,Z3018,Z4916⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z6646,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R u112 Z2067 112),(R Z3262 u111 111),Z5186⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5583,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1395,Z7401,Z1395,Z1395⟩,(R Z2347 u111 111),Z3665⟩,⟨⟨Z357,Z5968,Z357,Z357⟩,⟨(R u96 Z1602 96),Z7741,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2807,Z4440⟩,⟨⟨(R Z666 u73 73),(R (R Z6356 u21 21) u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1906,Z3056,Z5060⟩,⟨⟨Z1027,(R (R Z6767 u21 21) u85 85),Z1027,Z1027⟩,Z2136,Z3326,Z5253⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1431 32),(R (R Z7502 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2409 48),Z3756⟩,⟨⟨(R u1 Z424 1),Z6062,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1649 96),(R Z2865 u52 52),Z4751⟩,⟨⟨Z736,(R (R Z6462 u21 21) u85 85),Z736,Z736⟩,Z1957,Z3143,Z5094⟩,⟨⟨Z1191,(R (R Z6920 u21 21) u85 85),Z1191,Z1191⟩,Z2209,Z3395,Z5283⟩⟩,⟨⟨⟨Z263,Z5785,Z263,Z263⟩,⟨(R u89 Z1511 89),(R (R Z7651 u21 21) u85 85),(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u112 (R (R Z2487 u110 110) u111 111) 112),Z3832⟩,⟨⟨Z531,Z6134,Z531,Z531⟩,(R (R Z1762 u66 66) u114 114),Z2959,Z4812⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6570,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z2024 u111 111),Z3175,Z5142⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7113 u21 21) u85 85) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2254 48),Z3455,Z5389⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5501,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u89 Z1342 89),(R (R Z7336 u21 21) u85 85),(R u89 Z1342 89),(R u89 Z1342 89)⟩,Z2312,Z3615⟩,⟨⟨Z309,Z5864,Z309,Z309⟩,⟨(R u96 Z1560 96),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2719 113),Z3883⟩,⟨⟨Z631,Z6288,Z631,Z631⟩,(R u116 Z1854 116),Z3032,Z4957⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6688 u118 118),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u112 Z2074 112),(R u48 (R u32 Z3283 32) 48),Z5203⟩⟩,⟨⟨⟨Z158,Z5613,Z158,Z158⟩,⟨(R u89 Z1400 89),Z7445,(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u48 Z2352 48),Z3672⟩,⟨⟨Z372,Z5994,Z372,Z372⟩,⟨(R u96 Z1606 96),(R Z7760 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2821,Z4508⟩,⟨⟨Z671,Z6396,Z671,Z671⟩,Z1922,(R u116 Z3080 116),Z5064⟩,⟨⟨Z1095,(R (R Z6822 u21 21) u85 85),Z1095,Z1095⟩,(R Z2162 u10 10),Z3333,Z5260⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5724,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1445 96),(R (R Z7511 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2458 48),Z3761⟩,⟨⟨(R u74 Z504 74),Z6074,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1654 96),(R u113 Z2924 113),Z4762⟩,⟨⟨Z741,(R (R (R Z6474 u21 21) u85 85) u118 118),Z741,Z741⟩,(R (R Z1976 u110 110) u118 118),Z3150,Z5104⟩,⟨⟨(R Z1197 u85 85),(R (R Z6973 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2219,Z3427,Z5290⟩⟩,⟨⟨⟨Z276,Z5801,Z276,Z276⟩,⟨(R u32 Z1521 32),(R (R Z7656 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u50 (R u49 Z2527 49) 50),Z3859⟩,⟨⟨Z548,Z6142,Z548,Z548⟩,(R (R Z1789 u33 33) u51 51),Z2979,Z4848⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6588,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R Z2029 u111 111),Z3182,Z5146⟩,⟨⟨(R u96 Z1241 96),Z7129,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2261 48),Z3465,Z5423⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5455,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z7147 u118 118),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u112 Z2279 112),Z3512⟩,⟨⟨Z287,Z5815,Z287,Z287⟩,⟨(R u32 Z1533 32),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u50 (R u49 Z2532 49) 50),Z3864⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6158,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R Z1815 u67 67) u115 115),(R Z2993 u114 114),Z4879⟩,⟨⟨Z920,Z6602,Z920,Z920⟩,(R u48 Z2045 48),Z3228,Z5163⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5540,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,(R (R Z7342 u21 21) u85 85),Z1380,Z1380⟩,Z2339,Z3620⟩,⟨⟨Z341,Z5872,Z341,Z341⟩,⟨(R u32 Z1578 32),(R (R Z7685 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2749,Z4140⟩,⟨⟨Z644,Z6318,Z644,Z644⟩,Z1873,(R Z3046 u115 115),Z5030⟩,⟨⟨Z992,Z6708,Z992,Z992⟩,(R (R Z2108 u33 33) u57 57),(R u112 (R u96 Z3310 96) 112),Z5217⟩⟩,⟨⟨⟨Z187,Z5679,Z187,Z187⟩,⟨Z1411,Z7465,Z1411,Z1411⟩,(R u48 Z2364 48),Z3706⟩,⟨⟨Z391,Z6024,Z391,Z391⟩,⟨(R u32 Z1636 32),(R Z7777 u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2834 u115 115),Z4676⟩,⟨⟨Z695,Z6412,Z695,Z695⟩,Z1934,Z3109,Z5069⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z6828 u21 21) u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u74 Z2172 74),Z3380,Z5265⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5744,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1457 96),(R (R Z7643 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2467 48),Z3821⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6096,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 (R u89 Z2934 89) 113),Z4775⟩,⟨⟨(R Z772 u111 111),(R (R Z6488 u21 21) u85 85),(R Z772 u111 111),(R Z772 u111 111)⟩,Z1996,Z3155,Z5127⟩,⟨⟨(R u32 Z1210 32),(R (R Z6981 u21 21) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2236 u111 111),Z3436,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5477,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z7164 u118 118),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u112 Z2286 112),Z3563⟩,⟨⟨(R Z294 u66 66),Z5837,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1547 96),(R (R Z7666 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u116 Z2674 116),Z3875⟩,⟨⟨(R Z591 u10 10),Z6168,(R Z591 u10 10),(R Z591 u10 10)⟩,Z1845,(R Z2998 u114 114),Z4906⟩,⟨⟨Z936,Z6622,Z936,Z936⟩,(R u112 Z2058 112),Z3248,Z5183⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5564,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u89 Z1389 89),Z7360,(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R (R Z2343 u110 110) u111 111),Z3649⟩,⟨⟨(R Z351 u67 67),Z5954,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1599 96),(R Z7736 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2795,Z4212⟩,⟨⟨Z653,Z6340,Z653,Z653⟩,Z1899,(R Z3051 u115 115),Z5057⟩,⟨⟨(R u116 Z1022 116),(R Z6726 u118 118),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R Z2133 u73 73),Z3323,Z5236⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5697,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),Z7486,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2405 48),Z3716⟩,⟨⟨Z405,Z6046,Z405,Z405⟩,⟨(R u96 Z1646 96),(R Z7809 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2840,Z4736⟩,⟨⟨(R Z721 u110 110),(R (R Z6456 u21 21) u85 85),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1950,Z3133,Z5077⟩,⟨⟨(R Z1172 u21 21),(R Z6858 u118 118),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2203,Z3392,Z5277⟩⟩,⟨⟨⟨Z247,Z5749,Z247,Z247⟩,⟨(R Z1489 u25 25),(R (R Z7648 u21 21) u85 85),(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u112 Z2483 112),Z3829⟩,⟨⟨Z518,(R (R Z6124 u21 21) u85 85),Z518,Z518⟩,Z1712,Z2946,Z4804⟩,⟨⟨Z777,(R Z6552 u118 118),Z777,Z777⟩,Z2015,Z3163,Z5139⟩,⟨⟨(R u32 Z1219 32),(R (R Z7056 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R Z2241 u111 111),Z3446,Z5332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5484,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u89 (R u74 Z1339 74) 89),(R (R Z7333 u21 21) u85 85),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,Z2308,Z3589⟩,⟨⟨(R Z299 u66 66),Z5852,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1557 96),(R (R Z7671 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3879⟩,⟨⟨Z621,(R Z6276 u118 118),Z621,Z621⟩,(R u116 Z1850 116),(R (R Z3025 u51 51) u57 57),Z4926⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6680 u118 118),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R u112 Z2070 112),Z3264,Z5189⟩⟩,⟨⟨⟨Z141,Z5586,Z141,Z141⟩,⟨(R u89 Z1397 89),(R (R Z7424 u21 21) u85 85),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u48 Z2349 48),Z3666⟩,⟨⟨Z359,Z5974,Z359,Z359⟩,⟨(R u96 Z1603 96),(R Z7743 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2813 u51 51) u53 53),Z4444⟩,⟨⟨(R Z667 u73 73),Z6364,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1912,Z3075,Z5061⟩,⟨⟨(R u116 Z1031 116),(R (R Z6819 u21 21) u85 85),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2144,Z3327,Z5257⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5712,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1432 32),(R (R Z7505 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2410 48),Z3758⟩,⟨⟨(R u74 Z497 74),Z6064,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1650 96),(R Z2866 u52 52),Z4754⟩,⟨⟨Z737,(R (R Z6464 u21 21) u85 85),Z737,Z737⟩,(R (R Z1971 u110 110) u118 118),Z3145,Z5097⟩,⟨⟨Z1193,(R (R Z6947 u21 21) u85 85),Z1193,Z1193⟩,Z2211,Z3397,Z5284⟩⟩,⟨⟨⟨Z267,Z5792,Z267,Z267⟩,⟨(R Z1516 u85 85),(R (R Z7652 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u113 Z2515 113),Z3854⟩,⟨⟨Z538,Z6136,Z538,Z538⟩,(R (R Z1763 u66 66) u114 114),Z2962,Z4817⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6572,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2025 u111 111),Z3176,Z5143⟩,⟨⟨(R u96 Z1235 96),(R (R Z7115 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2255 48),Z3456,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5502,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u89 (R u74 Z1343 74) 89),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,Z2313,Z3616⟩,⟨⟨Z310,Z5865,Z310,Z310⟩,⟨(R u32 Z1573 32),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2724 113),Z3884⟩,⟨⟨Z633,Z6290,Z633,Z633⟩,(R u116 Z1860 116),Z3035,Z4971⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6696,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2083,(R u48 (R u32 Z3284 32) 48),Z5211⟩⟩,⟨⟨⟨Z159,Z5624,Z159,Z159⟩,⟨(R u89 Z1401 89),Z7446,(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u48 Z2360 48),Z3699⟩,⟨⟨Z377,Z5998,Z377,Z377⟩,⟨(R u96 Z1607 96),Z7765,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2822,Z4512⟩,⟨⟨Z679,Z6398,Z679,Z679⟩,Z1923,(R u116 Z3087 116),Z5065⟩,⟨⟨Z1114,(R (R (R Z6824 u21 21) u85 85) u118 118),Z1114,Z1114⟩,Z2164,Z3335,Z5261⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5727,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1446 96),Z7523,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2461 48),Z3762⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6076,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u96 Z1655 96),(R u113 Z2927 113),Z4763⟩,⟨⟨Z742,(R (R (R Z6476 u21 21) u85 85) u118 118),Z742,Z742⟩,Z1977,Z3151,Z5106⟩,⟨⟨(R Z1198 u85 85),(R (R Z6974 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2224,Z3430,Z5293⟩⟩,⟨⟨⟨Z277,Z5807,Z277,Z277⟩,⟨(R u32 Z1522 32),(R (R Z7657 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u50 (R u49 Z2528 49) 50),Z3860⟩,⟨⟨Z557,Z6144,Z557,Z557⟩,(R (R Z1791 u33 33) u51 51),Z2984,Z4854⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6594,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2035 48),Z3184,Z5147⟩,⟨⟨(R u96 Z1242 96),(R Z7132 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2269 112),Z3500,Z5427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5459,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z7149,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,(R u112 Z2280 112),Z3514⟩,⟨⟨Z288,Z5816,Z288,Z288⟩,⟨(R u32 Z1534 32),(R (R Z7663 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u116 Z2671 116),Z3868⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6160,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R Z1817 u67 67) u115 115),(R Z2994 u114 114),Z4900⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6616,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u48 Z2047 48),Z3233,Z5164⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5541,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1381 u25 25),Z7354,(R Z1381 u25 25),(R Z1381 u25 25)⟩,Z2340,Z3644⟩,⟨⟨(R Z347 u67 67),Z5883,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1580 32),(R (R Z7686 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2750,Z4144⟩,⟨⟨Z647,Z6320,Z647,Z647⟩,(R (R Z1894 u33 33) u53 53),(R Z3047 u115 115),Z5042⟩,⟨⟨(R Z1014 u52 52),Z6710,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R (R Z2109 u33 33) u57 57),Z3319,Z5224⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5686,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1414 32),Z7471,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2402 48),Z3708⟩,⟨⟨Z392,Z6026,Z392,Z392⟩,⟨(R u32 Z1642 32),Z7778,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2835 u115 115),Z4720⟩,⟨⟨(R Z697 u10 10),(R Z6432 u118 118),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1937,Z3115,Z5070⟩,⟨⟨(R Z1147 u118 118),Z6839,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u74 Z2182 74),Z3384,Z5266⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5745,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1466,(R (R Z7644 u21 21) u85 85),Z1466,Z1466⟩,(R u48 Z2471 48),Z3823⟩,⟨⟨Z512,Z6100,Z512,Z512⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2936 113),Z4778⟩,⟨⟨(R Z773 u111 111),(R (R Z6490 u21 21) u85 85),(R Z773 u111 111),(R Z773 u111 111)⟩,Z2004,Z3156,Z5133⟩,⟨⟨(R u32 Z1215 32),Z6993,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2237 u111 111),Z3437,Z5306⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5478,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1333 u10 10),(R Z7165 u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2287 112),Z3564⟩,⟨⟨(R Z295 u66 66),Z5845,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1548 96),(R (R (R Z7668 u21 21) u85 85) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3876⟩,⟨⟨(R u74 Z593 74),(R (R Z6246 u21 21) u85 85),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1846,Z2999,Z4910⟩,⟨⟨(R Z957 u17 17),(R Z6636 u118 118),(R Z957 u17 17),(R Z957 u17 17)⟩,(R u112 Z2061 112),(R Z3260 u111 111),Z5184⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5580,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u89 Z1390 89),Z7363,(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R (R Z2344 u110 110) u111 111),Z3651⟩,⟨⟨Z354,Z5956,Z354,Z354⟩,⟨(R u96 Z1600 96),Z7737,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2796,Z4236⟩,⟨⟨Z658,Z6342,Z658,Z658⟩,Z1900,Z3052,Z5058⟩,⟨⟨(R u116 Z1024 116),(R (R Z6736 u21 21) u85 85),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R Z2134 u73 73),Z3324,Z5242⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5704,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1426 32),Z7487,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2407 48),Z3719⟩,⟨⟨(R u1 Z417 1),(R (R Z6054 u21 21) u85 85),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1647 96),(R Z7845 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2862 u52 52),Z4742⟩,⟨⟨Z724,(R (R Z6458 u21 21) u85 85),Z724,Z724⟩,Z1951,Z3134,Z5083⟩,⟨⟨Z1180,Z6859,Z1180,Z1180⟩,Z2204,Z3393,Z5279⟩⟩,⟨⟨⟨Z261,Z5752,Z261,Z261⟩,⟨(R u89 Z1499 89),(R (R Z7649 u21 21) u85 85),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2484 112),Z3830⟩,⟨⟨Z519,Z6130,Z519,Z519⟩,Z1749,(R u50 Z2957 50),Z4805⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6560,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2016,Z3166,Z5140⟩,⟨⟨(R u32 Z1221 32),(R Z7063 u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2248 48),Z3452,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5487,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u89 Z1340 89),(R (R Z7334 u21 21) u85 85),(R u89 Z1340 89),(R u89 Z1340 89)⟩,Z2310,Z3613⟩,⟨⟨Z300,Z5859,Z300,Z300⟩,⟨(R u96 Z1558 96),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u116 (R Z2680 u114 114) 116),Z3880⟩,⟨⟨Z622,Z6282,Z622,Z622⟩,Z1851,Z3028,Z4931⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6684 u118 118),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R u112 Z2071 112),(R u48 (R u32 Z3274 32) 48),Z5192⟩⟩,⟨⟨⟨Z146,Z5597,Z146,Z146⟩,⟨(R u89 Z1398 89),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u89 Z1398 89),(R u89 Z1398 89)⟩,(R u48 Z2350 48),Z3668⟩,⟨⟨Z360,(R (R Z5982 u21 21) u85 85),Z360,Z360⟩,⟨(R u96 Z1604 96),Z7747,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2815,Z4456⟩,⟨⟨(R Z669 u73 73),Z6368,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1918,(R Z3077 u52 52),Z5062⟩,⟨⟨(R u116 Z1034 116),(R (R Z6820 u21 21) u85 85),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R Z2158 u10 10),Z3328,Z5258⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5721,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1440 96),(R (R (R Z7507 u21 21) u85 85) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2411 48),Z3759⟩,⟨⟨(R u74 Z498 74),Z6066,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1651 96),(R Z2890 u118 118),Z4757⟩,⟨⟨Z738,(R (R Z6466 u21 21) u85 85),Z738,Z738⟩,(R Z1972 u110 110),Z3146,Z5101⟩,⟨⟨(R Z1195 u85 85),Z6951,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2212,Z3399,Z5287⟩⟩,⟨⟨⟨Z270,Z5794,Z270,Z270⟩,⟨Z1519,(R (R Z7653 u21 21) u85 85),Z1519,Z1519⟩,(R u113 Z2516 113),Z3855⟩,⟨⟨Z544,Z6138,Z544,Z544⟩,Z1765,Z2965,Z4818⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6574,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R Z2027 u111 111),Z3177,Z5144⟩,⟨⟨(R u96 Z1236 96),(R (R Z7117 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2259 48),Z3460,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5505,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u74 Z1353 74),(R (R Z7339 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2314,Z3617⟩,⟨⟨Z320,Z5868,Z320,Z320⟩,⟨(R u32 Z1574 32),(R (R Z7682 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2731 u85 85) u118 118),Z3885⟩,⟨⟨Z634,(R (R Z6302 u21 21) u85 85),Z634,Z634⟩,(R u116 Z1863 116),Z3037,Z5001⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6698,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R (R Z2104 u33 33) u57 57),(R u112 (R u96 Z3300 96) 112),Z5213⟩⟩,⟨⟨⟨Z184,Z5649,Z184,Z184⟩,⟨(R u89 Z1402 89),(R Z7448 u118 118),(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u48 Z2361 48),Z3701⟩,⟨⟨Z378,Z6004,Z378,Z378⟩,⟨(R u32 Z1627 32),Z7768,(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2823,Z4536⟩,⟨⟨Z680,Z6400,Z680,Z680⟩,Z1924,Z3101,Z5066⟩,⟨⟨Z1121,(R (R Z6825 u21 21) u85 85),Z1121,Z1121⟩,(R u74 Z2166 74),Z3337,Z5262⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1450 96),(R (R Z7568 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2462 48),Z3763⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6084 u118 118),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u96 Z1656 96),(R u113 (R u89 Z2928 89) 113),Z4767⟩,⟨⟨Z748,(R (R Z6478 u21 21) u85 85),Z748,Z748⟩,Z1989,Z3152,Z5107⟩,⟨⟨Z1199,(R (R (R Z6977 u21 21) u85 85) u118 118),Z1199,Z1199⟩,Z2229,Z3432,Z5298⟩⟩,⟨⟨⟨Z281,Z5809,Z281,Z281⟩,⟨(R u32 Z1523 32),(R (R Z7658 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u50 (R u49 Z2529 49) 50),Z3861⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6150 u118 118),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1796,Z2985,Z4868⟩,⟨⟨Z883,Z6596,Z883,Z883⟩,(R u48 Z2038 48),(R (R Z3208 u110 110) u118 118),Z5152⟩,⟨⟨(R u96 Z1244 96),Z7133,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2273 112),Z3505,Z5429⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5473,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R Z7153 u118 118),(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,(R u112 Z2281 112),Z3528⟩,⟨⟨Z289,Z5833,Z289,Z289⟩,⟨(R u32 Z1535 32),(R (R Z7664 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 Z2672 116),Z3869⟩,⟨⟨(R Z588 u10 10),Z6162,(R Z588 u10 10),(R Z588 u10 10)⟩,Z1818,(R Z2996 u114 114),Z4903⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6618,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2048 48),Z3234,Z5167⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5555,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1383 u25 25),(R Z7357 u118 118),(R Z1383 u25 25),(R Z1383 u25 25)⟩,Z2341,Z3645⟩,⟨⟨(R Z348 u67 67),(R Z5934 u118 118),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1581 32),(R (R Z7687 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2754,Z4148⟩,⟨⟨Z648,Z6322,Z648,Z648⟩,(R (R Z1896 u33 33) u53 53),(R Z3049 u115 115),Z5053⟩,⟨⟨(R Z1015 u52 52),Z6717,(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2110,Z3320,Z5227⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5692,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R Z7480 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2403 48),Z3710⟩,⟨⟨Z403,Z6040,Z403,Z403⟩,⟨(R u96 Z1643 96),Z7795,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2836 u115 115),Z4732⟩,⟨⟨(R u74 Z702 74),Z6446,(R u74 Z702 74),(R u74 Z702 74)⟩,Z1943,Z3121,Z5071⟩,⟨⟨Z1148,(R Z6851 u118 118),Z1148,Z1148⟩,(R Z2183 u110 110),Z3385,Z5267⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5746,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1476,(R (R Z7645 u21 21) u85 85),Z1476,Z1476⟩,(R u112 Z2481 112),Z3827⟩,⟨⟨Z513,Z6110,Z513,Z513⟩,(R u113 (R u65 Z1704 65) 113),(R u113 (R u89 Z2937 89) 113),Z4779⟩,⟨⟨(R Z774 u111 111),(R (R Z6492 u21 21) u85 85),(R Z774 u111 111),(R Z774 u111 111)⟩,Z2009,Z3157,Z5137⟩,⟨⟨(R u32 Z1216 32),Z6998,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R Z2238 u111 111),Z3439,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5479,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u89 (R u74 Z1336 74) 89),(R (R Z7295 u21 21) u85 85),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,Z2295,Z3566⟩,⟨⟨(R Z296 u66 66),Z5846,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1549 96),(R (R Z7669 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3877⟩,⟨⟨Z616,(R (R Z6248 u21 21) u85 85),Z616,Z616⟩,(R u116 Z1847 116),Z3009,Z4912⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6644,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u112 Z2064 112),(R Z3261 u111 111),Z5185⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5582,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1394,(R (R Z7399 u21 21) u85 85),Z1394,Z1394⟩,(R (R Z2345 u110 110) u111 111),Z3663⟩,⟨⟨Z356,Z5958,Z356,Z356⟩,⟨(R u96 Z1601 96),Z7740,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2797,Z4320⟩,⟨⟨(R Z665 u73 73),(R (R Z6354 u21 21) u85 85),(R Z665 u73 73),(R Z665 u73 73)⟩,Z1905,Z3055,Z5059⟩,⟨⟨(R u116 Z1025 116),(R Z6743 u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R Z2135 u73 73),Z3325,Z5247⟩⟩,⟨⟨⟨Z194,Z5706,Z194,Z194⟩,⟨(R u32 Z1430 32),(R (R Z7489 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2408 48),Z3724⟩,⟨⟨(R u1 Z421 1),(R (R Z6056 u21 21) u85 85),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1648 96),Z2864,Z4745⟩,⟨⟨Z735,(R (R Z6460 u21 21) u85 85),Z735,Z735⟩,Z1954,Z3141,Z5093⟩,⟨⟨Z1181,Z6866,Z1181,Z1181⟩,Z2205,Z3394,Z5281⟩⟩,⟨⟨⟨Z262,Z5760,Z262,Z262⟩,⟨(R u89 Z1505 89),(R (R Z7650 u21 21) u85 85),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2485 112),Z3831⟩,⟨⟨Z522,Z6132,Z522,Z522⟩,(R (R Z1761 u66 66) u114 114),Z2958,Z4807⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6564,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2019,Z3167,Z5141⟩,⟨⟨(R u96 Z1229 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2249 48),Z3454,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5499,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u89 (R u74 Z1341 74) 89),(R (R Z7335 u21 21) u85 85),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,Z2311,Z3614⟩,⟨⟨Z308,Z5862,Z308,Z308⟩,⟨(R u96 Z1559 96),(R (R (R Z7679 u21 21) u85 85) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2718 113),Z3881⟩,⟨⟨Z628,Z6284,Z628,Z628⟩,(R u116 Z1852 116),Z3031,Z4932⟩,⟨⟨Z967,(R Z6686 u118 118),Z967,Z967⟩,(R u112 Z2073 112),(R u48 (R u32 Z3280 32) 48),Z5197⟩⟩,⟨⟨⟨Z152,Z5603,Z152,Z152⟩,⟨(R u89 Z1399 89),(R (R Z7431 u21 21) u85 85),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u48 Z2351 48),Z3670⟩,⟨⟨Z366,Z5992,Z366,Z366⟩,⟨(R u96 Z1605 96),Z7753,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2817,Z4464⟩,⟨⟨(R Z670 u73 73),(R Z6384 u118 118),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1920,(R Z3078 u52 52),Z5063⟩,⟨⟨Z1036,(R (R Z6821 u21 21) u85 85),Z1036,Z1036⟩,(R Z2159 u10 10),Z3331,Z5259⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5723,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1444 96),(R (R Z7509 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2457 48),Z3760⟩,⟨⟨(R u74 Z501 74),Z6070,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1653 96),(R u113 Z2921 113),Z4760⟩,⟨⟨Z740,(R (R Z6468 u21 21) u85 85),Z740,Z740⟩,(R (R Z1974 u110 110) u118 118),Z3147,Z5103⟩,⟨⟨(R Z1196 u85 85),(R (R Z6972 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2217,Z3424,Z5288⟩⟩,⟨⟨⟨Z275,Z5797,Z275,Z275⟩,⟨(R u32 Z1520 32),(R (R (R Z7655 u21 21) u85 85) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3858⟩,⟨⟨Z545,Z6140,Z545,Z545⟩,(R (R Z1788 u33 33) u51 51),Z2978,Z4834⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6584 u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R Z2028 u111 111),Z3181,Z5145⟩,⟨⟨(R u96 Z1238 96),Z7128,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2260 48),Z3462,Z5422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5508,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1360,(R (R Z7340 u21 21) u85 85),Z1360,Z1360⟩,Z2315,Z3618⟩,⟨⟨Z326,Z5870,Z326,Z326⟩,⟨(R u32 Z1575 32),(R (R Z7683 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u50 Z2745 50),Z3886⟩,⟨⟨Z639,(R (R Z6304 u21 21) u85 85),Z639,Z639⟩,Z1866,Z3041,Z5007⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6700,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R Z2105 u33 33),(R u112 (R u96 Z3306 96) 112),Z5214⟩⟩,⟨⟨⟨Z185,Z5652,Z185,Z185⟩,⟨Z1403,Z7452,Z1403,Z1403⟩,(R u48 Z2362 48),Z3703⟩,⟨⟨Z379,(R Z6012 u118 118),Z379,Z379⟩,⟨(R u32 Z1628 32),Z7769,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2828,Z4548⟩,⟨⟨(R Z692 u10 10),(R (R Z6402 u21 21) u85 85),(R Z692 u10 10),(R Z692 u10 10)⟩,Z1930,Z3105,Z5067⟩,⟨⟨(R Z1142 u85 85),(R (R Z6826 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2170,Z3339,Z5263⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5738,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1451 96),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2465 48),Z3764⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z6092,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u96 Z1657 96),(R u113 Z2930 113),Z4769⟩,⟨⟨Z749,(R (R Z6480 u21 21) u85 85),Z749,Z749⟩,Z1990,Z3153,Z5110⟩,⟨⟨(R Z1200 u85 85),(R (R Z6978 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2230,Z3433,Z5303⟩⟩,⟨⟨⟨Z282,Z5810,Z282,Z282⟩,⟨(R u32 Z1531 32),(R (R Z7659 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u50 (R u49 Z2530 49) 50),Z3862⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6152 u118 118),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R Z1812 u115 115),Z2988,Z4870⟩,⟨⟨Z895,Z6598,Z895,Z895⟩,(R u48 Z2039 48),(R (R Z3210 u110 110) u118 118),Z5157⟩,⟨⟨(R u96 Z1245 96),Z7134,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2274 112),Z3506,Z5430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17923 ok17923)
