import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s28865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 57349) (lf 57349)) (node (lf 129754989985965) (lf 7822347312344609701912) (lf 129754989985965) (lf 129754989985965)) (node (lf 130306960629963) (lf 9372081008709192351820) (lf 130306960629963) (lf 130306960629963)) (node (lf 1925323) (lf 90170288537626) (lf 1925323) (lf 1925323))) (node (node (lf 113809185431691) (lf 3309947) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639127) (lf 9298086840443081441308) (lf 12416639127) (lf 12416639127)) (node (lf 134705007206611) (lf 13288611910) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675407239156768820) (lf 7748371179367729233934) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14563877015) (lf 5756068777307456864272) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 7379472340983537303592) (lf 1564735) (lf 1564735)) (node (lf 121510733439179) (lf 1157532867514368038) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 9002749782979330211866) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1351717) (lf 8855148807692109463576) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 7379508373079091216430) (lf 125908377247941) (lf 125908377247941)) (node (lf 778321) (lf 5534662808028219293704) (lf 778321) (lf 778321)) (node (lf 3375385) (lf 8707755023276515573828) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 3288719401) (lf 6346391615862070296604) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 141298384551969) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823917) (lf 107763280150566) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090458612408328) (lf 878287698908119056) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8120639529) (lf 7822176178857304195102) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 17249026170) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298262528114529304756) (lf 9002920913168100835342) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120407060603019) (lf 8855139796094808195088) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819292319) (lf 9150404808059149271080) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 945863684692525124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889002893577273406) (lf 8707773014585280905242) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1026919682362613892) (lf 9297915701458217795608) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 963883583378350274) (lf 7822320306140008218676) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1826977) (lf 7453178234893030866952) (lf 1826977) (lf 1826977)) (node (lf 3408159) (lf 945864781318471750) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686353) (lf 7379454319987958022172) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 891801246032773128) (lf 16174948559) (lf 16174948559)) (node (lf 16175161519) (lf 129755660517446) (lf 16175161519) (lf 16175161519))) (node (node (lf 14295670917) (lf 963877532842246168) (lf 14295670917) (lf 14295670917)) (node (lf 8254873627) (lf 8043564129339985739806) (lf 8254873627) (lf 8254873627)) (node (lf 999917328870719638) (lf 1157559254183215118) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950812216) (lf 7231862349700968775702) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1279072875734892573) (lf 7822194185559232315408) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 96718788214909369626001440) (lf 9372062974519473537064) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 108862456643654) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 9224119724561060380708) (lf 3195139) (lf 3195139))) (node (node (lf 10920724719606218129416) (lf 8043564126041450856472) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270279) (lf 8043744286519220420662) (lf 14564270279) (lf 14564270279)) (node (lf 1990851) (lf 7748524298456525225992) (lf 1990851) (lf 1990851)) (lf 3244331))) (node (node (node (lf 10403045515) (lf 3539313) (lf 10403045515) (lf 10403045515)) (node (lf 1548469) (lf 9371765730346996776988) (lf 1548469) (lf 1548469)) (node (lf 8929206034056162730178) (lf 17248206870) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974509) (lf 137455329034356) (lf 1974509) (lf 1974509))) (node (node (lf 10256777044239291965446) (lf 878300894926897196) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074909) (lf 7822320294045380313118) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 747687708901818404) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140411) (lf 891795197510860822) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 122606218076303) (lf 7600761203478323494936) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445588753034933305504) (lf 7896134299634698403884) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 141303082827884) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 9224317882944665042980) (lf 3211529) (lf 3211529))) (node (node (lf 6789194545579406164104) (lf 9297978751853001097240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8043708269824413548682) (lf 8855419042361449857082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175112361) (lf 107761669537806) (lf 16175112361) (lf 16175112361)) (lf 3359035)))) (node (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 3154436111) (lf 9298086838244058185752) (lf 3154436111) (lf 3154436111)) (node (lf 1062963875027697860) (lf 9372026969911710318676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930605) (lf 115459056353306) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124955787) (lf 3416479) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282290327) (lf 9150566931048665137180) (lf 12282290327) (lf 12282290327)) (node (lf 16443416787) (lf 14094180434) (lf 16443416787) (lf 16443416787)) (node (lf 139104664576213) (lf 8707610878401625505806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 32437673631771) (lf 6420151563962208682000) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 9150368779262130241576) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139035) (lf 1157533967026012198) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 7305658335394219212826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29140078338053) (lf 6346436649659320827928) (lf 29140078338053) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 7527172397661583638574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1056861) (lf 7453124191697502322696) (lf 1056861) (lf 1056861)) (node (lf 3490073) (lf 9224281871739832057924) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543626759) (lf 3195219) (lf 1543626759) (lf 1543626759)) (node (lf 3288670225) (lf 7379409283991684235292) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 10805641224) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127590605) (lf 129753513033766) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 936836693155233928) (lf 878300893047848976) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416639129) (lf 6641602572536254922782) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 1157516373229092878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827109511223) (lf 1062927585304739854) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073868939) (lf 6420178585559972954128) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325151) (lf 7896044225443127574568) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 141300398473284) (lf 1810525) (lf 1810525)) (node (lf 1153061709118423230) (lf 945840592062660634) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 25841275035655) (lf 7527046284777389129752) (lf 25841275035655) (lf 25841275035655)) (node (lf 1646665) (lf 9371864822732938641460) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 7231862342004387381256) (lf 1810593) (lf 1810593)) (node (lf 3227941) (lf 1098987168649347142) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 12483739828) (lf 7379472334386467536924) (lf 12483739828) (lf 12483739828)) (node (lf 14027432081) (lf 1157536164036034568) (lf 14027432081) (lf 14027432081)) (node (lf 17114685615) (lf 115462277578826) (lf 17114685615) (lf 17114685615))) (node (node (lf 116560313385092) (lf 878304192388087836) (lf 116560313385092) (lf 116560313385092)) (node (lf 138001394393243) (lf 6863008537417445982238) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 738672804677034006) (lf 5973385289) (lf 5973385289)) (node (lf 16712114361) (lf 738672810179985430) (lf 16712114361) (lf 16712114361))) (node (node (lf 990895282853224602) (lf 9371765723749927010320) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564833) (lf 7527109346167288709164) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 945866983227408458) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 8707745998485074772004) (lf 3260675) (lf 3260675))) (node (node (lf 11342766245) (lf 6715425574329711493144) (lf 11342766245) (lf 11342766245)) (node (lf 14027399305) (lf 9372026953419035902006) (lf 14027399305) (lf 14027399305)) (node (lf 1876165) (lf 9224263824355973709832) (lf 1876165) (lf 1876165)) (lf 3391789))) (node (node (node (lf 1171471) (lf 3342709) (lf 1171471) (lf 1171471)) (node (lf 2007221) (lf 7822257242551085383708) (lf 2007221) (lf 2007221)) (node (lf 1089990970954113218) (lf 11006148641) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 8707538820807587446798) (lf 16846332147) (lf 16846332147))) (node (node (lf 118209782210711) (lf 954870335466537012) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 9298059819944828796958) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 1157533966891794468) (lf 1794139) (lf 1794139)) (node (lf 140204578857147) (lf 9224281846451064619030) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 8191210140627843104918) (lf 6198817661073102192664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1728707) (lf 7896161321232462676012) (lf 1728707) (lf 1728707)) (node (lf 14967070935) (lf 137449758998646) (lf 14967070935) (lf 14967070935)) (node (lf 3260687) (lf 7305793449980110340134) (lf 3260687) (lf 3260687))) (node (node (lf 19998916652) (lf 7896044216647034552344) (lf 19998916652) (lf 19998916652)) (node (lf 1679437) (lf 9372026955618059157562) (lf 1679437) (lf 1679437)) (node (lf 16174882985) (lf 129751902421006) (lf 16174882985) (lf 16174882985)) (lf 3440961)))) (node (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 9150548914451132366872) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 9372081014206750490710) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 107763145932836) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 927837190414786698) (lf 3539325) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655861) (lf 9372080982320913285148) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 17248911468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 882783600209592334) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1270046982769180699) (lf 5829873768000938803216) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228243487) (lf 7822230227550390878248) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356811) (lf 1157554857747251238) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067245789) (lf 882790197279359002) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1315079681447600132) (lf 6862945483724127797272) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1630279) (lf 8043681231726390607918) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 6124994647185017716744) (lf 729121) (lf 729121)) (node (lf 3277083) (lf 1062957272118689860) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764917767) (lf 3342675) (lf 4764917767) (lf 4764917767)) (node (lf 11879702697) (lf 7895918118056491204636) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 1157503178686709768) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 108864805060676) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147990681) (lf 878288798956634136) (lf 12147990681) (lf 12147990681)) (node (lf 16711622837) (lf 7600833264370896437278) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 891801246435426318) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 1125977980356444174) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983818403978) (lf 7526983229984559317008) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 499769) (lf 9150485872852442087464) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 1157536168196784198) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 1098962979393536026) (lf 1056889) (lf 1056889))) (node (node (lf 11678318759) (lf 6641611576436974796824) (lf 11678318759) (lf 11678318759)) (node (lf 12101460473106039095304) (lf 8043618185729653817398) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105553) (lf 738665113598590984) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 945866980341727306) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110511187435657) (lf 3244397) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 6862972507520915324956) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 88519813808136) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 131957100495022) (lf 129756465823826) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 30238650343447) (lf 878296495940796446) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845856923) (lf 7600896314765679738910) (lf 16845856923) (lf 16845856923)) (node (lf 5973286937) (lf 141297311465494) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979451) (lf 8707610882799672016918) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915351) (lf 9372080975723843518480) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 9150485875051465343020) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 1126010965704917025) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 7453376408669798318116) (lf 3326211) (lf 3326211))) (node (node (lf 12416524455) (lf 6863008534118911098904) (lf 12416524455) (lf 12416524455)) (node (lf 181424653697099) (lf 7896107285733515526202) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906676901) (lf 909801899438981128) (lf 15906676901) (lf 15906676901)) (lf 3359023))) (node (node (node (lf 25840603750407) (lf 3424633) (lf 25840603750407) (lf 25840603750407)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 11141390374) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056435) (lf 7305604285601620901902) (lf 2056435) (lf 2056435))) (node (node (lf 963870386419859607) (lf 1135014320695902262) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091067) (lf 8043735266125826129950) (lf 16980091067) (lf 16980091067)) (node (lf 52232909840411) (lf 1098968479837356068) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372081034555501134010) (lf 1098960780370280470) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 270367) (lf 6715326495137909162008) (lf 270367) (lf 270367)) (node (lf 11953868503918762827780) (lf 9298122878036193493036) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967038159) (lf 91268592222216) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 882796794349125670) (lf 3457297) (lf 3457297))) (node (node (lf 7315365933) (lf 7822320290746845429784) (lf 7315365933) (lf 7315365933)) (node (lf 59928551710789) (lf 9372062992111659581512) (lf 59928551710789) (lf 59928551710789)) (node (lf 131956697792680) (lf 90170020102166) (lf 131956697792680) (lf 131956697792680)) (lf 3547567)))) (node (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 12819226767) (lf 9372026936926361485336) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720590862) (lf 9372081028500401651824) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104127639757) (lf 129753378816036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854089) (lf 3473791) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639465) (lf 6715371534432717832222) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 1319030) (lf 52232641470535) (lf 52232641470535)) (node (lf 9298276040563618513108) (lf 9002902898769591320590) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 87421711769739) (lf 7379400270195359711248) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819325103) (lf 7600878305864728363048) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855771) (lf 891820489163980868) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513899808129212) (lf 9002902905366661087258) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229469349) (lf 7822176175558769311768) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839118407) (lf 9372080992216517935150) (lf 5839118407) (lf 5839118407)) (node (lf 1827037) (lf 7748308125674411048968) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 909835984299442246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3539285) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879686289) (lf 9297870667660967264284) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 1157516372826439688) (lf 5436416017) (lf 5436416017)) (node (lf 9298226494919463764140) (lf 13154304068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670937) (lf 878301993096364056) (lf 14295670937) (lf 14295670937)) (node (lf 1531963) (lf 6862972508620426952734) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 945833995731091470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 9002704744784033169430) (lf 2039929) (lf 2039929))) (node (node (lf 1279055281669775386) (lf 9297870661063897497616) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 466993) (lf 7896161319033439420456) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 1157540566243360838) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 7305658340891777351716) (lf 2105593) (lf 2105593))) (node (node (lf 22542605918217) (lf 7527055291976643887128) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 9150485880549023481910) (lf 13490512069) (lf 13490512069)) (node (lf 1990885) (lf 7748515291257270468616) (lf 1990885) (lf 1990885)) (node (lf 3506473) (lf 9224435001823744327762) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900803498022609028) (lf 3441009) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11363716799950966136868) (lf 8043591149838238384156) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823237144659) (lf 10805690382) (lf 185823237144659) (lf 185823237144659)) (node (lf 1657395039200706608) (lf 134156257230956) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 10256632915856673923078) (lf 954870333990141982) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094124077) (lf 9150422816960100646942) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 1157533966220705818) (lf 16711885015) (lf 16711885015)) (node (lf 1702429936633724986) (lf 7453376400973216923670) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 52228882882575) (lf 6420169582758764707864) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105529) (lf 9150503889449974857772) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 141301337997394) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 9002920925262728740900) (lf 3482023) (lf 3482023))) (node (node (lf 12416524453) (lf 7822239225953552613400) (lf 12416524453) (lf 12416524453)) (node (lf 120410282221707) (lf 8043699252721969889338) (lf 120410282221707) (lf 120410282221707)) (node (lf 974919) (lf 1098953083788886024) (lf 974919) (lf 974919)) (lf 3375413))) (node (node (node (lf 9961593105863934074886) (lf 3539321) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 65425170161687) (lf 9150485866255372320796) (lf 65425170161687) (lf 65425170161687)) (node (lf 12544308438262711230532) (lf 13154394180) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727597867061) (lf 693632415859687438) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107210760) (lf 981902379597906006) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 9298140884738121613342) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 1125990077601628196) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372076526007534436538) (lf 7305649328194964455450) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1319071) (lf 7600770210677578252312) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 9372026947921477763116) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 129751499767816) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 8707773021182350671910) (lf 3211543) (lf 3211543))) (node (node (lf 130304812884133) (lf 9150485864056349065240) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285802504260) (lf 9298239989218691383372) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1941739) (lf 129752439291926) (lf 1941739) (lf 1941739)) (lf 3260741))))) (node (node (node (node (node (lf 17314136068) (lf 3424585) (lf 17314136068) (lf 17314136068)) (node (lf 129754989961380) (lf 7896134288639582126104) (lf 129754989961380) (lf 129754989961380)) (node (lf 130306960629957) (lf 9372026966613175435342) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250187) (lf 91269800181786) (lf 16846250187) (lf 16846250187))) (node (node (lf 96217938927759) (lf 3342715) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107859607) (lf 8043735265026314502172) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804051) (lf 17248600134) (lf 14832804051) (lf 14832804051)) (node (lf 1675405039931916340) (lf 738668412133474318) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14563877001) (lf 5829855753602429288464) (lf 14563877001) (lf 14563877001)) (node (lf 4228341815) (lf 7600833269868454576168) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 891803990382395425) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 738675009203240986) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29140078370853) (lf 9150296712871999160344) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 8043618181331607306286) (lf 117111747289221) (lf 117111747289221)) (node (lf 778273) (lf 6124958618387998687240) (lf 778273) (lf 778273)) (node (lf 3408153) (lf 891820486278299716) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3490127) (lf 1543577607) (lf 1543577607)) (node (lf 3288719377) (lf 6420178592157042720796) (lf 3288719377) (lf 3288719377)) (node (lf 14966972619) (lf 17247944737) (lf 14966972619) (lf 14966972619)) (node (lf 139104396091597) (lf 108862791794726) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97316511015049) (lf 878288798419763216) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639513) (lf 8043537107742221467678) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 1157507577135939598) (lf 65427317907479) (lf 65427317907479)) (node (lf 9298276040562678857908) (lf 909805197973864462) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120409073885339) (lf 9371648630159615164432) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 9371765736944066543656) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 1157540566109143108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093889002893308837950) (lf 9002920919765170602010) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1026919682631049348) (lf 9371702677753190219800) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 113263121064130) (lf 7896107282434980642868) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810649) (lf 693629117324804104) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 9224317901636362715206) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550856885) (lf 7600815248872875294748) (lf 12550856885) (lf 12550856885)) (node (lf 14027448465) (lf 891787501667663880) (lf 14027448465) (lf 14027448465)) (node (lf 17114734799) (lf 134153707094086) (lf 17114734799) (lf 17114734799))) (node (node (lf 98966516727940) (lf 878288799225069596) (lf 98966516727940) (lf 98966516727940)) (node (lf 11585104751533025091610) (lf 6862999530218191224862) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1777753) (lf 88520216461326) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259286072) (lf 7305649325995941199894) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12684861595) (lf 8043555114444149587984) (lf 12684861595) (lf 12684861595)) (node (lf 1564861) (lf 9372080988917983051816) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 141300532691014) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 7305793448880598712356) (lf 3219847) (lf 3219847))) (node (node (lf 97318121824421) (lf 9150368770466037219352) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512009) (lf 9371909859828724056118) (lf 13490512009) (lf 13490512009)) (node (lf 133056612303042) (lf 8707754990291166740488) (lf 133056612303042) (lf 133056612303042)) (lf 3260715))) (node (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 16443220149) (lf 7379535384781250838556) (lf 16443220149) (lf 16443220149)) (node (lf 981902380739748034) (lf 10335035418) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16175177905) (lf 16778215542) (lf 16175177905) (lf 16175177905))) (node (node (lf 100615985504407) (lf 900827139535339566) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107765) (lf 7896107270340352737310) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 1157516374705487908) (lf 16711885001) (lf 16711885001)) (node (lf 139105067229371) (lf 9224263832052555104278) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 122608365592731) (lf 7895909108658213191704) (lf 122608365592731) (lf 122608365592731)) (node (lf 1614019) (lf 8855364991469339918380) (lf 1614019) (lf 1614019)) (node (lf 8523604047) (lf 1126029660020228204) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 1062939679932645412) (lf 3326217) (lf 3326217))) (node (node (lf 3959808045) (lf 9371765728147973521432) (lf 3959808045) (lf 3959808045)) (node (lf 8634004080183119200394) (lf 9150566947541339553850) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369576617) (lf 108861181181966) (lf 15369576617) (lf 15369576617)) (lf 3350935)))) (node (node (node (node (lf 13020250244) (lf 3195211) (lf 13020250244) (lf 13020250244)) (node (lf 4228243471) (lf 9371873814539030609944) (lf 4228243471) (lf 4228243471)) (node (lf 1062970472298815690) (lf 9372081013107238862932) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129722466349) (lf 129752707727386) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113811198697611) (lf 3441021) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015642742935) (lf 9298140883638609985564) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368581) (lf 17248698450) (lf 14564368581) (lf 14564368581)) (node (lf 139104664576181) (lf 7305793436785970806798) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50029859676187) (lf 6641512492847125954576) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 6715425583125804515368) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 1157536166049300518) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672121417788) (lf 7453232287984164061210) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1315079681447624741) (lf 6420223625954293252120) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412634141899923931268) (lf 7600959373956556062766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761889) (lf 7748272096877392019464) (lf 761889) (lf 761889)) (node (lf 3522841) (lf 8707809066472044118084) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 2617368583) (lf 2617368583)) (node (lf 7583703081) (lf 7526983236581629083676) (lf 7583703081) (lf 7583703081)) (node (lf 13893165199) (lf 9127862280) (lf 13893165199) (lf 13893165199)) (node (lf 139104127590573) (lf 134151559610406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936845490254913678) (lf 981891930814890000) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16711622839) (lf 6862963501421172195358) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 882783596853862414) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 9224434964440348983310) (lf 8121147479) (lf 8121147479))) (node (node (lf 837756402579759242) (lf 6641539514444890226704) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516157) (lf 8043618178033072422952) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 1126007669787672644) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 9003074042152501477402) (lf 2105473) (lf 2105473))) (node (node (lf 10846928735012546469894) (lf 7600833261072361553944) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 40136939708425) (lf 9372026952319524274228) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 7305649318299359805448) (lf 1777873) (lf 1777873)) (node (lf 3260709) (lf 9224471024023693590598) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 16241836212) (lf 8043555121041219354652) (lf 16241836212) (lf 16241836212)) (node (lf 16174948553) (lf 945844441561317384) (lf 16174948553) (lf 16174948553)) (node (lf 17114456239) (lf 129755928952906) (lf 17114456239) (lf 17114456239))) (node (node (lf 116560313417860) (lf 900827138327379996) (lf 116560313417860) (lf 116560313417860)) (node (lf 12819325083) (lf 8043600158137004769310) (lf 12819325083) (lf 12819325083)) (node (lf 8120901717) (lf 1157515274254319638) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410180837560) (lf 9224110709665224228886) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1302559) (lf 8043618164838932889616) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 8043618180232095678508) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1157540566511796298) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 9002893903664964468772) (lf 3285391) (lf 3285391))) (node (node (lf 97318121824393) (lf 7379508360984463310872) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 9372062982216054931510) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876133) (lf 7748542312855034740744) (lf 1876133) (lf 1876133)) (lf 3440941))) (node (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 8043618171436002656284) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 11007172644) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 9002686725987477143566) (lf 16443662547) (lf 16443662547))) (node (node (lf 100066162573463) (lf 1080971125033140276) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685107381) (lf 8043699237328807100446) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278219) (lf 909817289648668705) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578791643) (lf 8707809041183276679190) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 8191210140627843104910) (lf 6346391613663047041048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 8855392013067104190508) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 141304022384758) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 7453367402570055188518) (lf 3293455) (lf 3293455))) (node (node (lf 19998916654) (lf 8043618169236979400728) (lf 19998916654) (lf 19998916654)) (node (lf 44535388921925) (lf 9150539933640156676168) (lf 44535388921925) (lf 44535388921925)) (node (lf 16711753897) (lf 134149948997646) (lf 16711753897) (lf 16711753897)) (lf 3473729)))) (node (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 11879702671) (lf 9371909843336049639448) (lf 11879702671) (lf 11879702671)) (node (lf 43435743043599) (lf 9298239996915272777818) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639371844329504812) (lf 108862657576996) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 927837191354318991) (lf 3359103) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655849) (lf 6346436652957855711262) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 16375513121) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 7453376396575170412558) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1270064574955225115) (lf 6198808649475800924176) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341871) (lf 7896017203845363302440) (lf 8523341871) (lf 8523341871)) (node (lf 122610245001371) (lf 1157559255793827878) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067245757) (lf 7453376403172240179226) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 99517413531813) (lf 7379454317788934766616) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 9150485876150976970798) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056849) (lf 7231799291609604079624) (lf 1056849) (lf 1056849)) (node (lf 3293467) (lf 7748542346939895201862) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (node (lf 11879702673) (lf 8043492070646436053020) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 1157507576733286408) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 111063828348996) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295474329) (lf 878294296514854936) (lf 14295474329) (lf 14295474329)) (node (lf 12416524441) (lf 7822194193255813709854) (lf 12416524441) (lf 12416524441)) (node (lf 118211661586583) (lf 909815644944941070) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 6051225692985136201750) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983952621706) (lf 7822131135164449013776) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 499761) (lf 9298059825442386935848) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 945864778902454305) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 9224470999834437779482) (lf 1056881) (lf 1056881))) (node (node (lf 12215189671) (lf 6715398552731947221016) (lf 12215189671) (lf 12215189671)) (node (lf 12101460473106039078920) (lf 7822320307239519846454) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1712289) (lf 7231871349203642138632) (lf 1712289) (lf 1712289)) (node (lf 3260711) (lf 9003074068540780544074) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325524299813) (lf 7379481341585722294300) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 141296371941384) (lf 1728595) (lf 1728595)) (node (lf 139654084542638) (lf 134154512400466) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 47830836387863) (lf 878304192522305566) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004373065261210) (lf 7822257243650597011486) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 738675003700289562) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 7305793441184017317910) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882915343) (lf 5829873772398985314328) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 7896125292435443646508) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 1157562556744679498) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 9002902910864219226148) (lf 3350935) (lf 3350935))) (node (node (lf 11342766217) (lf 7379517368183718068248) (lf 11342766217) (lf 11342766217)) (node (lf 181425459003467) (lf 8043681238323460374586) (lf 181425459003467) (lf 181425459003467)) (node (lf 16443547845) (lf 9224281838754483224584) (lf 16443547845) (lf 16443547845)) (lf 3457327))) (node (node (node (lf 43432789794823) (lf 3449251) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772698647) (lf 9371783744745506291740) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327672045637) (lf 17248337958) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990867) (lf 7453178238191565750286) (lf 1990867) (lf 1990867))) (node (node (lf 117659959279767) (lf 1144021519950659638) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685058221) (lf 8043744273325080887326) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195803) (lf 1157559255659610148) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501002938) (lf 9224470997635414523926) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 270365) (lf 6862900447727854010392) (lf 270365) (lf 270365)) (node (lf 1459208065542299652) (lf 9371909854331165917228) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587351) (lf 107761266884616) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 9224254833649393369126) (lf 3490065) (lf 3490065))) (node (node (lf 59927477723173) (lf 7896107267041817853976) (lf 59927477723173) (lf 59927477723173)) (node (lf 59929625469003) (lf 9372081006510169096264) (lf 59929625469003) (lf 59929625469003)) (node (lf 136354744303784) (lf 107762206408726) (lf 136354744303784) (lf 136354744303784)) (lf 3178821)))) (node (node (node (node (lf 1351813) (lf 3539277) (lf 1351813) (lf 1351813)) (node (lf 855780697969049742) (lf 9372062965723380514840) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448519) (lf 9372081032898448162936) (lf 14027448519) (lf 14027448519)) (node (lf 139104127639725) (lf 134151425392676) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898505) (lf 3506559) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639449) (lf 6862945487022662680606) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 1056886) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298276040563618513076) (lf 891790799464349710) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 102815008792731) (lf 7600761199080276983824) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 7822239234749645635624) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 1157533969039278148) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872510601273245884) (lf 891797396534116378) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 125906229502117) (lf 7895963151853741735960) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839052807) (lf 7379517383576880857140) (lf 5839052807) (lf 5839052807)) (node (lf 1827033) (lf 9002686722688942260232) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 9224281872839343685702) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541129293829) (lf 3359063) (lf 22541129293829) (lf 22541129293829)) (node (lf 16174686381) (lf 9371657643955939688476) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 882794046778015752) (lf 7583965201) (lf 7583965201)) (node (lf 9298240007367613317292) (lf 137452107808836) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12147990661) (lf 878304192119652376) (lf 12147990661) (lf 12147990661)) (node (lf 4094124059) (lf 7379481342685233922078) (lf 4094124059) (lf 4094124059)) (node (lf 999917878962176150) (lf 1062938032275816462) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 66528440393817) (lf 693636813906198550) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1279072873855819802) (lf 6641602564839673528336) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 466977) (lf 8043744278822639026216) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 1157554859894734918) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 7453232293481722200100) (lf 2105585) (lf 2105585))) (node (node (lf 26940786647049) (lf 7600842268271616311320) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 9371846809433940754486) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 8707745983091911983112) (lf 1876163) (lf 1876163)) (node (lf 3522857) (lf 1126029657402949740) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900812294115631236) (lf 3457393) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1515701) (lf 6863008536317934354460) (lf 1515701) (lf 1515701)) (node (lf 185823505580115) (lf 17248141326) (lf 185823505580115) (lf 185823505580115)) (node (lf 13577380161132188794928) (lf 15838658668) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10256777031044749778950) (lf 963877533244899358) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094124061) (lf 9297996769550045495326) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 1157559254988521498) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140467) (lf 7748524306153106620438) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 86441664369572614550798358) (lf 6862891440528599253016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 9298077842039919706156) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 1126015366369067090) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 909817292601770020) (lf 3514795) (lf 3514795))) (node (node (lf 11342749833) (lf 7896026202248525037592) (lf 11342749833) (lf 11342749833)) (node (lf 129207314800843) (lf 8043708259921224646714) (lf 129207314800843) (lf 129207314800843)) (node (lf 974887) (lf 9224470989938833129480) (lf 974887) (lf 974887)) (lf 3391797))) (node (node (node (lf 9961593105864873598982) (lf 3187075) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 65424633159703) (lf 8043699236229295472668) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 17248583748) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528305913909) (lf 6125057700878335901710) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774792) (lf 1135039060579942512) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091053) (lf 9371927861033094037534) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 1157562554194542628) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 7453223280784909303834) (lf 2072701) (lf 2072701))) (node (node (lf 1319069) (lf 7822131139562495524888) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 9298276000423524368428) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 134149546344456) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 9224434977634488516646) (lf 3227927) (lf 3227927))) (node (node (lf 103365905588388) (lf 9298059816646293913624) (lf 103365905588388) (lf 103365905588388)) (node (lf 130306155323595) (lf 9372026965513663807564) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 134150485868566) (lf 16846266603) (lf 16846266603)) (lf 3293509))))) (node (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 1062952877965025444) (lf 8043708241229526974488) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8707854109071898132676) (lf 9372081009808703979598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 107762474844186) (lf 1941613) (lf 1941613))) (node (node (lf 113811198713999) (lf 3375485) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292327) (lf 8043744272225569259548) (lf 12819292327) (lf 12819292327)) (node (lf 134704470319301) (lf 13557309514) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407238955171892) (lf 7231871352502177021966) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7969822190145161576584) (lf 6198790635077291409424) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 6641611585233067819048) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 891803996489564198) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 9224110711864247484442) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 24741763391493) (lf 9297870665461944008728) (lf 24741763391493) (lf 24741763391493)) (node (lf 125908377182341) (lf 9297996778346138517550) (lf 125908377182341) (lf 125908377182341)) (node (lf 761945) (lf 7231763262812585050120) (lf 761945) (lf 761945)) (node (lf 3424537) (lf 8707773037675025088580) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 2617319431) (lf 2617319431)) (node (lf 3288702993) (lf 6641539521041959993372) (lf 3288702993) (lf 3288702993)) (node (lf 13893197967) (lf 137449759055994) (lf 13893197967) (lf 13893197967)) (node (lf 139104396091565) (lf 111061815083046) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697059465) (lf 878294295977984016) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639157) (lf 9150341752166807830558) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 738668406630522894) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523817079) (lf 8707809036785230168078) (lf 8523817079) (lf 8523817079))) (node (node (lf 102815008776331) (lf 6198817656675055681552) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 7379535391378320605224) (lf 12819226783) (lf 12819226783)) (node (lf 9224362949183415074970) (lf 1157554859760517188) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114816735) (lf 909811795043631130) (lf 17114816735) (lf 17114816735))) (node (node (lf 1368103) (lf 6420241640352802766872) (lf 1368103) (lf 1368103)) (node (lf 117661167575234) (lf 8043681235024925491252) (lf 117661167575234) (lf 117661167575234)) (node (lf 1810641) (lf 9224065665972369047560) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 1062958371630317638) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16308953269) (lf 8043537106642709839900) (lf 16308953269) (lf 16308953269)) (node (lf 14027432137) (lf 1157533965012746248) (lf 14027432137) (lf 14027432137)) (node (lf 17114734767) (lf 13288521798) (lf 17114734767) (lf 17114734767))) (node (node (lf 116558702772356) (lf 878300893853155356) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685107355) (lf 7379508364282998194206) (lf 12685107355) (lf 12685107355)) (node (lf 5973401685) (lf 141296774594574) (lf 5973401685) (lf 5973401685)) (node (lf 13872528070710125068344) (lf 7453223278585886048278) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14832345243) (lf 9297933711458680799248) (lf 14832345243) (lf 14832345243)) (node (lf 1564857) (lf 9371765739143089799212) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 1126008769299300422) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 7453367401470543560740) (lf 3227907) (lf 3227907))) (node (node (lf 101716168335525) (lf 9297942723055982067736) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399365) (lf 9150566945342316298294) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 9002902895471056437256) (lf 1941733) (lf 1941733)) (lf 3309867))) (node (node (node (lf 13624369291) (lf 3277173) (lf 13624369291) (lf 13624369291)) (node (lf 1482917) (lf 7527109337371195686940) (lf 1482917) (lf 1482917)) (node (lf 1089988771796639938) (lf 10805788698) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1974449) (lf 6124994650483552600078) (lf 1974449) (lf 1974449))) (node (node (lf 118208171548823) (lf 1080971124630487086) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094009373) (lf 8043681222930297585694) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 882795697723179044) (lf 14564270233) (lf 14564270233)) (node (lf 139105067163835) (lf 7748542320551616135190) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 7010483411371519295630) (lf 8043483061248158040088) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630403) (lf 9298086849239174463532) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 1157562559026380908) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 9224471005331995918372) (lf 3211535) (lf 3211535))) (node (node (lf 163831125229612) (lf 7379535382582227583000) (lf 163831125229612) (lf 163831125229612)) (node (lf 8634058123378647646346) (lf 9298140900131284402234) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712081609) (lf 111060204470286) (lf 16712081609) (lf 16712081609)) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 11142112670088899641358) (lf 7896161310237346398232) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1062970472097464516) (lf 9372026971011221946454) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 10335731738) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206245908618) (lf 3473789) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 855785096552431766) (lf 9371927859933582409756) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832804037) (lf 15838576673) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028053) (lf 7453367389375915655182) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738724379) (lf 6862873421732043227152) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 7379508369780556333096) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 945847186716147745) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792886373586534460) (lf 7305793443383040573466) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315075283132653572) (lf 6641584554839210524696) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8412670170696942895236) (lf 7822320302841473335342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 729169) (lf 8707502788712033533960) (lf 729169) (lf 729169)) (node (lf 3195163) (lf 9002956971651933814852) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4764852231) (lf 3277139) (lf 4764852231) (lf 4764852231)) (node (lf 7583703057) (lf 7600770212876601507868) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 17248092168) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 11141038118) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638256168252850312) (lf 1135014318145765392) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 7379472335485979164702) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 1157532865903755278) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440148023) (lf 1098956382323769358) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981871590655615114) (lf 6862900443329807499280) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 516153) (lf 7822320299542938452008) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 1157562556342026308) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 1062934182374506522) (lf 1056895) (lf 1056895))) (node (node (lf 100617059377319) (lf 7895981166252251250712) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 9372080995515052818484) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105561) (lf 7453223270889304653832) (lf 2105561) (lf 2105561)) (node (lf 3309861) (lf 1126008766682021958) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261111941) (lf 3539297) (lf 110512261111941) (lf 110512261111941)) (node (lf 16241868980) (lf 8855211860285916020764) (lf 16241868980) (lf 16241868980)) (node (lf 14027399313) (lf 1157540562082611208) (lf 14027399313) (lf 14027399313)) (node (lf 139654084772046) (lf 134153975529546) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 1237015) (lf 981891931620196380) (lf 1237015) (lf 1237015)) (node (lf 16845889723) (lf 7379535385880762466334) (lf 16845889723) (lf 16845889723)) (node (lf 5973385241) (lf 945838390623084566) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 7231871356900223533078) (lf 2056315) (lf 2056315))) (node (node (lf 17044242358287) (lf 7896134284241535614992) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 7822320301741961707564) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 1157554860163170378) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 882795694837497892) (lf 3293443) (lf 3293443))) (node (node (lf 11879653543) (lf 7600869289869380583448) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 9372080996614564446262) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 8707773004689676255240) (lf 16443613413) (lf 16443613413)) (lf 3457325))) (node (node (node (lf 43432789811215) (lf 3277175) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058213) (lf 8855274910680699322396) (lf 12685058213) (lf 12685058213)) (node (lf 51132995625029) (lf 11006910500) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007283) (lf 675618017350172686) (lf 2007283) (lf 2007283))) (node (node (lf 117658348617879) (lf 1135014320561684532) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685107373) (lf 7896134291938117009438) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 1157536165915082788) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578660539) (lf 1062931983351250966) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8191210140627843072142) (lf 6420178589958019465240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 8043744281021662281772) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 78074452492296) (lf 17114587355) (lf 17114587355)) (node (lf 3408145) (lf 7748515307749944885286) (lf 3408145) (lf 3408145))) (node (node (lf 1417261) (lf 7527172385566955733016) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 9150548940839411433544) (lf 59928820162635) (lf 59928820162635)) (node (lf 136355549839560) (lf 9530425358) (lf 136355549839560) (lf 136355549839560)) (lf 3506497)))) (node (node (node (node (lf 1122437) (lf 3391821) (lf 1122437) (lf 1122437)) (node (lf 12819226791) (lf 9298140881439586730008) (lf 12819226791) (lf 12819226791)) (node (lf 12322848423588720623686) (lf 9372026973210245202010) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1639378441399271468) (lf 111061680865316) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 927837191354310794) (lf 3383707) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655833) (lf 6420223629252828135454) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 16375881844) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461493) (lf 7748524301755060109326) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1270064576834273307) (lf 6420169578360718196752) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341855) (lf 8043591156435308150824) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 141298385207334) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180221) (lf 7748524308352129875994) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 95119098552453) (lf 7527028270378879615000) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839069255) (lf 9298059828740921819182) (lf 5839069255) (lf 5839069255)) (node (lf 663585) (lf 7305586267904576503816) (lf 663585) (lf 663585)) (node (lf 3326235) (lf 8707773038774536716358) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 8855148809891132719132) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 738678858701897736) (lf 5436448785) (lf 5436448785)) (node (lf 8855504637150434525356) (lf 115461874925636) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147957893) (lf 878296495538143256) (lf 12147957893) (lf 12147957893)) (node (lf 16711622825) (lf 8043555122140730982430) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 945833992576573454) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 7305604289999667413014) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 8043492064049366286352) (lf 1286173) (lf 1286173)) (node (lf 499745) (lf 7822347321140702724136) (lf 499745) (lf 499745)) (node (lf 8389369941) (lf 945864784204152902) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 1125984577426210842) (lf 2105599) (lf 2105599))) (node (node (lf 12215238823) (lf 6862972505321892069400) (lf 12215238823) (lf 12215238823)) (node (lf 114912455614661) (lf 7896107283534492270646) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 7305793433487435923464) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424553) (lf 9224434997425697816650) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (node (lf 1387141674337476644) (lf 8043564128240474112028) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 50033618231379) (lf 1125988426656464904) (lf 50033618231379) (lf 50033618231379)) (node (lf 139653681889454) (lf 14093828178) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 47832447000599) (lf 900827138461597726) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 8043618172535514284062) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 1157515274522755098) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 7453367393773962166294) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52231030431771) (lf 6198808653873847435288) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 8043699245025388494892) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 1157554860700041298) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 9224263839749136498724) (lf 3416479) (lf 3416479))) (node (node (lf 97318121808009) (lf 7527091320773662916632) (lf 97318121808009) (lf 97318121808009)) (node (lf 181425459019851) (lf 9150485882748046737466) (lf 181425459019851) (lf 181425459019851)) (node (lf 16443547813) (lf 8707809033486695284744) (lf 16443547813) (lf 16443547813)) (lf 3506479))) (node (node (node (lf 43433863667727) (lf 3473785) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508503) (lf 7896107269240841109532) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200349672429731908) (lf 13153894433) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007157) (lf 8707556835206096961550) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 981891933633462330) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 8855419026968287068190) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 90170758971428) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034554964132026) (lf 1125982378402955286) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 270361) (lf 7379409281792660979736) (lf 270361) (lf 270361)) (node (lf 1459212463588810756) (lf 9298140892434703007788) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967038111) (lf 108860778528776) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 7748524314949199642662) (lf 3522833) (lf 3522833))) (node (node (lf 11068532865974057410596) (lf 8043681219631762702360) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12249052440094493458500) (lf 8855419052257054507084) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136355549610152) (lf 108861718052886) (lf 136355549610152) (lf 136355549610152)) (lf 3195205)))) (node (node (node (node (lf 1613957) (lf 3359055) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 9372080980121890029592) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 1319041) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307900154029) (lf 11006820388) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389090458612408334) (lf 3539327) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639541) (lf 7379454321087469649950) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 2105462) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618382004) (lf 9224263827654508593166) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 120407194837147) (lf 7895909104260166680592) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 7896026211044618059816) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 909834881834975265) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 9224263834251578359834) (lf 2089087) (lf 2089087))) (node (node (lf 810742502202318980) (lf 8043537104443686584344) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027664488512367419398) (lf 9371765743541136310324) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1827025) (lf 6051225685288554807304) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 8707809067571555745862) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133315338245) (lf 3359067) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879653521) (lf 6420223628153316507676) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 1157532865501102088) (lf 14027448525) (lf 14027448525)) (node (lf 17114734827) (lf 111063962566726) (lf 17114734827) (lf 17114734827))) (node (node (lf 14295474309) (lf 900827138058944536) (lf 14295474309) (lf 14295474309)) (node (lf 67624059232283) (lf 7527055295275178770462) (lf 67624059232283) (lf 67624059232283)) (node (lf 972895731106496662) (lf 1157554856136638478) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66528440393785) (lf 9224065673668950442006) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10478164998020239958042) (lf 6862963493724590800912) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 401441) (lf 9150548923247225389096) (lf 401441) (lf 401441)) (node (lf 8389369885) (lf 1157559257941311558) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 7748380198661611896868) (lf 3162371) (lf 3162371))) (node (node (lf 89462576903014139050622984) (lf 7822203197156533583896) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027399367) (lf 9371864823832450269238) (lf 14027399367) (lf 14027399367)) (node (lf 1990891) (lf 882780301674709000) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 1126034055449460852) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812294652502148) (lf 3482023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16443187381) (lf 7379517370382741323804) (lf 16443187381) (lf 16443187381)) (node (lf 185823505596499) (lf 10066599958) (lf 185823505596499) (lf 185823505596499)) (node (lf 1657395039200477232) (lf 137454792163436) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 10256777044238889312262) (lf 981891931754414110) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8389107771) (lf 9371783745845017919518) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 88521021767706) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140459) (lf 8707754997987748134934) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86441664369572614550765582) (lf 7379400274593406222360) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 9371864818334892130348) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 1157562557281550418) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 9224281854147646013476) (lf 3547567) (lf 3547567))) (node (node (lf 11879653513) (lf 8043600154838469885976) (lf 11879653513) (lf 11879653513)) (node (lf 120410416439435) (lf 8043735281518988918842) (lf 120410416439435) (lf 120410416439435)) (node (lf 581671) (lf 82472901722126) (lf 581671) (lf 581671)) (lf 3424565))) (node (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437260579666835849238) (lf 7896134290838605381660) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564368595) (lf 13288128545) (lf 14564368595) (lf 14564368595)) (node (lf 68727329169461) (lf 7305649321597894688782) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10268893321) (lf 1144046259834699888) (lf 10268893321) (lf 10268893321)) (node (lf 16980091037) (lf 9372026940224896368670) (lf 16980091037) (lf 16980091037)) (node (lf 104575551798932480008470554) (lf 882796790993436705) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084845) (lf 7748371185964799000602) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319065) (lf 7895918115857467949080) (lf 1319065) (lf 1319065)) (node (lf 125908377215173) (lf 9372062976718496792620) (lf 125908377215173) (lf 125908377215173)) (node (lf 778333) (lf 9127772168) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 7453376426261984362564) (lf 3277079) (lf 3277079))) (node (node (lf 1062952877965025444) (lf 9371846792941266337816) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793849541) (lf 9298276018015710412876) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726091) (lf 10067296278) (lf 15906726091) (lf 15906726091)) (lf 3342661))))) (node (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 9150512885654113337368) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 9298122900026426048596) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930637) (lf 108861986488346) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911371) (lf 3391869) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292311) (lf 8855419025868775440412) (lf 12819292311) (lf 12819292311)) (node (lf 14295916741) (lf 17248632906) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028083) (lf 7453232281387094294542) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 6346364587667236257808) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 7379481348182792060968) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 891803994342080550) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 7231871359099246788634) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29139809902597) (lf 9371657641756916432920) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412670172896167502018) (lf 9371783754641110941742) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761937) (lf 7305550239107557474312) (lf 761937) (lf 761937)) (node (lf 3473689) (lf 909834884787814468) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 4764803079) (lf 4764803079)) (node (lf 7583703085) (lf 6862900449926877265948) (lf 7583703085) (lf 7583703085)) (node (lf 14966972615) (lf 9127075848) (lf 14966972615) (lf 14966972615)) (node (lf 132507057627309) (lf 115459861659686) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 792721505079378056) (lf 878296495001272336) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12416639145) (lf 9297915704756752678942) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151174) (lf 1157515273717448718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511255) (lf 9002956941965119864846) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120407194820747) (lf 6346391609265000529936) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325167) (lf 7822257249148155150376) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956382669815962) (lf 1098986072023400516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114816703) (lf 9002956948562189631514) (lf 17114816703) (lf 17114816703))) (node (node (lf 30239724216359) (lf 7379472332187444281368) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661570228418) (lf 8855337974269622157364) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105565) (lf 6125057697579801018376) (lf 2105565) (lf 2105565)) (node (lf 3195173) (lf 9224434995226674561094) (lf 3195173) (lf 3195173)))) (node (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (node (lf 16308986037) (lf 6862963500321660567580) (lf 16308986037) (lf 16308986037)) (node (lf 16174948557) (lf 909815644542287880) (lf 16174948557) (lf 16174948557)) (node (lf 16174932143) (lf 137452242026566) (lf 16174932143) (lf 16174932143))) (node (node (lf 116560313417880) (lf 878301993364799516) (lf 116560313417880) (lf 116560313417880)) (node (lf 16845873339) (lf 8043591150937750011934) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 1125988427059118094) (lf 8120901719) (lf 8120901719)) (node (lf 16712114393) (lf 8707601875600417259542) (lf 16712114393) (lf 16712114393))) (node (node (lf 14832607389) (lf 8855247882485865283600) (lf 14832607389) (lf 14832607389)) (node (lf 1564849) (lf 7379535393577343860780) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 1157562556476244038) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 7748515306650433257508) (lf 3252619) (lf 3252619))) (node (node (lf 92919941079177) (lf 9371729699350954491928) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 9371927874227233570870) (lf 13490495625) (lf 13490495625)) (node (lf 2007269) (lf 891787500929466376) (lf 2007269) (lf 2007269)) (lf 3326251))) (node (node (node (lf 111061010333835) (lf 3309941) (lf 111061010333835) (lf 111061010333835)) (node (lf 16443154597) (lf 7600896313666168111132) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970819895490) (lf 17248239642) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16175177905) (lf 7305586271203111387150) (lf 16175177905) (lf 16175177905))) (node (node (lf 118209782161559) (lf 927848737702264884) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107757) (lf 9150485867354883948574) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 1157532867380150308) (lf 16711884953) (lf 16711884953)) (node (lf 140204578857179) (lf 8707773012386257649686) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 8191075032088930599054) (lf 8855139800492854706200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 9371873825534146887724) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 141303619698804) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 1125990074984349732) (lf 3244303) (lf 3244303))) (node (node (lf 19998818348) (lf 7600896311467144855576) (lf 19998818348) (lf 19998818348)) (node (lf 8634058124478159274122) (lf 9371927876426256826426) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081577) (lf 115458251046926) (lf 16712081577) (lf 16712081577)) (lf 3408193)))) (node (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 97318524477583) (lf 8043744270026546003992) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472298815684) (lf 9298276023513268551766) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1639378441600868428) (lf 91270471270436) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 927828394321764490) (lf 3506557) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515577) (lf 9372026939125384740892) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 15839010924) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028021) (lf 7748515294555805351950) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738740763) (lf 7895891089861657165840) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 7600869298665473605672) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066907) (lf 945847192018108454) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067245805) (lf 7453367395972985421850) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1315079681179164676) (lf 6715371531134182948888) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8412670172895966150788) (lf 7896107279136445759534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056857) (lf 6051207670890045292552) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 945863681806843972) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2617434119) (lf 3293523) (lf 2617434119) (lf 2617434119)) (node (lf 11879702701) (lf 7822131141761518780444) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 725157614459142152) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 137450094542886) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936845490254913672) (lf 878287699444989976) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416622745) (lf 7527046288075924013086) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 891790796242821134) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 9224470993237368012814) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983952629915) (lf 7379409277394614468624) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516129) (lf 7896107275837910876200) (lf 516129) (lf 516129)) (node (lf 8389369947) (lf 909835981346619425) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 9224434971037418749978) (lf 1056893) (lf 1056893))) (node (node (lf 100067236446375) (lf 8043555118842196099096) (lf 100067236446375) (lf 100067236446375)) (node (lf 12101460473106039095364) (lf 7379535399074901999670) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1777825) (lf 9002749773083725561864) (lf 1777825) (lf 1777825)) (node (lf 3326245) (lf 8707809069770579001418) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 16241868982) (lf 9297933718055750565916) (lf 16241868982) (lf 16241868982)) (node (lf 16174948497) (lf 1157559253780561928) (lf 16174948497) (lf 16174948497)) (node (lf 139654084772014) (lf 13556957258) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 17044108140551) (lf 1080971123422527516) (lf 17044108140551) (lf 17044108140551)) (node (lf 138001528610971) (lf 7527109338470707314718) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 1157559254720086038) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979483) (lf 7453232285785140805654) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870935) (lf 9372026932528314974224) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 7896107278036934131756) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 141300801126474) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 9224254832549881741348) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335497) (lf 7896017195049270280216) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081294923) (lf 7822320309438543102010) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676933) (lf 9002920909869565952008) (lf 15906676933) (lf 15906676933)) (lf 3506477))) (node (node (node (lf 43433863553039) (lf 3408249) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443154597) (lf 9150422815860589019164) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158341) (lf 17248321572) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 9224047654872394416142) (lf 16846315731) (lf 16846315731))) (node (node (lf 117659959230615) (lf 1080971125167358006) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107357) (lf 8043708244528061857822) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978075) (lf 945846087204503585) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501134042) (lf 9224434968838395494422) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1318945) (lf 6641539518842936737816) (lf 1318945) (lf 1318945)) (node (lf 42336097181701) (lf 8855401020266358947884) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070879) (lf 90169080578056) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 9002893904764476096550) (lf 3440913) (lf 3440913))) (node (node (lf 7315234853) (lf 7600959361861928157208) (lf 7315234853) (lf 7315234853)) (node (lf 51132458688581) (lf 9372026963314640552008) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355549839528) (lf 137448483930126) (lf 136355549839528) (lf 136355549839528)) (lf 3522881)))) (node (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 9371927857734559154200) (lf 11745419407) (lf 11745419407)) (node (lf 100948774286038799349235726) (lf 9372063014101892137072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 115459727441956) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 6641584558137745408030) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587159) (lf 17248977012) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664330421) (lf 8707754993589701623822) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1270064576834289691) (lf 6862891436130552741904) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325111) (lf 7379517376979811090472) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 1157562554328760358) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345000124) (lf 8707755000186771390490) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692598437) (lf 7600815246673852039192) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528711) (lf 8043744282121173909550) (lf 4899528711) (lf 4899528711)) (node (lf 106390194915959185433296928) (lf 7453160220494521352200) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 9002920943954426413126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271623) (lf 3473749) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879686313) (lf 9150296715071022415900) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 1157515273314795528) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368015970476) (lf 129755526299716) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295441541) (lf 878297595049787416) (lf 14295441541) (lf 14295441541)) (node (lf 16711622809) (lf 8855211861385427648542) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962176198) (lf 945844441963970574) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 13798732086666477617206) (lf 8707556839604143472662) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 51131384569883) (lf 8855148803294062952464) (lf 51131384569883) (lf 51131384569883)) (node (lf 1056829) (lf 9150512894450206359592) (lf 1056829) (lf 1056829)) (node (lf 6241820701) (lf 945864782056669254) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 7231871364596804927524) (lf 2105597) (lf 2105597))) (node (node (lf 1384489) (lf 7379481339386699038744) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 8043681236124437119030) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 7453367386077380771848) (lf 1925349) (lf 1925349)) (node (lf 3457321) (lf 9224471026222716846154) (lf 3457321) (lf 3457321)))) (node (node (node (lf 756688309946753156) (lf 3408241) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1387172460931514421) (lf 8855220867485170778140) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1522266157846528083) (lf 9529729038) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1974385) (lf 137453047332946) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 918841536971112478) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124085) (lf 8855274911780210950174) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 891801247240732698) (lf 14564384969) (lf 14564384969)) (node (lf 1702428837122097210) (lf 7748515298953851863062) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 34636696838159) (lf 6346382606463792283672) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515681) (lf 8855355984270085161004) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 115459526410322) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 7748542328248197529636) (lf 3449251) (lf 3449251))) (node (node (lf 11879653541) (lf 7600878297068635340824) (lf 11879653541) (lf 11879653541)) (node (lf 120410416455883) (lf 9298059835337991585850) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369543845) (lf 9224434961141814099976) (lf 15369543845) (lf 15369543845)) (lf 3522863))) (node (node (node (lf 9961448981879765196806) (lf 3506553) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 34638307581975) (lf 8043681221830785957916) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262509879364) (lf 13154656324) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 9002704740385986658318) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028833030774806) (lf 1135014320964337722) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091061) (lf 9150566932148176764958) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 141298250989604) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 7231862351899992031258) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270353) (lf 7526983234382605828120) (lf 270353) (lf 270353)) (node (lf 1459212463857246212) (lf 9298239971626505338924) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587343) (lf 111059801817096) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 9002902911963730853926) (lf 3162391) (lf 3162391))) (node (node (lf 130304007577765) (lf 8855337958876459368472) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285802504266) (lf 9298140910026889052236) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1117024664285675688) (lf 111060741341206) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3227973)))) (node (node (node (node (lf 13221798021) (lf 3440975) (lf 13221798021) (lf 13221798021)) (node (lf 3288719405) (lf 6198817663272125448220) (lf 3288719405) (lf 3288719405)) (node (lf 13893198023) (lf 88520216551438) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091621) (lf 137449960325156) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 82209907429036952849072136) (lf 878285499884830736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 7527028273677414498334) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 16778535034) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150688575524852891828) (lf 8707773007988211138574) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 102814874558603) (lf 8043483056850111528976) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292335) (lf 8043600163634562908200) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 1157536168062566468) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634616894) (lf 7748542322750639390746) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1026915284316102788) (lf 9150341748868272947224) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393167559) (lf 8043618184630142189620) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 7305604282303086018568) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 9002956972751445442630) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686377) (lf 6862945485923151052828) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 891787497707937800) (lf 14027448521) (lf 14027448521)) (node (lf 16175161551) (lf 115462009143366) (lf 16175161551) (lf 16175161551))) (node (node (lf 14295670941) (lf 927848735823216664) (lf 14295670941) (lf 14295670941)) (node (lf 4228341787) (lf 7822203200455068467230) (lf 4228341787) (lf 4228341787)) (node (lf 999917878962077846) (lf 1098966829294845966) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 13872528070710259515480) (lf 6125057705276382412822) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10478164998020239958042) (lf 7527046280379342618640) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1056817) (lf 9372026945722454507560) (lf 1056817) (lf 1056817)) (node (lf 14832853205) (lf 108859570569249) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 8707610890496253411364) (lf 3187075) (lf 3187075))) (node (node (lf 10920724719606218145800) (lf 7895990173451506008088) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455614601) (lf 9371900852629469298742) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 7453376393276635529224) (lf 1925315) (lf 1925315)) (lf 3195179))) (node (node (node (lf 900812294652559497) (lf 3506545) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685058213) (lf 8043600157037493141532) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 10805755926) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132188794928) (lf 16375529588) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 84023517546408279848181766) (lf 1080971124227833896) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094074925) (lf 7600959365160463040542) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 747687700647411745) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140443) (lf 9002902903167637831702) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 87421577519247) (lf 7526974227183351070744) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105505) (lf 7822347323339725979692) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 1157559260491448428) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 945846089620799524) (lf 3383707) (lf 3383707))) (node (node (lf 12416524425) (lf 9150404799263056248856) (lf 12416524425) (lf 12416524425)) (node (lf 8634058124478226456770) (lf 8043744288718243676218) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175112393) (lf 90169483231246) (lf 16175112393) (lf 16175112393)) (lf 3359031))) (node (node (node (lf 96216999387275) (lf 3244411) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639143) (lf 8043708243428550230044) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 13288874054) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407239156768852) (lf 7453223274187839537166) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12416393367) (lf 1144052856904466556) (lf 12416393367) (lf 12416393367)) (node (lf 9298010295745849426076) (lf 9372080983420424912926) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 104576584825608357357961242) (lf 882796797234806822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019293) (lf 8707601877799440515098) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319057) (lf 8043492068447412797464) (lf 1319057) (lf 1319057)) (node (lf 117111478853765) (lf 9372080991117006307372) (lf 117111478853765) (lf 117111478853765)) (node (lf 778329) (lf 137448081276936) (lf 778329) (lf 778329)) (node (lf 3326231) (lf 7748524331441874059332) (lf 3326231) (lf 3326231))) (node (node (lf 129754184655012) (lf 7600977376260437671960) (lf 129754184655012) (lf 129754184655012)) (node (lf 130305886871749) (lf 9372062994310682837068) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056427) (lf 137449020801046) (lf 2056427) (lf 2056427)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p28865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3435f828f068a0d34814902f12d20ab4153896f12e23fbc1699022a05f0d341a282b3206a0b4c54d502788b63d2e08b882b0f1f21ac3c746bf806a00e40669027029a00f4006800f002205dc04d803b026e1afc4ba89691e9641342f582650d9a04d4062902f13060b044b98317063a25c44c386a91e9940be1a58343091a123c822871705d226127a5c0350072409c09a9039205e0bac7a5502f8d9a041c8175039801a030a817c2d31e970b044b946bf8d9a04d406690050986168c2d684e109ca139c26d902f019623545718ae115ce0d0c29b873104ca2a9c7a5867508f220cc3aa884310de165c25186be9e971c5c7a5867715d12a9e2e4838c826f053408380cd007a00e401d809902ee01a4008800f001a04dc1a29029026a40e41ac8355069a04d415782b3056e2a745528a9705c2032c82a819d152638442468379091e2a7c70d853b0cf20504553879d0e361d6430287cd03e941560fd81a1209f17441005045891a0de424789770a7605043ce8759102e0fe4302871b130a181c81ec5e9130104de0068035001e00440bb809b007600e401e8137019a409c8228135029a40f482780c2a0a717ec31c505185ca12341bc89770a7605043ce87590f9a07d4302860d0e362612827c2651c3e412c707504d826a030a825c2cd050a19c4127503d826a033480284c309c2139427384db0196235454e8ae315c22b9c29b873120922ab4172903ca0930d1c1a181931c2208141c6862d071141160a69044a08f17ac4c15045826a40bc4b48975208a030c4b580c504ca09846378c6b1c22387c1b0837906fa08fc4bb89810c1638642fd8634a08b030c821c23705e6064c820cc6f18d60d8281fc23705e6064c0fd502f826a0334802902f0986138427284e709b62ab45718ae115ce0b9429b8731207b05043cc879b0eaa1d5c42188351ff211d27f7c2e11fdd33e667c8cfb06c140ee0be90050b5a0d82815c8730fb9409e083806902f205940839027021a40aa81cc969206f0ab4061503585b60a3c15782b305522a5c54c8fef86063fbc12a50338bf640c62e285c2a05f05f480285ad09c213940658a9d205b0bcc11b8360a0570d240348167064a166c2b78579200a27040378a04a05305e40b25027869201a40b3831b064a166c2bc9005204b279c03789b4a0472a6c1598972a0431e7c1a0875b0fd9407e4d09007166540761b2800a9fbb030c8098fdca0372aec803896ca033170400544a786c6129a80bc79110a61f0a80ac6650ca1404e2709004a0230994061500f87a23f367e681e8a01b17242e1500b8b9e170a804c6710b85401e0be84e5020940160be8104a0070d8c005500188b63ffe1e98ffd901a20aa3b2c2e90ec93fee43587669ff3126c24b85969fef172c2e14ff58ce2326a7f9c8950fc1326e2ff85c287430d941d0487f8bfe1932391c72d0ac61c8a3d9c72d0e451d96397853d068205043f3874b91121e622c4c7330cba15761a0885b10ba1faa253c48708cd0e6608b87910e96203c1ea4273905621ac43f41e58b2e20f444a8840826f053401c803b013605dc007800104121ecc138827b0b1209cc19b82bb05c20ba409b81e50f7a1efc3e1873f0e861d2c43187650ef21e4403d80db022e0e642ae84a70d02092c63cc66d1cbd1a0613282691c350e9e00483a6894f1a0434284c708aa165c2538841112a20ea40ec855112a2072636c365074d09ce01d8039029a08243d9827b04e2003c13982b90582213e124824f0ce209947b344158c221ef413bc87b109d09ce2c4803b0072053410487b304ee09cc13d8099013605dc00081e50f7e1f0c3a188530eca1de43c8807b01b6045c1cc855d0a6205043cb87990ebe1d5440e883b0fce10541a084f70b1e129a3e4c5cb0f91202e3de873f109e18522c4c03b0072053410487b304ee09cc04c81770022003c00681ed05ca16240a087990eaa1f9c1a08c7918da175c13281a28f9309bc0d14589829a00e4000803b04121ecc13d827304ee202c06d82e5001e05dc04c809b0afa16142c485310a6e14ec29e83410fca1f9c3f5875f0eaa1d6441d87c910b607d42ee865d094e183c22d884f10f6209a405c2e502ee0264104809b00021de43bd87430e8e1efc405876700f617740f5810d1fe605043cc87550fce326c1a04ff38afa162429d834107a61fbc20a875d10493fbe3ed87dd0eaa1d5c3f3879b068216240a047b3800206ac06c87b30efb214c3be408b834a1cec39b87350b4e167c1ae834b0bfe19c437786f105723fbc326864f040e086c04584250a3e0da4005800d1fe13f5e7eb83d49fe31d3c0f547458e8a000a3a9c7530f8d1d3e3e2874d80061d3c3a64fef806617fc39b87350ce21bc415c86ef09d2069439d835d069619343278411040e086c212842b1a623fb61ea8fcd03d53fae43e87649fd3006c005480d90d620323e0c7c1031a1d1c3d447af8ea61eba7f3c7a50f793f963f988269f87000c7e181909fc70304005482f907e20ba7f0c85310593f7e1dc85ec9fbb006c06547a590f61e927edc7390e6e122434c4fd987a63f5e001880d1fab21ac3a24fd3802606327e8c7390e6e099c34d4fcf9f920dca7e6c7c5102320fc4084fcb87e20f4a7e4c8090fe721ec3f94fc7831e3f160018fc38f4a21ec39e4fc190d61f023d8c87d0f613efe21b822b0cb9) (q (ReplayFast.packedGroup 6 0x15e42f58b47a0b608c41308360968301a40bc816d0af615e42ba859f0aa605dc1758361046e08c482d904d205e17ac59382e502721e5c3af88931652090c8224b29861e3d843d94b27934a01bc4d54a1b8e5a1cc450d4b258eba213258ec00d026e030a58ac1c904352c46346871694f31cb412ac9d3139611dc4f2413782f20444066803d0076026404d817700d200440078035001a04dc147834506aa0abc15982a9056e40a40b6856f0aea15e42bd8a7904aa046c0598b11162a11dc58f8b1d0f1a2c6a58acb2916561e345934b11962a2c443c68b1284ab00ec0888069001e095454fc1b3043529e63968731168129763ab8870948704ec19bc5970f322224421425582ee0cdc52182e102721e6c3ab87dd04a9290e521806f14790cde582806f161d04de0bc80cd200a130c2cd85a30b5a138427284e709b6059c0b6830106360c841928329066e04740588a5d14ea04dc396873117e104de53c852b026e2e8c35f8bb494f32e9435f8bb694eb2fac5d08bb30e621afa52ecbd50e622f3c5e88bd30f1b14ac09b433786020cdc5928b31162e290416d8731052e0dee8108138866f032c19b8a531196297453a8a7914c61ab41bd819303c629221bdcaa71e990cde1a38343066e04e43cc879b0f3a1d543ab8759108620d43e69059032609bc1bd853708ea11e454f878d03ea18140f1871b172619dc5ca478d969e1e345a84a9f97a22f543c6c7311ff10dee5a68bcf03c62e3219bc34706860cc416d82e905ca2f3c5e88bd517ae2d1c29b84a3032619d40f0904b0e2d059629485450a9625fc4bd81378aaa41fa088c1770136026401d8039029a04dc0b28069019a041c1a29029066e25a415a89830002003c156896f054e25c4398847702221e343a1877901b6131c811895306b20d34147837b04f219d433d867912f626142a587170dc6092a23bc3030d7d0dee0bb809b013200ec01c814d026e059403480cd020e0d14814833712d20ab44b7895306ae0d341719078866f0d3414781070022003c00082af05660aa415b8a1f15322a5c55280b3154219ec265827905ae04441fa878d153e1d0c29987790946036a13cc73104b21f6c3aa87e710de0d0413c86c082cb0cdc1bd8343029a00e401a800f002205dc04d8099007600f4083813715d205944a9817b12ea25a400680bf12f611dc4b5907312ee40f41739079930a15440a4503d8f9e40f2839c14d007200d40088177013600f4083813715d205944a9837b06860fd22afc5e90c9d11de05f814d12ea22c408381930bc60fd41c78e1087eb05ec8394337806a00440bb809b007200f4083814d026e2ba40b2896f06f60d0c0a68039006a00440bb809b013200f4083813715d205944a9817b20f225ec0a485290a8a153c2a8897f12ee261419b872f0cfa157c3698709111622343ab8759106a205c23b84f707e941fe26284550b2e11d483ec84320f72224419455f860200044b98111062e0c743c68971130e1d0c148872d0ef20d0406d87ed098a157c424c75b1092165a83ac31920ea25ca19bc53306f60c040b28035002205dc04d8039007a041c0a6813715d20334000833705ae25cc0888317063a0c643c68971130e406c3a1806f0ef2036c262855f0d66165c42088430ebe1d5444988150e3e0fd41ccc4fb073141e61bd8343029a00e401a801102ee026c01e8107026e2ba40b2895320ef05ec2a58148a0eb0c0418f832712e2261c370c72d0d7d0dee0a68039006a003c00881770136026401d803d020e04dc574816512a60dec17a817b12d202fc4bd904312d61f2c1b0823f13021b843e7897720e7153c0a447cf8a66182c3e750718b3610b2370c039007625a44a982f502f60d84118823f001e410c4b582d905ce25cc4c2855104d21c6c38b85fb0dc2193a3e5c7370e721cec4c28983130214d417386770996182423c81f5106a21cc3e550658bc60e3a1bdc14d007200d4007801102ee026c04c803b007a041c09b8ae902ca25bc4ba896912a6003483282d505f20bf44b58985103225dc838837906f625ec0d1867d1c3617ac35150719c22178c0d148198a7218343e7c1f507f21f3c4258818a0cb05dc04c8039029a04dc01a800f0022026c01d803d020e2ba40b2896f20ca254c0bd896906c208dc11f896b13020b7c39981490a52152c2a7855112f625dc4c2867d0c1a07d438687cd10ba2232837c1e3022141b61a087b320d71f94834c8951125419e26e80c8a0cb003c000872b0e6a1cdc39c8987130a260c1718679053a09643ed87550fce0d04184830f022203643c6906390fa1de2830c72b0e6a1cdc39c8987130a260c189905f85c60a7482ec6791fdd059601a801102ee026c01c803d020e053409b8ae9019a01a40bc816502ce0c941a185990af20524817505b936e01bc4f75059836a07827b0c6a90d6628427aecf6109ee3d7235fc2d705220d0435f8254a0af22243ed504d938e01bc5055045936601bc4eb5035936201bc4e6502f92b201bc4b04ae9819a01a40be90050986166c2d184e109ca139c26d816715c62b845738a2901622b1433d829d094614d457482fd02913fbe12c83410d7f1f6c44487e689471cc423c88330eaa210c437859709461b02105c23704622ab480d82df04b21f6c3aa87e704160d0209bc14d020e033401c803b013205dc034800f026e) (ReplayFast.packedGroup 6 0xd8c21f856b16a2213c2da83d709ba0e3a094cb2715be066409b803d007201a4008800f006a003406281290462091c097812b0a7e019410d8a170ad607243794a17818a14fc11884dd00d2285c6378c6b1c2241041e28b4f162b15a42da4a1784622c52123c231001e0bac10d81c9208104a606280cd00d22e2c4dd8129025e04ac29f856b00ca1bcc0eb82468de731bc635884f1c21091e2b5826d0de62eca094c0c500d2091c0328129174a0d6c1ae81d71c223854243848d1c2e213c2f585770ae2090c16889b31c3e387427a8f61142d2e96175843f174a10b41dc8bb398ee31ec1b04ba58b3e16841b046f3887e1bca1edc3790a8e101a123c12d0ad610fc80e842d06ce0f6c2f182470b852e862b5843f06960d242a08b9587ae16d41e0842c971701bc036901a96a314fc2a0838e942b0c9c18c831f142926ee4bc806b13752d063f38340964f066481c4b1d81ae275a09cc23105ca04e43cb87990ebe1d5444987e7043606b432589d313fa1cb43d9827506812b7e0cc8111001e003456f80c2909f10fc42785b495bf099470049b392e201ac4d944df893e280a0ccc1370222033401e80690022003c01a800d200a166c2d584e109ca136c26f8199163a2c9c56f800a963b032c2af8319025600241328aa71c21264623184650cde148a0ccc1f5019a066226fc035019a401426d84e509c216ac2d1859b026e044401e80690022003c00684df132208c42af8adf025a2c74593c36506ce10b258ec011001e00340eb8e11071a0e242e78b1187ae102a4c8d00509c2032c2728991207506660cc8fdc95bf002403283a508592646175826d025638440048aa68abf157c037806d1575157e56f806b171507d677b836303e9137e80284e509c2066406541f5954e3bda0ccce011c0a06640b1c363071904de08880cd007a00e401d8099013605dc0348011001e00d40068179026e058c1478345205205b42a9856f0aea15ec0fa811b0232137c4d1899d1336264439683090daa157c15582a5133e263435382d70fc31c7c3a1d06b0681157e4d1872d13361e344cc898f08ee02fc4c644df82ee0ab41538a15001616742cd836306ca0f2a0fac0cd00d205e41a2816d0af615d42b785990aa60d641a68177206e25544d1899d13361cb4298878d027626643cb87990ebe1d5441e88430b2e3fe426384ff133e1b343678b111341058e09b8179019a00e401d8069001a07d419287e102c622cc4c5806f132e15e40b381190015058e3f081f506520c94190831b06960d0c180813702f2033401e80390132026c0bb80690022003c00681630af2059c08c811d0abe27f44f289d313ea1cb436a8145163a16d426f89f90d521d0a26fc4df09b227c43c689f2963b1564396844113ee1c8453cc8930ebe215432e455f887e407421686010abd058e3f081f5068605e453c859902c6052253cc039026e07d4192800f02ee026418d902506424114194904d0e5a11dc81a803d20b61f841a58179019a01a4008800d02ce047453c84d709c63d8426e84d7204a38e470e8363076e064c2318e45164e395424f81e3137d29e682690450bd62c7453c84450d522ca605f8e391c3a0d8c5ca4b1d828a16d23f0c1f506520c94190831b06960c0409b8179022200f401c803b013205dc58e899312aa268c4c8898f13161cb416d806f0272265c3cb87990af210fc3af87550fc21f9c1a08297133e0b0c27186d50da216d44ce854313412c760fa8329064a0c8418d834b06860c0409b81790222033401e8039013205dc0348b1d169a2ca42bc8b4102cd2ca6194832506420c6c1808b28969b25744fe89e513a61cb416d81390f2e1e643af87550fc21f9c1a0829713f20b0c36686d50da227d44fd868f0a861c5a5a0cb4109ba00340624b41887e16d40068b41087e0044032842d077206d45a3ce390bb638825a0c1310a7e0312594c177208a416c8269025205e1cb416d81390f321d543f38341052e17ac53cca0700de270a50aca7913f9213e1db842c8f9b10b43bbc6010c9d1bce1dc842c83eb04dc0bc80cd007a00e401d809b02ee01a4008800f001a40a40b685990b3e15bc2ba85790af607d408c811b0de61ddc4d1899d13361cb43c680bf13311dde17a8361019a08c482d87770ef3073414647778462409482682f5208a17ac7b08743849e213c33686710daa1b4438b8a148e7f22cc00546f3a03209320fac0cd00d205e40b6857b0aea15bc2cf85990aa604dc08880390076026c0bb8011163a07d44aa89a3133a266c39685310f1a04ec4cc87970f321d7c3aa883d1086165c7fc84c709fe267c36686d50d9e1a444c889a105d61c5a0fac069019a05e40b6859f163a15e409b803d00722d1c5a6800d001e026401c803d019a044409b8b1d168201a4814817902da167c816857b0af215d42b785990aa6052c0bb801100022ca413880d90eee1de439f874310c620a45a88231209a40bc59382e502721e743ac87cd03ea0d3c09880090de52e560cc838e8de70034062846b0c0a09440078681048a09a413284690e36385c3798e1f0d0a1b3c22d4b518022003c0068b50965340b40bb8b51046241348178b27208a0b9409c87970ebe224c5944b5186c204c40328b4f818a09b47088e150772121c7098e17093e104c5014b4d807200f40668137163a01a40bc816d0b3e))) (q (q (ReplayFast.packedGroup 6 0x17ac4e1430185ea05dc03487cb132225c418085a309ae138c26e897d130625ec39886ad0f1a25fc105812106f50c064c88971060225e4449897d0bd6260c3568c9d0dc225f2180c99112e20c0439587350e721cec4c389831302158c18786a914f21eca180c99112e208c417a817b06c20c041938319130e25cc2b185130bd6260c35480bf12f6132c4d287e112fe151458a47e18e5a14ac36a85970fc21c7a289c2f502f608c41b08327130e1cb4180899112e225f435985eb1306131c05f897b0f1a25fc2a289a50b6a26d409085131652400c20349b585ea082a4d2c5630e5a11144bb88e38a66165c3d987e1a0d221023e5c8b102ee01a437987cb0b36168c26b84e309ba25f44c1897b0e621e344bf813b801604841ee813a8f9710fc45886bf12fa17ac4c18731017e25ec3c6897f048e0d2c3e5904312d51b864c18731087e091c4bf878d017e25ea123c17b136905960068035001e004404d8099007200f409b8129026a05dc034816502ae056403687e10dc2130c2d684d709c613744d289b1132208c40bd88e313b6284450682910e6219ec23b827913d20b5412348e3846205ec06b89df13b21cc414e88e30cf61e341b084a313ba14cc5d089d49363280c4c88b1c8dc308c406689b10dc210fc2f58893132226e24f0c369097126e60bd89b913b62844398847713d20bbc18c83610e6a284c3548c9c9373035c4ef88e313721cd44f189c78d4e32724dcc17b06c20c9c18c89e313a21a9c3a389dd136b151450b48e3853a1cc416a82fd068227843f386790eaa1f6e3ed82588dc308c40bd899113ae0a4437085eb140e1cc423b89e705de0d8439b88e314111b86193831914161b844f349b1819a273444989a5939e035c4e48991863e2642449c571073e12fa3f0c06b02f603340bb80690de626c421f87e10986166c2d185ad09ae138c26e89bf138626f4398829d0cf61e3425189c10a662e544dc47e1887e01ac45b815902ae05dc03485eb13861cc414e86bf137e035c4d988930fc21cdc4e288e385c641723f0c17b0fc216d2449c5450a9627043c689bc8fc30a74398856b0aee27044e386a70e8e26d44d1823711c626923bbc75f11261eca3a3c29d0e621f8235fc43f0ae20e7c40b842d0e6a1cec3bb4165801a00d400780110136026401c803d026e04a409a817700d225bc0b28207046241d44c88971208e04a40bd8137007202640bb800f00021cc414e84770d7e25cc03d82ef0ece0d843a387370ef6261406d82e30cf2131c13c499184621c8e0d6821a8d7f0a74398817b08ee25cc17783610e6a1cdc4c38985061e1aa417187430e45059606681770de6406c83381648aa70fd44bb416582f625bc83085eb13061cc421f88b1102e25f435f855302ca16d22a9c29d0e62154c2b5857712fe261c35383131322268c4b987e185ae1b543f049a382f60bbc18b836093230c4c14e8731046e25ac471c2df20d9205e21f817b0ae20e7c2da83cb0a96153c83246bf92de05ec83085eb13061cc44b8847712e60a7421f897d098e1afc4bd867b09461e342948a1712fd1afe4c1897112fa1ab4177907706fb047c1bdd0031c71082e0bd8148826b03340bb9005200e02c405984c30b4616ac27384db026a01ac0ab820b04621afc2af837b06fa0a4414e8bb88abf0c7c0d6828c86fb0dec1be855f0e622fb406b8bb88d7f0bbc18c903a8abf1afc53a82d7177219ec7f7437d975e035c5e8437b9736035c5d1420b82ee157c5c68b8f11c62e045c9867b053a1cc4251878d0a662e445c483d70816101c2e7838c8277264428f4135819a401426d84e7016602c4803813515c62b845748ac515ce19ec0a1829d0e62082c3c6903b15ca0c040918acd05ae3fba094c12906aa0d141478137022200e401d809902ee01a409d837d12d22554035815700da262c4cb873f06f60b844c682a5153d1cfe396864b13450df61478069055e0aa415b837d06aa0d1454f44df8b960682247c34d068a0b4c1fcc67104950df60bb83f900d6055c5828a3d06fa2c221fcca1f152e2a9454c8a9505c21cc4185837a86fb0b84398837a84db01bc036896c827704a415982ad207104a609b8111019a00f401c803b013605dc01a81290276264c54e8a41200a056426184e109ce2cb459885370e62290a09dc129026e044406680390076026404d817700d200440078035001a401c4b4806b00da262c09d8996848f0c641b0413b887e0334803895509be030c062873f00ca0f6c4ca853b02761e743ac881707f218141238e1104da172c427819e848f0314061895506fa12342478adf06a20d4c1234adf909e26240cf82e5103231bc38d89a0909f08bc10044df9c0238142eb819984ca068209cc379079504a609b8111007a00e404c817700d2003c0068199025225d4035815702b201b44db89ef12ba030c09c834306960c9c18c831f169904e609c9043134d04a6094834b06922b7c0cc8137007a00e401a800d018a13744278319025e14fc26f843f142f15ac2da44df8332003456f80c5026e04a401a8011007200f4593884f063204bc29f903f09ba0d2c1a48343013205dc0078b4f1c220f141dc8487091e285c2da8e131c2e01b42b484de969f09945934a1792a641444b5484f89ba0d2c1a480cd0de610fc165812f0ad614fc2da46f3971626ea123c2eb025e) (ReplayFast.packedGroup 6 0x2cc0588bbf173a14d4359c2e30e191aa6151829d13c602c45ce455385d214f4362870d10de14ce44488868a2716c41af835d015d131600984a306ed130e39c873b0bdd128e3fe87af0321123e3d68477907e1fea1bec5f90e6a23cc33985c286f71f74439888a868b1d743c5430f8bfe1bd2180c67105a2093a173c5b9049d0b7e2ea866d1fa10a3e030813284f31cec39b85f90c6109b622e8255800620b4429874883eb1cec39a887e82af0b44095413b896631b209cc061001504de27a845a826b1cd42bb85b482431514090814882530c6c092816a8247048c16e82d9149d048e52382e714e10446222813881af0cdc0a0403d8b3e1cd43e6403b807a00e401d8099013605dc0348011001e00d40068137025205ec088828f06b204d40918969132601ac036898b132e1cfc21f813b13320c3c261859b0b46135c271899b133e035c3c6898f133a0a944c6867b094614cc5ca8994827710fc1ac817b0a9613742da85711336035c4c78355068a09fc10d4123826a05dc03482ad054e0ad409181f502ae0564036813b117a27e4398825502ca123a09dc2b5054e0ab41ac828f019a04ec180837b06fa1f2c4ed89cf1422132c33d827905be26b41aa834d068a09b21bec4d711250dee15a82a7055a0d541a68345051e27344eb8a071402132c33d827905be09b44d5430182f6124c06b87cb13ae27244ef84cb0cf6128c21f87310a5214cc26289d50ad62e5209dc2b5054e0ab406684dd06020dec44988c113b6273c508873108ee04ec4f4437b856a0a9c15688bf139a275c503873108ee04ec4f3430189ba152c15a82a7055a0d640bd80d713ae22e44e489df087e091c2da89dd0aee278c3538747027627420fac2b5054e0ab40bb896f12e2260c398847703ea408a136c21b038a07ea0fac8b1027704ec0b2c11f001504ee15382ad091d048e153813500d209b44d989bb024601ac06b89b7116e26fc26b86be824704d413689bb054e26cc15a82ad06b20d34147817712ea25bc4c1873108ee408c09d897b099619ec0b284d712fa1e34251897f0a66048c2a94165887e22c440b824712fa1e344bf413b84da26ec21f88b1054e26cc1ac817b0a9613742da88170aee25f44c386b306fa152c1a6820a826b0d541a6828f02ee0abc15982a9056e04d40ac806d02762c3458b8b3101662cb4265867b04f20b7c82a8b0082770adc15482b3055e0d6414780cd09ca02cc09d843f048e05940fa8571073e278418041f596262cf459c8b3b0e62132c33d852b06f5059606b8b1f16162c6c590852b099619ec251413b86aa0d341478b37161e2c6459a84cb0cf609e416f9055160504d615b82a905660abc1aa834d051e2a5c54c8aa501662a84265867b04f20b7c82a8a92822304a409b8111019a00f401c803b0132026c0bb8011001e00d4006813502ca25a44c9806b02ae0564036898b132e04ec0fa872b0e6e1ce480f899f017e144c4cc41f585ea22cc39f80bf13320c3c2d184d713361e344ce8441041504ee066898d02761cac39b8739203e417c4cf413b931a264c0bd80cd0e7e07d44cc830f0986135c271899b133e035c14e867b131e128c18f853502762682187c999087e22cc1238301133a1e344cd41f5932613740fa4301887e05ec2b8839f0b6a0f2c2a785c9071d07d64c9843f02f603342a585b50ae2266c06b898f063e07d41b0822f033a38442438e170772127c70941f593260b5417c82fd033a262480f8819132a0de40a18ef682cb05ec0668177200a401c05880b3098616b427384db153a2c345968b31165e01ac33d829d01ae2c1c2518b170a6a0c7c599813b85fa0d84108828c826b04a40bd8137022200f401c8099013605dc0348011001e00d40068135027622f44ba806b02ae056403689b713de08c40b282f5061e0d84180832706320c7c26189fd13ca274c06b89f309aa13644f889f90d521f844fa81f50883048400541f589aa07d2187c72b0e6e1ce44fd89f9017e144c4f8430185ea08c40bd836106320c7c4e980d713e615c44f282f502f60d8445e80bf13e207d40a285b5088210f44fb89ed060241244d3430185b21f3a0fac26503e90596118817b139628540b283610e561cdc39c89fb20be27e20b2ca1504620bbc17e89fb0e5e1c8c12a413b801a00d400780110136026401c803d026e04a409a817b019a05dc034816505ea0c040ab815900da0c3c261859b0b4616b426b84e309ba04ec11889b106c20c9c18c831f0f961b844ed8a1313d23d843f08a0f17422ca2370c327063e286c06b84c513c6277c5d086a7165104ee03580cd02ee1bcc45b89bf138626f4398878d02762702187c06d02b2055c066817700d20c3c370872b0e6e1ce405f88e31126281c5048a010a27132c28948e393221ce439a88e313b6284c7b08c9c91c71ce439a80d713c6271c4ef47cb93b2035c50646e184620bd40bd80cd06c20c9c18c831f0bd6286c37088931416279c4eb8a070d5202fc50084cb0fc228142a285690b6a111447189fe8dc30bd40bd823106c20c9c18c831f0bd6286c4d8843f048e02fc26289db1422284c4f48a0d141e132c7b087e0898b035c4ec878d13b90c3e0ac806b019a05dc03486f3116e1afc4df80bf137a1314187872b0e6e1ce44e289c30a2719dc29a837b8b2e41f423c430f887e091c4e0878d0e62)) (q (ReplayFast.packedGroup 6 0x131e205860b09850ebe33c829d04b1026604c875503371cd439d87990e6e3064174853d013705cc0a040998e6a1cec0b98739182e1e0c04c8a1909a60a8c07b40998e6a1cec04c8bab10de1ce460b835d06b20d4c1a5809b20761f7c05c8ccf1812132c2bf82a1167e01543e5409b8e6a1ce439d85b106be0d7404d894f015e013c02885f481371cd439c873b182e0ebc60684c710861e8439b8c190a7a05cc39586ad065a0a5c0cd80e301fa2bf42b0859702ba026c61646ad90de1cd439d809917561ce460b83af181a131c4ca87e70e6e306417481730e560d043ef86c10d5a066c0718afd060e090c5f44995867215fe39a87390e76305c39587df0d890ebe39a873b01322eac4378739182e1cac073819b052e1f7c05c83af181102663d087830e6e1cd439d8c1902e61ce460b85b106be0d7433c89951432265c2bf84c7181a266407280e715fa066c186815d00d202ac04c894e93331f6c66740998e6a1cec39c8c17132e133c5f784c7181a15fc3c1899514320a743f387a10e6e306417481730e56318407280e715fa066c186834102ba08a404c8b3f00aa30b24cbc7350e761ce460b829d0e6e306433c886f0e561b124cac29d02e6134c07b47b78f0e21743db487182ea21c24c9c34101f21fa43c2c8730f09263e3f48340931b1d5443786c49317171c34d49898b9217b24c1c73b0e6a16c401e865292f705d407d80a10edf1e14439876e92e3302405f8baa9293303406a819a91e7172c2f647df8e6e1cd439d8c190e72305c33b8679181202e45d54337912a1f7a09fc337027d238e4258788918317e431948bf80c6002a45ec73b0e6a085c32748b98bf21932459c0e72009224e17481408d6719e4359437d8e761ce41be48878b2e1dc63c2887310891d663ac877090ff17e4327487181f61bd40a0451384d2144a419c5b106be0d741d18059010202aa1bdc37b04ad20b62ee8d3a8ff734ec6aa849d1ac11f6e2e387da8c171cec39b87350ff6182c60c47db8e721cdc3ed48198baa068240bc7390e6e1cd460d86ad1821182e3058b7e90031cdc39a873b18320d741a9820516fe182c64847fb8e761cd4303860d16f11f8639d87390b6216b41e585ec8fb719b4134869a8f9f0f1c1c547758e761ce40e985ee8ebb1d743ba44c386ba130c39a86bf0e6e300439d8bfb06a608143e7474789a603ea261c7470b96130a3a3c7350e8e2ea435f873718021cec5fd81930f9f1a745ae47cd8b961cec39c81c90bdd1d1e35f87390e6a2ffc39b8c010cf21d1c16f8d5e8e8f0d4c35f835d0e6a1cec5fd8737180218241008b5c891f0dcc247818c8deb1e6444487828d7f171413c463b8eb2216a31bc63b0b6e18da351c35d06a607f234ec609192117de39d87390bde01542f645138d4616e434e437d8b8a17b20cdc73b0e721cdc39a872b179a2f245e586bf177610dc26786f513c605d4151819b168a089c304865f10b21d5c3c2851301f5066e39a873917961afc1be8737179a0d741a987470cf22e740fe873b0e72066c0c985f68f1b1d743dd47478e6a1ce45e586f513c60a8c3c6873b17921afc5dd84cf086e0df439b8bcd0e5616c42d38d5f0d8a181c43a8bbd0eb2201428987470765144e39a86f513c61afc5dd80350082144c4a446f58dea1cd439c8bcb0d7e2eec267837d0e6e2f34395835d06a61f3c3e680b9173a0b8c14e86c510de08143aa81810fb51f3637a87350e722f2c39b87cd17991f3e3c686f50e6a1cec5e4873917960df439b8bcd168a18246af87cd8cf202e45ce478d8e761ce435f878c8deb1cd435f88f30dea007455346f58e6e1cd45e68bbf0e762f2435f8bbb06fa16c42d386f5081e2ef23e5c73b0e721e362e385ec8deb181c1b68d248d7f1cd435f86f517791afe1be85b10b4e1cfc39a873917961afc59182a106fa1cdc5e6872b0b62169c5df8677099614d4362886f0eaa20cc23c874786d6103a35fc6bf06fa1d1c6af85b10b4e178c39f87390e6e19b434c478b80220dca3a3c37d0e6a1ce45e58737179a16c42d38677177e1cfe1bc840e8d7f0df42d885a7081e1cd439b8bcd0d7e1ce45e5872b06d60de45df8677099614d4362886f0eaa20cc23c46f58e6a1cec5e48737179a181c1be8c908de7019400546bf8e6a1cec5e48737179a18245a2837d0e722f2c1ae835305420a745918b9d0d53064c102458d878e103a1d7c4cb0d890df62e285f90c0a1cd439c8bcb0e762f2439b8bcd0e5616b42d3859f0c620df41d785850b1a131c26584cf09a62f0c5df8bbb13c60de4248867501662984174870d0976221c07e87550a26215c4a4822d0cbd0ebe1be873b0e6e17e431886050e6a1ce45e58bcd0e5616b42d3859f0d5219d433b8679177e2e7424880b9017e0dac1ff837913c629845dd81750a7a0ba41d787550f32221c09e870b020e147c5e384f909f6352a1d7c7350e762f2421b873917960a8c0ba872b0b5a167c3c1880110de03dc1d786c3019a129425d8bc28d53181439a873917961cec5e48737179a1cac2d8835f06ba1aa4530853d05d2154c386833905420a8c4438b2313c61d5442b865f086e10ec5dd894900aa02ba354c73b0c0a1cd439c8bcb17921cac35486c510de21c443b87550eae1d6c44388590f121afc4f1817501f600d428989490dc308b421d865e8d7f1cdc39a8bcd0e56) (ReplayFast.packedGroup 6 0x1f8c3fe83750cf609945d644a98e76172c39c84750bde0ee41d482a101ea1e5c0c08021036e1f6c39b87350e72306c1ac834b18f6325c00880450ec61f8c3fe837306ea0fa433d86ad20862eb2150c7370e6a287439a87370b620d741af82a1015a25440bb84a9019a1ce460d84d3054603dc3c4884b10be026421d822d133112a63cb87350e6e16c41ae835f054202b44a8817708ea0e442d6859f06b20d2c082816d143a2bfc020803f17e62d0c254839f180a25240368ca301a21c8c5e644a98e6e1cd439c8c1b09a60a8c1ac834b1822034c2b080f70f02225441d84a9102e2f343e6828c8f2f0a843e68c390bb6314a3a3cc3d0fb6313c39b87350b5a169c626849108de302a150c1810e6e1cd439c8c1b006a132c4c6874700a601445a18a1d05421e5c0ba84d30f6e03ea3a3c7350e6e25440bb84cb132a263401a81810e72306c04c872b0cba216c430885d0fe21e1c3dd87971686015450e82a30e8d1e5e15081c089971cec39c88f288eb253c39d87390b9217b439d87350e6e16c41ae835f0f2e02b44a8898b129e172439c899b0bde0dac04c843b045a05dc60d872b0b5a167c4c1865d035a216c5e6885d052e1e8443a8787106e044460584cb0d861b1440b867b097e12dc5d680cd08a603dc23a8a1d0a6e02c4548499b929e0d743cb85c90e761ce41ac81e10bdd262e1ae834b0f9a086c4c1494f8b621e5c39d87390b5a0f2c47988018b621cdc39a85a70fc21714207880118011e5e4a7898d132a1cd439b898b12a205dc01a879710961dcc05049998e5619723cbc94f132a263404c872b0f2d265e29b8870932b1cdc39a809906be16c41ae843b015625424c6c0990e6e1cd4115822d1686014c4a8494f929e1cd439b898d01fa28724c6c0f51319253e4a7898d802a01644c5c5b106ba0d7c0554971885a086c329494f8e6e1cd42cf834b06be05b457f817101322fcc21b80350e761ce439585f503a6076c0278951045a253c04f87731096217c4b886050dc125c665387370e6a1a8c5bf81ef1979253e39b873506ba0d2c035821b1731252639a873b0ca523f642f889390961dca41ec22d087602723efc66b1fb51f7605a800a8f97171c2e1479f8e6e1cd447f800a8f33212c3cbc85f0cb91d5e29e88930eae1c323afc36500320eec1c540d58e6e1cd440b80d518211d6e29e82e90e1a04f43abc88f0eab212c3cf40d581aa3342305c66d0b85131e2638a8d14e6043c51d44c7898e2b740858be68aab0d942e145538cda09a41264513840e194a27ec5cd0c65131e086810915f50ebe16081e886ff1cec39a864c81830eec02c40998a261cd439d8099151e1cdc60c8739182e19dc33c897081331cdc39a873b18321ce460b85b106be0d741ac83530696026406683af015e40ec4a78a190182130c616803f167e1f6c64b8679175640fc30540c18e6a1ce439d8c1706ba0d2c1a98359013203341d7903b14320a8c26985b106be02bc4a780c10e6e3064174853d098e19dc604875507b62fbc020837e898f16c406085a70816181439a87390e76305c1ae834b06a60d6404c80cd075e40ec50c82a309a61cdc60c872b0aa50ebe39a873b006a155460483af14321cdc60c853d05d21d5439c8c1709a613f21bfc17306fd0ebe3aa80c10e6e1cd439d8c1905d214f40b98739182e1cac2d885a706ba0d4c3ef80b9175604f43cd879f0eae1d6c3ee888f075e1c340c08605040a131a3aac099019a1cec39a859f06be0d2c083816915fa042c60a899514321f7c28945558e6a1ce439d8c170e6e306433b85138fb6325a27ec17305460dfe07d86f50279030639a873b0182144c03288fd0337005400540c18e761cd42898107033630240608739182e0d741a5835306b20264066903b14320a8c26984fd182a145c39b8c1905d214f40b9872b0b5a167c09e87990eaa21bc3628679175612ec122894883371cd439c873b182e0d741a5835306b20264066903b14320a8c269873718321cac33b898d0335030639a873b0a26019447e800b0e6a1cec1ae834b06a60d6404c80cd207628642d8835f015e253c28984fd182a145c0608bef008230b2060c7390e6e16b42d3837f092203044c544fd8132033439a873b0b5a167c1af834b09fa155c2ad855518062bf4606816d084212fa27ec4e90a26019408383cd0e6e1cd439d8c1905d214f40b988fd0b62169c09e87970f3e1d7c3ad883d111e13f422987cb0016006c00e840f0f411f9e00e800a8f97144c03287370e6a1cec60c82e90a7a23f439c8c170e5616b42d386050bfa1c341f286750cee0ffc2488c088a270264066873b0e6a167c1af834b02d22bf42898c150216319a289c7350e761f2c2898a190fbe1f6c66d45138f961cd439d834b0b3e0264066835f02d22bf439b8c190e72305c2d680d3181a144c3f38c088a271ce439b846b0cee144c66d47cb8e6a1cec1a5859f013203341af816915fa0d4c0848be9132e30243e586cd05a5265e39a873b0696167c04c80cd06be05a457e8995143205343ef80b7132e018c3ed8cc0932f1cd439d88fd0015265639a873b0696167c04c80cd06be05a457e85ad01a630343f3c45f09751f2e39b87350e763064174853d02e61ce460b872b0cee1c24447875b0f3e224a3d0c35306ba07ec356c73b0e6e130c305c6370c1632422bfc5d70719)))) (q (q (q (ReplayFast.packedGroup 6 0x79c1e88613040e21b23e0c1b50366081c0db87c09317081c0f347db83d6081c0da47c3875210441d147c18f82079a388c6690e221bda35bc6510c9a081c38e81e70d6e1f6c3e14989851206d24c1c6710512093a4a8c1ef07e2004c1e888899012204c3d2875310fb063443dc1e7036e081c0d8487388de1162435c8491135219620883d090c719c4168824c90bb11647f2837690a70944126485189ee1172425c0e3025d20fe32d88238c76210a06bc17301ad1a4e21c869283e70d8c0f9414982ea05223abc1730ead157e153855e8fe313344cb475b82e61d6a3b2c1730ec91dc6266877089bf1cbc26f46b38e621aca362c7310d891b0e39886c2827b05cc09e471f8e5a1c7a390c72d0e411b0639886c08e0f1cbc38340a182ee028204ec17701391966399865881f705d407d40f782ea03da07cc17501f11c2639787088e1b1cbc38647058e5e1c12385c72f0e15196e399865a8faf1fc43eb48079096208a3f1c84b100d1e8e42587a28ea31f8c3a847958fc61e523bfc7e30efd1e4e41f87929043217441047d390ba1f4a41ac8731069200e4398802902b222440a484d90a621923c8c8530f21211e43588508ec321f43b0484590f6218a2cbc84d0b2d210e4238596908321142cb47ed9086165a3f5c8410b2d0d063f683408e7b1fac1a040038e7a000a3a8c75100051d063a0800282b705c40ad409f82ee027a0aec17102b9197e21b865e8ec705fc3b146a382fe1a8a2bfc01f0afd253e176884e86bf0b8c1af47c980361f2241ec17710791b8639986e082231374088412182f60482094c17902510f6e22283da92930d8c55340af82fe02ba054c17f0151029e0bf80a6815b05fc056438b86c60e2a055c17f01550f8e1b383e282db05e40b6416982f205a21c4c36307110e3e1b1838e88cb0da4232446386d2118a230c36908c123fe3998fbe870f0d8c1c343a586ca0e921d1c3650745119e1b4846688d30da423443df86ce0f7a1f3c36707cd0f861b383e087cb0d9c1f2471b8e6e1c6a365c7390d95059e0bc816682d705e40b547298e6a1ca238cc7370e311c5e39b8716899f0d8c26748f385f20fd23f4c1bf06821fa43dac8730f69225637d86f690db195c20886508fdf0d042cb8b250fdd1f961a082c31fe61f9242dc7e5068120ee1a087f10fdd20de2158c6c8fc31dd43f047d1912a1f42419c5d91ad51d263a48002902f17746a3476b907e1daa402c73b0e7216c42d6835d06b207841e585f490031cdc39a85150ddd1f6e429886c8f9f002c05b80ec8f77351c3dd8d6a8f8f0d4c1a5808b05a51eee24e8d5c8f6f1cec39b809918261b445f045138822144a139c6d904e611723cfc7c70db21f8c44147998da21b3c7f6469d8daa1b4c06a438d879a169c1a9838d0b3e0d2c16985230f3e1e6434e87a198ce13ec650469d8e761cdc34e479f879a169c2cf85230e6e319c65084fb0f2d1e6663382c119411a765f0869d17c91e5e5a586d116e91e26036806f15811dce5fb8bf50c122d523b3c14d005201ec0018fd50ecd1dc60b9829f01f51a4e020822512f51a2634486930b85197e399822b0cbd1d8e11c80aa8e8f0a1c127831b01d51c8e22285410b691976399865c8d471134055467b8e6e0ac434786ca8ac308e410044df85d21c2a267c0190b921f3a265c4d70ae210fc2da44a98bf21952244c01b09bd05060bb853b028111d60b982e502810d7e39785350cfa1c32150c66b06d2122423341498546134c2cb877101ed035615080150b4e16c40a4835f080e0354031879e86bf0d741a986bf04021ab2150c35d06a60a8435682010d7e0a862d8814901aa169c203840f0bfa0a84210837e854316c40a487390e7616b41e588010ba217b20a4c7350e6e169c06a801d0f3e01841a9835f02922a442d8835d0e721cec03182a1015e254404c817300d21cac1c686050dc2217c425877310790e362d885a706ba0d4c100840b0d590a862e483c70bd907ce1c4838d0b9e102a082c73b0e720ee44c440d598b611d439b873506be16b41ac81f30786035408282a101ca038c5e6881719390a8623a81f307860d7c39a87370b620d74056895106962bfc0358b9904361cdc39a8aff03e611d42d8835d06be0f0c056895100da30141cf83590b5a03540828297851203ca06ac7370e6a1ce460d8a1d09a60a8c23a81f3078602642d8835d06be02b44a8843b045a05dc39580d5019a0a5c07b40d58e6a1cdc2d8835d06be11d40f983c3015a25442cf8359069605b457f806b00da2e64602839f1822034c06a8c33179a00fc14681ad16850a5e3cc878883e712a439c873b08ea17b42e287370e6a17d404c8bf3086e306c26783910762201442e8787100e212c42f87ed0fb60d7c2d6859f06b20d2c265816d15fe05c40f98c4f020a314c50e86bd01f507ce39b87350b3e0d2c1af816d15fe05c4150873918360264395835903a61a8c1468b7f179a089c14b830d0cbe0d040f98c6e89971ce439d84750bda172439b873511fe0e942598747002a03f4419800a89531cdc39a8bf308ea1f6c39c88ff0e760d7c2d885ad0b4e0d741ac8035015a25440208a1d020a0e942f684b30b9212446058c7b192e11bc64542a189960a8407a879708ea1f6c39b87350e72306c39d83a90f9a172c1dc85ef036e12a46608ca9195a009400880450ec6) (ReplayFast.packedGroup 6 0x25c0f7846107e2004c2ec85db112a341c68185ff108e27143d487f7032206341bb84c9075a1f143de881104ee0f441e98613085e155c295882311fd0eb6264829907e207bc0f481e705ae0c1421b822110121fa41e883d3075a155c29587ee912b004c1f88a79151a19bc0f781e703d2004c1f885ff138a0ea41d183a50822106c25583d1101209dc21b889502de30843fc4a8d83de079c0f4801307e234342ff8437138a20243e14a798f8a11dc40883730f871f0c1e849e18bfe279a230c5db012e11844f08a750bb23da253ac5c9143719bc1b48c9a93c317642ed8f748ff3140c28685b488c3118404b85ff0ff219bc25584b1096627843e288110bb6279c7668cff1a02286c1d1841108360f542da84e914e7120c2334a1b87861eac6d949e183de07a42ed82b9096212ac33785ff14360e8c20d8a4119fe34044f04a418cde279a50dc4b1095619bc2ff839f077a0ee41bf8cff13c316d428186f70a92119a4efc3b9078636e23fcc5ff0bb627e47b6446183de025c63683a5087e1a7c1e083c3085611843e285db1d0a277c4e88db288c307a40f382b90bfe109c21587f90cde176c67f8d010b6a140c23085490ded1fe67b682091d1d11b6337846883a307440d84097812e27842368a1b0bb21fe47094a3d9ffe11723fcca4108220e8c1d48365078629841b987f91fc228f2530c0111add290e4ee837294830f444078fe106ca28f622c846f1c3628762ff87ca943727ec04b8e109433074414181b293c3127404b89e11c25285e1038988909b21341bb49e188da27ec04b849318da10441e888090fe60e941e183a91c221e2c6b7446d812e27ec1f88e1084570ea41c340ed87aa3ff422d409788da07bc4fd80970bb203b42758889045626d61f88e308ed708440e6c1cd036113ae0098e3081db11b44fd809703de1dac076888904570f4c27581ef11120f4420887c104e21b342ff88470f5206340c881b70362081c0f387bd04ee184c30a8657045610c417186b70cba19e44f040ed801a004c00780ed08a626dc6b9487d884e12ea3b5c3f108da27ec04b81ef0ed626d443e8a15142e001422e84e91c0a218c16880bb817604c250bc3651be63814338800b133e01840148de0942b0a243e04a1383a60f0c0d881b30746191c14186cb0be91f2e33487ca8ed70fc4229800d001e03b43b589b783a60f0c1d183a500ba109c26d84ba8ed7003c1f88d7281db03b46b981d3078606cc073805c81db0e941e18d72812f128424e80ed0ed6124c0f785ff108e1ea43fb8097111206344db81b71da6284614481b2812f004c04b8ed28ed7124c636841112a22842076c3f1093a28447184097800200340078db503a603f40d880ed00ae081c10b814b012e079c74580770ed61f12508c4a109260d941d28df30bfe19c414485c30bc606ca506c6cb0bdd282e0078d729413003c6ba4a0784aa1162307c46b08b507c6309860f03e21c2221bc30500261e943f98277032206341b9861305ae0a6411084370b1128163a981e694030ed41d149ff87720e8a4fec01d071126e60dc89b893cb00644a447ab801e2662236c5db08d91c4e3d183408d3f0ee41d2446d8f5611b434f86c98bb23ce234fc9fb13ca07bc2ff85d91a1234147b483f10026211c3d487f7105606440c6837710a209440db846b08de3c247bb86690b8e1a7c2f886c908ba1994274871293cb17fc1d489fb03de17644f249fb8bfe27e633889e693bf0f0c1dc89de88db1eac2368e0e93ef17c42f682b513eb136436549f187520f0c3c58da688db19c40f785ff13ce27c41d1841108da403c4f9c3f11c4111b62ff86cd08da38824f8c3650bfe170c0f789e707520f0c2ef89df138a36cc4f882b905a207a478387c5105e21424f8c1ef13d20084742842b049a1944128820713df06444f6cfe703cd27a60f7899e88db07bc1f88013108e0f444e287a90fee20240c8818d06ee09dc16b846f08da184c30a88ff13c31c242998856938b0fc44f047ab893a17fc35587ab1e7219c40f789e71ed20fc400988470f521fdc0c889b704a2204c4e2824c93cf0d8c80649e59ed2278e1f8801313c30dcc426c8470fed1eae24985ff06ca0e9463683a907860ee420886710b86171c4f081ef13be21343d587c504a211dc408886307aa26dc27b8f0693c3369c79b83f10f163f241e8484d83de07a415c89df10a61eae0c887ad0f5611dc408884d07aa26dc22a86831edd277e009800f1b6527763f9800293b70ae4138824e93b308240f349d781fa017244ac1e90c2a0ae444a49d5838e0672389c2c90e25274e3be874893a300843a649cf8ea2204c1e849cd86c2272e163824c859f18ec32e42c985920b3a389c6690bfe1be437b87270e260d82167c2cf06c1272636d85c2938f1c9432649c58ea6270e15c81e890df21bc2998708938308440e181b0937f08440d8478b87e21e2a4decd8f00223b024ddc26910c526e6007818c936f0fc4009837708aa0f4a4dac4f710fa22244d9c85113630f5424989a5882231b24d0c4f707460e94208849307aa3ff4428498d87e226344a8499f8e8a000c7e087a5133b07a40c882b910a521f641588271f821e9443e499b874620ac208880d07a92666011874c932f085c0d8499587e22544009898d908e10443fb83a307520dca436c42b0745211e7e0880d108e)) (q (ReplayFast.packedGroup 6 0x23060f688c0960b21fc103848f186e00440f383730fe61ef2247c013091d2c0e00987c09603004c7e744c989920f4257fc87f0e761cd41ae834b043617e4215864c95fb19b4574c5f90b852b9e3f9837495232a4432d4ae38e761cd41ae834b0436109432648018cde2002570c14d00f502f61b38517025a119c05e800a8947128c1b94adf8e761cd420f864c8f3f1e7c0f54ac585721bc2553c46f08ad2a962e885c295333f4c3d68a990f512a8640883d2953f14cc3f64a9d89ea117254cc8111f820f5434ec69d03d11dde3bb8854952b13d451e4a918c762262547c1c703612a367e081ea90ff1cec39a887e9503130c36783d294f305dc42188410eb21e1404f833901f5293e10582f50191152e2a582ef0415290629f8522942b19c44ee4a1385f20802502c32502d527c626e84d507412796337851908cd278e11980ae93bf14cc5a0480b87e20ddc1e9846b10151d3e3a781e893bb099412641c5838a09fc0d949d78af205aa09cc369027127363a487910225272e0b48094936f0bcc11783608c2b00842fa45438df21bc42a1861490fb322c6448360903b106440e865c833317640cc41d788de1a120ccc5db012e273400d80970b96181443e8199039226da0ccc0970b9634246828671033207640eb89cb06c20b3418f824e939b025c265887d1c45272e338825f1395271600187f303e126de0d0819f05e6213a4dac4db096d13fe52e86c483cb079427f47438e861c824d2c80d07a52656133824a931b0d8c7f449518bb2388a137c26f091121f604b85cb1099214e0088a42909b0d947fa47e98b96076c1e185f08f57116435bc3a909260e92265c1c9036113265028812886f0f1c4f241bb896604ec1d2843f1099025e04b81bb07db176470941f187e20dda04bc437012e19bc1b485ff037618144f387cb0d9221f4265846b0d6e1fa43d583f106ee29e43fb880d07da0f44236841109560dfc1d184c9040e07ac15c86f70a9207c41a8871a8f571b242ff866f13ce1eaa426c3a508da0f043fc47e980221eae241847d19ca339c0f846b78d9230d461b848308fa07c2308c0230beb1d14521880d0f85132e21b809706d217fc3e5887d0d9219bc4f381bb08ce13a426585f507e200441e988090fe60dcc1d483a318d610ac208866f08ca12cc25584670a0614642ff83c9026a1cec6538ccb19aa193c10387668beb339467383c8899730d461b83c98cde119c23284ab0ff10eb67e2818c83e31fe42da84b108d906ee04b843703760da42ff87cb0cde170c2e486050bb207c4265846b079217d41d685ff0cde117c26a84bf0b321c9437c86ef05e21c6a2fac5f5001a003c6da81d313ad17d60f78a14875b0eb423643c983de0fc4009884c875b176433781ef06d217fc2e185c9075a0f22286c1ad0be9132e2ec866f03de0eb41b485ff0cde170c2e48467079313a44da83d283e30da42ff866f0b8617240f783a90bc6177c0f881b10366346468d820703ce1ef43d2850d090611f41e4846d0996193439286108793346c68c85ff0cde1fe41e4843f1b6a193400786ed10a60642286c66f08ca119c26b850d0c230a2425f41bb886e025c1b485ff0f9621f4364866f0b8617240f78605075a1eac1f681bb07460e9420884ab12a2263400787c1108e18440db818d0f523f040f482b90dee09342a4861585ee1c6a308c1b107e7191c2fa41bb812e10dc33781ef06d217fc2e187cb075a21f43d583ed0d921dac1d485e303e206c40d9820704e2079c3de87a504ee0f0404b83690bfe19bc2e185c9037626321f6c4e908be26941ea41bb83de003c0c681bb0322025c33783690bfe170c2ef83c10f961724302846d092612c41cf837f0d6e1fa412986790c2a18441f983ed0cba217c3aa809b132a152c2a48a81079e2a2a4cac5b506a205ec0fe871b149d1fa669387e8931b30f461d87f908da12c424185b490fb0f0c0e983a3074a06c40d984ab0c8e17d4423c2ab0d951eae33781ef075a1eac42381ef001e19bc1b485ff0b86178c2ef81b1040e079c3de87a5032209442ff866f08ce11941cf864d0dda09323d5c66f03de0eb43d58847874610441ea880b89d2119a3d5c6c906d217fc33785c30b920ea41e081f1187a30ec3fc84668d93106c1de83a2875b202440987a50ea607a40f382b9040e06c40db8853031507c60f789e2812f10dc04b81f1075913260d885e90ca10eb604b8e1683e327ec0f885d90bfe069426481ef1a6e34cc7bf83f10026271442387a90fee06440c68377075a19f440544c98cea17fc0f784c9131a07bc3e0876b1a42348c36487bd0f4a06441288671050a09fc4e646c983de07a40f382b9040e06c40db81d3031a36e43d689830f563b5a264c00d0026003c4ef8db9074a26dc2578a1283e327ec2ec85ff03de069436686c91a6e34cc7cf8f7f0b8e0fc40098951108e22244e287a90fee0f4c1d4842f032206341bb8557036e0eb429584c9109217c43de888f0cae09dc0f846c98bfe07bc1b287cb132a3e32230c3a310fa0e9221bc5db08c210dc36444618bb61182411c5c907720e2a230c437012e3cf423088231e6d22564ee837690470fc441183d108220e8c09d83c313e23afc6d387fd0022008c3a848238cde338467188090fe627c41d183a50836109c25587f90fd329cc2da44618bfe025c5208f3c886f) (ReplayFast.packedGroup 6 0x13ec5f287b70c12181c8074139803e069439d87350b62167c1ae834b12e10136045801f016e01340d2803d04f21cec39c835d06b217bc2f685dd036e078469d8ce91a8e0f1c0f78a9910fd013600f81a506ba00f439d87390e6a0d64208864d0b7e04e41bf87c700c2002c2f785ed009a078209cc08b003e069401e873b0e72169c2cf835d06b217bc2f681e1009a04e43e3852303e90dfe04585a70b3e14740fac35306ba09e40fe801f034a02dc01e873b0e721cdc39585b10b4e0d642f785ed071a07842fb83c7080a0e1457f893f13522d542618b4916b22d6c5ab8177086608b426982a30aae14bc18482dd0fdd022e00f80b70e761cd41bf808b03ea17fc32782070822069401e82790e761ce41ae83590bde17b42ee81e11a7633a41e381ef1a360fc4264438d807a1cec39c835d06b217bc2f6805303c10dfe2d8859f085a07d2045c01f011609de030803d0e761ce42d885ad0bde17b40ed898d0795007e2d8859f04ee10b400f85ff117a1dca00fcca10dfe00f42d8859f04ee10b413c835d06a61b3400f87cd0fc207f41b1837f00c21f9a1bfc2790b62169c20586cd016e1cdc2cf835306960b4c29186ad0f421e5a00fc03d0e761ce42f685ef0b62167c13b842d016e09e42d6835d06a60dfc0ed83cb06c6007c005820100c20e323b9c0b704f234440cc8d148dff31cc13c83818f9a2bfa13bc27718e50dfe13c8d11007a1cec39c85ed075217bc0db835d06b2338c0f081ef078e0e046804277807a1cec39c85ef0e6a1dd43e6865306fe17fc1038217035a09e413b83ad0dfe07bc2ec8d3a8dff1764674427786a60d7413c81fd016e09dc37f8c310826311213bc2790e761cdc39a84c916c62d9c5b2860704ed1bfe05b83dd19d2104c65343dd801e1f021d6c27907b902de01e80b70dfe34c43ba8c49004e1f34676800f0e761ce42f781b704f235340f783ac816f1bfc13c8d4d007a1cec39c87370e6a1dcc0d8864f0ca606dc2ff8d530bda1f3408283a9073e33b468f81ef1a9e123c7e980b70f523f040f486a50d5e1b44607477384f2353437f803d0e761ce42f787cd020a06b46768d1f03de2c0a37fcd0b0bb6353a1becbe502122a2a01ec03d06fa321a353c4b308d1184e27d82c11fd9125613c88c11ac90df62db873b0e6a193c103864d082216e41be849489331cec39b8772892b12542e48384892b172c650803d04f216c42d3840b098616dc39d87350c9e081c32684110f3200f413c85b10b4e102c1a9835d040a1cdc57f8b5a870b0d741ac835306962ecc1f8815a87030fc424742e7851203aa13bc7991ac9056e13c8c9081ab09e40f78d5e813313dc22d407b80260dca03ccfcd07a500f61c285b715be1ce439a80791a8600f403d86af0d562df203dc2791a7607bc2e58ce8807b167c2d6803d00f212dc13c8d3b05ce169c2e485c70b96346c2488d3d19d211bc0f78b6880f316dc39d87350c9e09e41c0807903de17642e58cf680f3167c2d6803d0b6e12dc10380d505ce09e439d87350c9a109420886a70ff6127424f8499092a331401681e70f7e1f143de8feb0f2609dc03c807b0dfe0264309843502b51bfe01e82790ff616e42db87370e6a181c21d815b09860f5c37787bb0dfa171c6b3415b984616e42db87370e6a1cac18a87b311361e8c424815b0a7a14bc37f8115158a35aa353c7350b6e1cec32685b90e6e2dbc5b986a70c0e2d4c1eb86ef16da1b3c41946a784f20e062ec8d6081ab16dc39d87350c9e1cdc39d87cf16ee1ce45bd80d5007a16dc39a85ad0b3e081c25b8b710d4e19342128cc508220e023e7c5cb0b92171c2d385ad007a124417382790e6e167c3e78d251abe11bc25b87fb180d1f3e0f787778bb233da1eecd6103de33da1c2c27906ba0d4c2e581fc8703035401681e70f7e3fac03d80790bb20c542b3822d08761ddc32e42e7807a16dc56f8d390bb2356205bc0990c0e035201ec0b7070a0f742db82e7070200f440085bb0b7216b42cf835306960b4c20f824d097e3f8c2324385816e00f42dc85ad0b3e11a420f84be8703019428b83e485cf16c42d382790b7202dc1eb84670702103a05ec6cf15b902de2db837e807b16dc1bf803d0b7616e4234846507ba002c1c285bb0b7211a41ee800b0a2e11942cf834b0f9e006c00a80b702d603bc2108289100900f62dd85b9017a00f458480b905ce1f7201ec0bd096600f205ec5b7100216e41a9834b049a092c16980e900ca02f201ec26500790b9e1ee8466807b16dc40082790b62169c1a9834b007a0a2417382d30a2e019420783e4807b16ec2db873b0b622b8c402803d00c6066a584c5bb0b720d4c00e84870016119c09080c4960f1c0c3f74b0584f20d741ac8353069635940f78cf895ff32440f78c6e9183354c1f88d2c827f05cc172813e8d3b124c22e45138d3a1cec39a81e70a260f5235fc01306ed0df639b87350dde1bc427482b91fd909e613c83a906f909e639d873706ba0d4c13c85cf020a17e431981fb0f9a320c2ee8c7284f31cec39c87370b6216b42e285ef0bda06dc35f87e10796076c2fc82790c660fa40f6887f091e338c2ee8ce890ff1f8468d85dd1a011afe35f83e90e721cec2e285ef10fe2bfc0d687cd0bda0f0c39b8b0519ce30f400788c10f812c1639c873b0b8a17bc57f87cd0bda0f0c0db8737160a))) (q (q (ReplayFast.packedGroup 6 0x256c085897296272a240848af6961f05fc0bd891f0b3610cc543864314fd2c36084853d15f129e60bc817b02fa25fc0848964809b16a41a886cd0e3205fc0bc817b02fa131c3968b09160a2b544a58be514d627ac2b3853d161a08b4114822317c22cac02685e70bd2191c5f18bd317b6134c020843900da29e2586c17b14d616a41a886cd0e322f9429e82e902f22b542b3831502fa27ac0bf894b0e5a05bc586883b113a1ecc5878be10d4a2f8c2f28bd3087213443f74b0f82de20ec430817f0b36252a586c17915aa159c0be89eb02fe252c396816f053e0a8c5958be30bce2f8421d85eb0cba2f4c42f84d110912c2e04f87590e791c4e06882950e260572584c17902f61b543688352960b05e40bd86cf06970d2c56d4b03854a0a32388c5410e212bfe1d18c6d0752124c4004ae38786268256fc2c504992b760b9817702e224440288a28958b15141054ab5943a1ca2074c0e90aea05a2555c3a5087e31b2550c001029a036217dc2fb045e07ea54cc88909f23d2a540c3e5087a0f9a510c5fb0cd21c3c37b4a0380320e224eac81307a9273e2bd87288ec30c5c0d18761103126de30083e68aff0d8c2bf49a3877217242f8498d8b6616a44f385c30b8a103a4bec17f02f2108404744a38bba31c224cc01309450cb63c2898e86570cac1968499013525c61748708927f19b4125490f8bb63262042c4430109230615682a5036522f61328488911313e422e487f858a00f2101c3c3074507fe0ff834f040521d60168413139d1dbe1aa834d054a0684827819c8b3708b421d865c89830a8c26980f90ede027a25ec4c10b3612f242ec36506ce10fc216484187d60fbc42046c185461b02419c57b02d920b627c845a902f16f4402c1b50366092c127831904620ab4131803c83f3137426a83a483ef07e40fb803c900311643fdcfe506e91fe6031842107c51fd663686510ca617fc2d847e18c0210941f1428b851606d23efc49f08b11f760d9831f054a007a3e7c2a903651f361d18c6d09ae12ea042c233010a02aa2d3c30f0df219a438d45778aee169a3e3c3a318da0d662b483588f7b15d450247bb89ea03b23dbca9f0e111ea626a84be8f43085c0da47998a8e0412206c19f05e60682204c40d0b4a10223cbc01713a91e4e15980ea8f1713d43ba446d8a2a11b23bbc1d303610d6626b83588eeb0f547fe845c8ee7150420343fd87fa0edc0824761854e1ce239dc32101d215d40b64739846e0bb401e42e782f205f41734737803605ec0be90108e6b0074062472b82f605f4062472382fe05e40be8a03121e01b44be46ff82fe05f400a80568deb19cc23246ad8c6618d417b854d0e2d1a762ba81668bef15c408245b58ce209321e8c3f107a1089e3048226827b14f4299874b0e160b0409e4227844e196a2d8c5730b4d16b604980910aea03a4190806102d1169e19187288b3f090405745138bc6170a264c7190bfe130e3e5871a89331bd407b44958d160bdc2e185ff0e31123e2dd85ee87bb145433784668793198432843ad8a82151c233438d8906032c06282af20090e163308634803f007c4db41bb803e06ea1c0c01f07910d8600f87f88593007c1644359803e1c8a123c01f048d09e600f89a2820b007c2da403d86c2007e01e8279003e04142de873b0e6a193c1c08ae2807b041439d801f0b7a1cd43278ae30f9a2b7c1ac81050b7a1cec39a864f003e2b7c5718739007a17bc0d6877507ba31142ec8c5286bb07bc1ee43598eee33a21a9c37d15f10d2e0858a70820b007c1b3803d016f18042e1404d970a2e1c3678b8280870ddc23b8866803f007c05b8043020a013402180b71a2e176c6b5404d869602dc021804d1a5a1f3458280b7008600f439d87390bde1f340db848f19f50d2e01e873b0e720ea42f642df862a1c8213bc46f10b907f68348720820b041424a41f594f62bac0848bd882b7146409640d594422ad40868aaa816f007c01e884c809b041400f4045911e1d5409e4043816e056c06a83f1009a010c2d885a704f2007c08284050e6e0d741a981fd008a0eb45ad40d5809a007c0828d28809b1ce439d803d0bde0d742f6801f07860d6402181e102b606dc08280b7009a30f4673800f03de06343d488891f82144a026c739003e056c2d885a704f2041420280b70e6e0fc4261804d008b010c01e835d003e02dc0ad83f10dfa01142d885a704f2041420284c30d9e1b342cf835303fa12643ef851c808b00f439d87390bda0ea42f781b719e60354247404382b61f3416f8043008a07d437e85db1a2507d62d885a704f2007c0828405016e0fc426187390e6e0132022c01f020a176c6804043803e041469480b7003e041401e873b0e7217b42f781b7075216c42d38279080a056c3e6804500863452022c01f007a1cec39c85ed0786314a021c3f100221e2c01287f50fee1d84406804500862a0439d87390e6e2fe45fe82a309a610ec11686c30cba18ec43a41398ce60932045c3d508221a74636404d8d4a2ff200fc139009a022c00f80b70b4e167c13b87c70a4607d410385dd06950dfe16081ea869709e439b8d3b1a8e336416084fb17ca07ac3db87c50c0e2a820fac73b0e6a07d4208865283eb007c13c834b03ea20b21a5c01f0116205a0fac0b7003e022c09c804d04ee169c2cf85230f8e1cdc2ee8cd90582) (ReplayFast.packedGroup 6 0x130e0bc817b06fa131c396831102fe055408589171192156c58a804d02fa1aa4390834b061e225c44d889d0a5e358c52e84c314de179c2f28b1b147d130e0bf817b122e05bc15184d30d8a212438184331076299c111864714a10df6188817f02f6055408589171192156c02685af06ae05e40b7837d14da1914321863d0d522944533809309860d2c111806b086632ec663872f143a330c3658cbf14de1aec35e8b0686fb05ec0aa810b119216bc2d0835706920df455a8a6e86fb05fc0bd810b122e10ec11687330ab62c540b784d306fa05ec1a885a90a5e29c438c86dd098705ec46483510b5214bc2958a7114d21a2438d437d90920cb642f865c862305ec0aa810b119205e418a8311098e1924528415582f205ec1968ad502aa2f841be83150622131c3228b8286fb05ec1968a6b02f22b5447a815517c21aa41be82e90a7a05f44f5858d17c6134c15184c302fe252c026816f0ee2131c2b3872111362274424883b0866088c3dbcbdb0c8e2e0a3b8c17f129605e456a816f0c8a190c5c18bdb0446159421987ee85bf159c16f470190de1b12354c3510b5213220aac17d065a27ac2c68be309a60a8c261817b14d605fc4a5817915aa05bc1a885a906b608b421d814906fa1c6c380815505c20b945cf8b4b12f600fc3548b2a8e0323d40bc8ad502f60c5438084c682ab08b41a0889311c620f40a680f6829308b426982a305d205240aa81510682238c07b414985d214f421d822d09a60a8c3f7814f02911636261832d11ea05f44f5817b02fe252c0bc8ad5009a16bc1ab886b0b1a0a7c14a829b16562ec45cf85e7104a2f84263843b0ace1b2c0be89eb02f629ac0bc8ad502de19d4348868f17ba0df429b84cd0f6d130e19688f502f22b54026817b06a216a4396872f184a131c1be86dd09851636196830d10d616340be89eb02f629ac0bf894b02f22b54026816f06a216a41ad83411682263c4718aa30a661ed45e98af7165600fc3b88bdd15161c6c1be85e50a7a137c0e08be1030218241028b4a95ef0cb4186886b0b1a2bda186c8f502f22b540bd8315061a131c4128bb090d705ec1968a6b02f22b541a885a905c20ba45cf886b06f92bde0be89eb02fe252c0b78341154617ac5e94aa391c613443e84a8b8cea1a341be853d0e1116360bf894b045208b459585e717c10cb6026817f02f205bc53c858d02120b6c49a832d0b1e161426684d109a62bc45728af715161a5c585883b045208b455185e915e92c2e0bc829f0bd62a8a34bc5af06ae05e444886cb0cea1a3434b4af98b5e16841ab8349156b2ad43654a8b82f223740bd830306122b2c1b8c825098d0cb60bc858d021205fc49a82db14f205ec1b88aa3007e08a414f832d098e2a2c57a843b12f52a2e0bf8179126a05bc321864515de024c56084330f120c1460f8b0a865b29e414f817f02f2042449a82db02de1cb4184832c86e305e42c6810914f201341b8829505460a6c5658af7158e179c2028af490d71a3c38d440582f204240bf893505b616bc33d8847161a2be433a8709080a2232412c5af0b420d2455a884686e31634084817911ba05ec1b8830506122b042638649904a19242d083490e5220e633886f6904b0d442d485a78e021c6a202c63b0b350dc62c68109080a05fc0bc8935009a05bc0bd83510b520dc4111822d15822bd432085e90c8e19145728aef098e169c21c85630e321c84586886a86e31634084840502fe05e449a82db14f205bc4c787850fa22b941b885eb15ed1a5e3848af886e31634084817906e22b1c53c817f126a05bc20282db131e1e141a087d115ca17a457a8755107620e444883510b52209438d86750d2e2bc429b8a8886e305bc2c68109080a0b6c4c7878514f20dc407d4a8981f6050423c80370072290a412c58d05b60424026817902f60d441ad8b0d15f2137c38486790c122b1c35480d48fa3010407d440582f21ccc3988af50bce2bda1b8c1790b1a042446e83510b520dc439784c915f10dc62c68179021229e40bf8935006e00e43a887fd00822b9412888dd05b601342d7816f02f616cc2d483410eaa05040fa87d115e20dc41bc8d2b080a178c30185c30f9619bc24847d182f605f423580c6865b00fc114832d01f516360bd858d0fa22a2a38fc6a50e3d1f460bd85a906a21c6438d88cd14391c062d08349156916360bc817b14660c1c0bf891f14f21bec16e858d15120a8c2698701061e1f44111822d14aa191454347d18df60c3c151872f02f605fc48f8179146605bc41d885b104a21843e88b0f0b122a1c321864514fe29542b2806d08321774106470182f605e402685a10692358c39484c702f205ec51985670e5e05fc48f816f16322a1c116843b10761fbc43c87010d892c660bc817b1466159c397817f123e05bc39088971136227452e883b0d8a088c3808a551092191c2198a7e8b1b1bec53c8b19061e163258ec691150516360268d6302f605fc48f8179163a2a1c303860903ea292c2c68c55008200fc53b85eb148916362d985a90b1a05fc1a8835b02fa017c0ed8204963b05ec0bf891f02fa179c2f28a451637017c01f8c5496331bec2d785a106ae0d2439486cb0bfe19a437b404d8b420d24366872900992c5e0bf8179125a08b456b4a6f82f205ec56c810b14dd0d2e0bc817b06952c560bc817b02fa)) (q (ReplayFast.packedGroup 6 0x25ec0fa8bdd007e0de459584910cde144a0a4c17f129605f44f5809b16961a4c5e98225014205e456a820502de11d4438879b0eaa00fc3c28b2b01ee17ac0a786790e620d0206bc17f1296026c5a5822502fa27ac0bc8ad5040a14f406b867909a60a8c3b2814f0655035e0bf894b01362d2c112814917c21cbc050817d13d608140b7830d0bce17945958bd3053e2a8c1a0409b814205fc4a5817d13d605e456a8205009a1a2c1a9872f0a7a1a2419c8229045a2cac5f085e70c4e19e45ec84d3086a026c06b879b02a21e1407b46898d160d4c0bf894b02f22b54026814917c2189c5ec84350d121d6404e806b00da1eda344c17f12960134345835302922f843138bd901421e740a041498a7a1cbc050817f129605f44f5817915aa23d4102804d0c0a05bc0bd8149087619e418686e110be218431d889310761a2414a8b2b0cee17ac4128bd3098e13442b388428d17028402686250c5e2f845ec853b0d161e7404d468b82fe252c21d822d009a1814170c63b0cb502860bf894b02fa27ac47a804d06a216a419982e505c20ba45a58be50c4a186c5f080a1007e01043458b2b17a619d438b86710a2502860bf894b0876013430280a11126217c32d468b9696013430d8b9f02fe252c0be89eb11ea00fc0208039006e2cac5e9874d03261eb40c585130d1633c238cc70d086a2a7a381c17b02fe247c5358205009a08941168a4b0c4a1aa2380c62316091b7621a87ed102a0fda347c2050e02013451086750c0a05e40bd817d0992131c347817902f6289c18a855b06962c1429786dd0e091c060268a210cea0814302817902f6043408784c9098e1b542ac83090d7a28e416e87070dbb07f444246bd82fa05ec347c68d0d1e031a35dc17902f608140268a210992131c519830714f219d40b782bd16121a3c52c829b1682415c12b46a982f205ec543810915e91a2601f80a08cf3081433c8be286a708140bc817b06a519e60bc817b162519de102817902f62ec4564810b14b519262e286610bd918f62ec8cd68c13192c30446298bf618a44e446098b8a17ec33090310c0e1b6c31846078bf21984327455d845a10ec2ae84c28b1b198402645898bf240c2264c5a106921ca2261c22d0cb51256116843b107d0cb61b485c286230d9c552420582f205ec0978c64809b05e40bd812f009a31920aac06302fe05e40aa41c183b6067a05ec0bd0da61b4457d40bd817a2b520aac207011901be2ff8838809b05fc0bc817b009a0554037810f021a24440e08a35045a10ec1028311098e0c241674311840a05ec0aa806f021e05fc0bc810d1222070451a843b0e66230c0b783510b520c442cd885f109214bc2958a39145e1c6438d86dd0d110c460bd8179118605f44a984d315f228da102c17b02aa01bc086810f02f2230c1a885a9040a0b7416b8a39144a1c6c34a8494840b01bc0aa810f021a05e40bd8559098e155c516864b14460c140be895311862be451b82a302fe24440e08a35087608b40b7858883830554037810d021e05e40bd81c10ab2155c2638643145907060aa806f021e043410281c102f205ec46186a914720b74297872f02fe24440be8953009a16bc1ab816f1092165c44783450e1219d41888a2900820cb43658a36865b05e40be817b12a60a8c07d4311840a05e40bd817f122205f44a985e50bd228dc50f82a3007e03ea102c17902fa05ec4a984d109a628a42f28a36838301bc0bc8155021e04340bd88c30d5228e416e872f02fe24440be8953009a05bc2c08433087228b451486430c8e17942638a23146e0c2411182a30e8501be0aa804d02fe05e40b7817b06a216a458a831111a6289c496858d038229bc151806f0b0210ec2198ad715a2190c32384c9098e2ae41a5831304460ba43a1406f82aa2c540e08a6f09a60a8c2c6817902f60c44513853102fe24b40b7806f098e15642cb8345040a1f442d38acd007e17a454d406f8b1a055458a81c114de134c0bc817b0622289c298816f0986165c3ae817f125a0cb456886070c8a2ae4111806f0139181e0bc83110b1a055458a81c114de134c0bd8a270a6205bc261884910be2b5c58b865c8b4f0d1407d44c3862205e40aa855715a20cb63218205862205e456b8155162a070453784d3054605ec513853102fe24b4469804d0d52166c1a5885705d214cc38084df0cee19e4303860915a62b0c567820501a907062c681790622234c0aa817b09860cb40e0855915f2131a2c6c1790622234c0bd83510b521cb439784c70b4e2b6a196c1790622055458a84d1159a179458b817915ae130c0bf892d0bd62a6c01f80a111260cb2261c17902fe24b41bec43b08722b5c2f28acc838305540bc817b0622289c298817f125a2c540b788490fda165c44787b90e9641ec1a281c115ae179c2f28a9b159a0a7c3e841c182aa05e40bd8311144e14c40bf892d162a01341a885b30b52195c116837d0cea1c6c1a584df0c0e182456780d503822b4c1028ac305361f4439f8acc840b0d442d985a906b6081420785cb03260de42f841c182f205fc496835106b619f456182050302064c54d803f053e07021bec17902fe24b40bd8a2706a216a44b88adb0e361a343478ad315860a6c17087d115110c460bf817b02aa042c48b84c314da10ec116817906fa131c188855b009a0b3e39082cf1131) (ReplayFast.packedGroup 6 0x289c29888d30c0a0d442d488570a66137c1a587170c52182204dc06b040a0134302817f02f205bc0bd817d0136042c298810d125a25cc4698ad9017a17ac2f38acd06fa2b5c26887330dc2217c5518849052a15641b88676817b01ac102809b021605e40868ad902fa25cc0bf892d009a05ec54d803f017a288426486bd098e2c1437f8c54817b0814035809b021a05e40858ad90b5e0d5c365409b80d6081404d817902f629bc0878a36813701ac2d783570d1e1b2a035c20502fe05ec04d8a6b123e01ac114822d148a1aa4084804d013601ac102817b14d605fc48f822d0d5202f43818353044a292c3138a7b0a7210d4310861706720cfc0bc8a3302fa2594466860502de134c06b80f901a2054452f8849111e1acc52c82450b85035e04d806b0e060d4c0bd817f123e0894525804d040a29ac11686a90c4e29ec29c83330c0a1e0c29981410e15034e0a68153110e03e205ec17b02fe247c1148a4502fa259402085e914ed01ae0bc817b013628cc0be896514d6081408880bd029a034c19882d714b2035c33c84d301ee05ec04d80bd02f228cc0bf891f00d629540368a7f0c9629ac10284c702ba054c18381fd0f01034e0bc817b040a026c08880bd146605fc48f806b14aa01b453f864b098e1cb40a68a6b060e05f44b285af06ae05bc06981f50cf204f44c7878501f21334365868d150507d626982a31325034e0ae817b013605e4519817f123e02f41028153022229ac183817d12ca2334026816f007e01045228a770bd619e439882a310b6263c8348a5d01a617ec39081f5098d05760bd809b02f228cc102811114d60c1c0be896502de0d442d4815c817b04440bd809b14d608140bc8a33060e05f44b2816f06a216a405e815d8d9a0af438b86750992131c39686bb0cf2134c15184ff131d02f60bd809b14d6081415d817d02f6026c4b2811102fe247c05e803f148a010453b85eb0cf20a8c3988a6b02f228cc18388cd009a05bc4c78a5d01a617ec0ae81f58db6144a0aec04d029317ec33886f881a705f40bd809b12ca291453b85eb0cf20a8c26983510b521c5c33a86c4817b044405e817b013629ac0bc8a33060e05fc48f804d0b5e0d5c0b7809f1126034c33c86cb027a19ec5108a59184a0b5c1a040d382f605fc04d891f017a027c449811114d605e4519830702fa259402685af0b4205bc39882a309820d0406680d101a60b6416b8a5f150a292c52c84bb0c3618ac122832c827b05f40bd809b12ca0a6c06b8a58822302f40bd809b040a05e40bf891f06a604f429c853503ea2a0c0a48111061e057419582df013d0cae0be817b12ca05fc48f8041007200dc53b8a43061b0de469542df829205ec04d8a6b06a60b74397817914660c1c0be8965009a18142d7835702de1db4449853306821c1c15186750d9619e20aec09b02f605e4519817f123e01b453f806b14aa081408884c7029202f4535804d0c0a191c16f8a910d5104460bd8179013628cc0bf891f061a29fc088806b0c962952088c09b02f60c3453f8353027a14d45418179040a14e40fa857d14d60b7439780bd14660c1c0be896502fe247c466816f0e26297c412867905461cf41a087590f46027c0ae80350082034c53b8a85073e0442186c17b01360d4c09e8535150605e4102853903ea15f453582dd0e5e02f4519830702fa25940bf891f119a05bc036871314be209433c82a30e7a1d64410809f006a010453b83db02220f341c88416829305ec04d8a6b0582081209ec353027a050636685a1069205e40bd820506a6026c53586d10e52131a09ec17b013629ac16e872f017a05e4519830702fa25944668205009a18142d7835702de1c2c447889110760a54151829b14be19e452c8825098e159c42484cd163a1b2a05ec17b013629ac0bc8a33060e05f44b2817f123e0814026860502de164c2c38435087610cc0fa86a914fe189c3118353024602f4385889110760a7c1518a450213179c33c40bd840a05e40bd86d1013b190c263409b840a026c05e8c1d057e027205ec17f02f2081404d8109126a088c1168ac10d5219140bf8179040a026c0848935045a1aa4026817b044a03543138aeb0c4a2c341a982db0c0a02f426f888f0eaa050204ec179040a026c08488dd05b629e40b7817b06a216a404e8585099a134c2688af10cf22b9457c8b0b098e20ec34b86cd16121a3438b409d82f2081404d810911ba29e40bd809d052a0a8c14d8acb0cf22b1c41284c701ae2c242c684050d51035e2d7867a813b05fc0bc82050136042449a82db009a18140b7817b0e7a20ec5a0863b11221d2c06b809d027a1fbc586853b03ea188c2ae86a8827b081404d810902f205fc49a82db009a18142be865b0d5204f41a9870b017a190c322878915dd04f60bc820501360424026817b0c4a11d406a409d82de026c16d8b4101ae1cf43ac817f02f20814084809d1269035e0bf8179040a026c084893505b60134302817b086a10ec0fa86a90c4604f41a9409b809a23d404d80a18b9a2bf204dcc9502fa27ac2d7867501360a541518677108e19e204dc17f1296026c5a58225014205f44f5820502de035c2c7858509a611d433c8755061a0d0206bc04d06a216a433a80d717ca1c5c2fd817f1296026c5a5822502fa27ac47a82050b5e05e40bd869317a605242c3853b0a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x107c10141fd8ea220c4416415389d2054a0fac41f07c605763e383e682a70fa41f2415184aa116a0a7c1770db9052618b887e827f14ec09f41418baa1d8209ec3b507f9048e174875682230a9c3b7410f8e5e1d6a086c53d12e1042e3398468821317e41e440fb8ce62772074c32101d103e6031897c81ef0ca44e740d7865220ca06ac4d9108d034e227859e817b19cc127409d89d2124c234409b888602aa035c6610bdd013629385990a49010610881b480730bc43718716806f05e40bd804d0c0a08140358037021a043c02084c7013a00e42be85810aae28b404d8a3905ba1c2c446863b02f605fc0bc89110c86130c51a409b82f205ec1028041098e01ac01b810f021a013404e803909e216042be809b02fa254c151817f1222230c398860502de13242fd86db0c52170c515862b01aa0fdc40d82bf0179027636684c88073081401b82bf02f205ec102809b00d600dc086817d021e254c269817f12221cc40268605013a218406980d505b2089401c85870a5e14b451c8a2b0c46196c51a4039912218140bc816f02f6165c38580391471034e0bd817f02f224440b780d30b2e10d421d8a2b0c4e28d2069c17902f6034a04ec09b040a01ac01b810d02f205f40bd810f12a60a8c0bf89110e6201340b780bd01aa0274069c52f0a5a28e43178a2a813b08140bd817900d600dc087816f01361cc4086817f122205f44a982a3017a0354269804d0c0a027451c8625092a28d205ec2d9044a20ea04ec09b040a01ac01b810d02f205f40bd810f12a60a8c269817f12221cc4026860502de0b74385883b111e08b41128849146a035421a86271455010604d820500d600dc086817902fa05ec08789530546134c0bf89110e620134302816f0daa15641848041147214bc16e870b111e2244424883b086a10ec1128a2b146a189c06a4041806e0c2403585590daa026c102810d02f205f40bd810f12a60a8c0bf89110e6201340b780410a5a28ac311862f146a035411682d90e850106026820500d600dc086810f00720c242ac86d5013605e40be817b12a6134c398816f0fd641a438f403982f605fc0bc8911086a10ec5158623146900de04d873100d60814026817f02f205bc0bd8b1509a60a8c04e8a21006e042c298892d0992131c2ac810900d605e40bd8205009a0274510803702161324263855902fe24b4298867501362c54269873102de00e421a884910ee03e201cc06b040a00dc085817902f6013404e8a210992131c2ac853101362c5415184d30e62181456780390082189c06a82e510e101060bc817f125a05bc56b843b01ed00e60bc8acd02fe24b42698731007e035c54d4037809a0274510820500d62c540bf817b122e02f40208039006e298c069852d0a5613bc5328a43061a29a2069c06b040a05e40bd8a2702fe245c58a804d013a288426484c7062a156c33a809b0546134c398816f01a603ec43b8879109220ec21a843b14ca29b43138623024503ee26980f98d4a1b02069c17b02fe245c102806b162a02f40208a63007e28fc11685e914d902f60bc817b040a013404e8a210992131c0358a270ab605fc48b867501362c5415184d30e6218140b780bd01f229b40698333044a291c313862514ca1c641a540d382f605bc58a817f122e05e4513855b01f229b418a80d3086a04f43808a6481f308b421d80d2817b0814026809d144201ac27784ed0542356a04ec17f02f601ac10280bd0216245c58a804d06a216a407d852f0a5a14ac276834b14ca29a438b8619013a00fc0a08a3e813b0134102806b017a042c0bd817f122e0274536843b045a026c58a82a309a61814088814d01f20b843c3414182f62994464817f122e010401c803714c6290c28983790cde3482088c17f02f6245c21d822d013e224c42f86e081f705fc0bd806b040a02f40858917013a29b42ad809b162a134c398804d0c0a05bc24a409d82f601ac10280bd0216156c04d8b1509a61cc4026816f0292027451f81110b2e0d140bf817b122e2c5415184d301f601042f48a62822301ac10280bd021605ec0bf891701362c541518731009a05e421a843314ca299c3138a470c8608942638315022204f204ec04d040a01ac085814902fe05ec48b855b01362c5415184d30e6205e40b78141086a10cc5328a670c460d2c0a786cf0139053e085817b02fe245c0b78b150ab605240a0843514ca188c1a58627024600fc1148605027a1c2c0a7888b0f0a03e20a4c17b0a5e14b41a5862314c9050601f822901a7034c2cb875d013d04f60bf817b122e18140b78587086a2994313862302460d2c41d88910e1502f60bc817f125a0814026817b017a2c5c112822301aa2ae43138acf086a191409e40bd80d605e40bd8a270a6205fc496809b040a2c541518731009a18140b780bd098e044409e8435087610cc5678ad715a2189c311864701aa0d2c55c82e50e160c4c4ef413d840a01ac0bc817b098e04442ac8a270a62026c58a84d30e620134302816f06a216a4424888f09be0d2c0a4871682230d442d486cd0e2e2c1206bc17902fe24b40b785e901ad0426020843901ef169c2cb40bd80d605e40bd8a270a6205fc496809b040a2c542698731009a18140b780bd0cc2035e24a8ad6817b0814035804d02f2160430280bd0cb6198456b40bd82f2155c56884f302f6) (q (ReplayFast.packedGroup 6 0x20e60bb81710ff2249c0de82a904e2005407e80b1016620f44c8892903c624b41778279041620e42a78930907b05c40bb892b124e05d40b98925033a060c6698ca5199200a42278aa110771dec7fd878f20de01da41cc17702e224cc1f48055039624bc1c4883386da32ac1048cfc8ff306f417c87f9103520960bb81711146002a40dc58b06760cd40bb8171158a082c05880b3126a15444958933127219f4410892d062e0b4c366881a904319f42c5833b066a1b4c40dc37b0e1106f60ba817702e2240c0de87f985f21d8c2d2820a837b05dc0b881751206165419e833b065e160c0b7803512d6206c4b981e312da264418f8233043625a40d2827f007a0bf417a898512de060c0de87b50f2e334c44b885905821c8411387f9130d206e121854a902b078c4b6454b8a9600540644805815608cc3294801879e35423fdc5c50be51fe632289808fdf154438d444f80521f72120c44f0481099e0c187a2828319b413381408fd70be401e82370472015a3eec9d30e2502fe121810b068202fc097813100c21cea3ebc17502e605dc0b88953008e24423dbc2a90f6d0d4e15283528fa319b4402428b8e1e17ec51086f10ada14fc28f4215842a0a2a3e1c0c320ee03223dcc66d04991ede26d88b28f471e8c7828efd09ea3bea3d1cf5d09f613e47ab43418ce6119a16fc2df06810f5e2a083d70a451e7605e8b0302711e6e25e84bb09ae0e8a289c08d0a2602423ccc67304951e4e3eb889c848309040554141828209323c4c427138d1e1e18082d110950d0626a83408f0b14fc26a856902091e0e1d184b68d3740fc2f8435986b2058a155c2a505561a6a1acc38f06b2119a3c0c163071613543cc477189f21612305c5c70c151dbe0ed88bc8c4b17743b7455d88de1572272c3670c49048e397812280d7171403540c1803203021f2c06507c90f9e03283e6844b1394112476f8bb639123b6c4e902651d962508e448ec31c3c37745e5875217923aec0f900c607d23adc5d91eb51d662ec8db08eaf004c707475581aa1d520e4c5cb03911d5610182a30786074c2b885f309b212ea3a7cfc513711d2e1b2819a816f0d9c05b474386ca287239fc0170341157641887fd0ab90e9e1d389b68e7b373c371c2030786074c00a86e28e670d9c45f415d80c60572396c70f20a51c7e24e8603802620021f2c60307c90f9e30183e68e33176c7cc47178e9a13b2389c17102ea0362383c0130ea11c0e10b81088e0313e47cd46ff829a2a62371c1b1010a016a056c23d01591b86103837e8dbb19842f846d980521aca311c6610c451b4633490328d9f1c3c35046c58bb6396a360c0210b3d1afe00889988d7b053408b46bb88de03b60768afe8d6713d4354c75104da204c4d8440588de101234bc1ed0f8117562ea86928d2b1d4c2cb469388de1fec04c468f87522b9a076c4f5082203b20d4c18d0352079a346c2511f8d1a2e014814d0cef19dc3a446898d5e1b6233dc6fb0dad1616014814d0b0a1d2233cc42b132e188c2f483a28cef1df4070465b8052190e250826c8c53191c2f846258c064022265c42b0405072626581c903421f740cf46238856085c3fa87a08c43213c0d841f58c0207d226fc02b09bd187e01583f68c3717142e58ec68c33161c6cd46178e4e1bc2304c32b09d917de10481ef03cd17ae1e88fc903e1179e2e28f9c86570fc419545e587d201ea214c41f18d91076214841d020917561d489a0852b0a541bb45a783da262a2cbc4f70b2d167e27b87510b2f20c440989b28afb109c63643e58a360f9206ac2a30b8e035229dc46f0af9053e29d814e8b2717147ca458f9e2e173478c44df8e9a137a2c6c6950de1161e06a82a28b0b1e4408b4581863e086a2aec55d06ed057607c815c8afb1d442b3c8310ffa10122aec15308b5156e0a380c6884300a43a8415d8ff210840ae455989ee3f2a29cc255073514b61f8852c8a6f104c26489d48987172c26145318b8a3b9a297c5c51e4114b627b8fff013311bc04c452b80263852293c5c71e4514962e28e508a2715e40b444ff875201721cdc46f0fbd0e5e1cd8397100113ce02b86a300b913c62e28e2889df081c3bb43e78a360f9a276c1ef0f5a1f1443d8fd289bf1f144ec44d3805a1d32266c49f006209b2264c02d0ea1037613880f501b9131e01383ab10a5130e2e485c51e91054627b815089830e743a887fe892b0b043a74475846600f222cc4a111110c96192816888af095422b44358ad6290220bc3f103221eb4195c47710221f0c03d40d58406074c0d881b301aa0caa202c7ab06e90ff624982a287ef0fc42fa43f38b6e405216cc45907d20b621edc1ef1f850f2615784db20090e5627b900086fb177474a437188de3ab21a9c31700790d2e0e981b286730c5c19c43458b7212ac0fc846486830f9c54085f6867f0a0c3c981b286730c640da43338b7216dc326861f0ddd0cb60be817b01850cae1cf83f2865312ac1e083a4862b1d441f487fd06ed0c36144824a861320c43fe8459072a0dd2183c3bf07450b961e084af07490b8624884e101850b7e29f854707c90b762db83c10bbe04142b6864c85b3209c3f986be857f176c74142bd8a7e0412151c3c307490a8627b8fd8853713d40f883f1052b26943fb424593e21242114d005200e089626d83a08447030c80980ca840b) (ReplayFast.packedGroup 6 0x11c0c180b301620c840ba816f0236075401e811902070054081811f046608de1188056830702cc058804704e20d541a682a7030607ce00a84f28307075408d815f0305075600a87c28237046c2a54183830606f6041807d031305d400a81858206047e08f800a830705d40bb890b120a241c02b8183001a005c66f8cc9005e1f720b2c16d0b3a005405580568243242448381e3121902ce0588047064205bc17c80b3002a1faa059c35503f6005c08840b1808e0c840b782a901c60a3405882f9007a072c117844e8163011c059811902de04840bb80b1114e066a058c04706420aa4071828d02de02c417e803d0396084422740b1808e02c419082a901c602cc1468797026604640cd83670b7e16ec1b186330c72153c2238406816705bc023812106420aa4071817701d240a40b485990ade15ec00a820b016202cc17c82ef05fa118c187828d02ca1ccc3cb80870abe002c45288ab1152099c4534165808e0c8415480e302d21664058820b05de0a3417e82f9016615e42bd856f02de048422781c702ca12a4099416582ee24ec4a18941127a20844a2413386be3232090c0e305520c8402781212052020c2274121809e038c154832102860c7c227411f916a078c45b41039176002a06fc5790ca502960ba89af135626b44d489a7079e0e4c697404782ee05c40ba8047120622c405280df002e040c4b58239023e13fc4ba86a300c23fa208fc1db01bd040e06f801702e205d402388b1014a047c0b289730206205208fc1ed01be005c088817702e205d40238903116202940b7819d05ea0c7c4b681e302ca25ca06fc0a50286037a081c11f1321037e052804702e205d400a88b102ca0294023817102ea037c081896b002a05dc48188b102de25cc0f1896d063e0a9c27f89750d46047e220828e82070be40fd40df82ee05c40ba8047120608e4119896b12da078c4b98015014a05c40ba804711620592023c0a502de0aa40a180fd01be013c18f83b3014a037c0a1811f030e04840b782a9063e01440598103028a00540b8827908f2061402381330892091c04a80aa823f013c0588015037a06742e8856081bf047c05980b1002a05dc0b8892b126624e433e818901be206464940df866a162c058817102ee24ac08f8939016624cc33e833b0312060412c902b11161c3430288a3014a00540ea81651426037c4934189816205c40bb892b023e24e405989330cfa228c0528143002a06240b280df124e08dc0fd41898b160cec19a817702e224940c4892706be060c1b7870c8313162c19d833503fe18141bd870c823f02c407e80a50286051400a82a902ee05c408f8189124e07cc02a835305f607ec1d9c347089d07ce0bb8171023e062449380b3126602c407e80a50286051400a85950b2200d449781f30afe0d4c11b81c7104a284c030855f0c5e24a4419893086a720640d0862b0e3507ce0fd81ff047608dc302862f126e249432f893110be0db43f183b2831305dc0b8811f1146029400a816501bf07b40bb80b302e224cc058892b114603f4052801502ea09c449681e31252157c492819d03063324412844100c224d4652802900ee1da43be80df092611542318cee823f02cc0528143028a0054154816f02e201440c48121063e07cc08f818508f107ce00a804700160d9c1b18352830b05c408f806503e631d41a98184863f0c7c23a41f3940611240f9412180a2013c05981450b2a16440b8803502420194030824115262ab45598ab707ea0ecc3f1885f11fd0fd61b5836d155e0d4e2248406831300542b082390c5606f40fd4187847207ea0c2c3f506da1542090c171002a02c441e882505f208e4027856103f617440d040a5824206140c38015016620940528051008e06241b3800a808f05c40238051071231d41a985d706da235c00545d791b2002a1a9c8d50015061e090817102ea22c40cd4121830a05d40b7817702e204840c38903014601fc4b681e312e60bbc1a9854a88f32b340f18aba830f06140c382a9014609e4028804f020602c423c455195a6078c55f44798f72093436585b90be5113e0d8828c87eb2af40f18ace86bf07bc6344187824207b4002817702e2061c17782fd05ea24b449c81e3125203f41af855f03de0674634435f82e205dc49681e3125224ac19d833501fa02cc2af8933124a19f41af818306df222c8158258830f16442c5833b066a05dc0b8820b016202cc2a78551125624cc49889390c1a19f41af888b205620d412c847903060db44928055125d04860ba817702e20484481892705f2206a090c18500c600140ba816f02e2028c040818705f223cc50981fb0242082c08885d10aa209e401e8323061e06f44bc897712fe26144b986d3100106f602780b10341061e0c28081014a018c002817502e225ac0278051030e06262a78407016607ca0c3c17102ea25ac0c28063000a09c45578c63030e03f462e418782e22ab45498ab102e60624000836f030e1c4c3bd878f02260f3c6758d1d0bae067a0c3c17102ea25ac0c380b1155106263ee8031074631f20c2c17104e206f43fc8839008e013c02880fd016202cc0ce8185155a2acc0c48389155e0db463a418988920fd41a780aa830b05c441d8c5718ba062454b8185089d06260c4844e907705cc0bb817119a63294664802910761c4a41ec8d10015))) (q (q (ReplayFast.packedGroup 6 0x13a420882071fd905d600982388253091c2108177025218040ba841f18fe176464c428f848e00a43a687c50c0207a41b3828f191e07bc7fb8c6a851f0d9c2c44175848e0f7c1f184e900ca16146324129902604cc0ba8c9f190a0a3c1e983d507e210442098c8f18fe16240e08128851f32143fe881309ea3224339880b0b12323a0bbc17704731cdc6354177857200dc0bb8291051e08e409c8c77046e001412884e902f605f40098c8518b209a40628c9508d6117c14a83f1191e0aa41ea88090f4a1fcc422818f06ea1a0c0db83a90d721fea154c411082631b463f4291857205e40bd812b051f31941608c9e8507091c01780311a0909e6014814d139905de01b85a102f205ec2d4852102ee1472133c7510ab9033e067874c84b310447eb422b88d608aa12bc5fb06c6402a123c1c118bd08de0bc817b046d08e60bc817b00c204aa11bc517046b019409641f3803a0cb20eac5a10b520d9c1b4851e83830b9c4878c7082e705e40bd817280b300641e38058837f004c0c741bd87d2290a0cbc17b02fa121c39a41958706119a0c9c5d919e9062600781b91f8d0616274826c83070ee44a4417780ca04aa0bac5a102f205ec2d4800906d21474096417380c204b20b8c5d918a105be1688519006d05963379032826716841a885a9069204ca090c737024104ce1698523006d04a62d785a10ce612ec6364125800e170a090c35b06a207ea08fc1d300ad046e012874e82330d441ad82010c3a16a42d9836b080e07ec08c866d0621046608c835b06a207ec0ca82010c4e18b42d78357141904662d485b306d6101c1b3835b06a2080431683490016012c1ec803709ca0b4a02cc17f02fa0162081c17f02f2085c046408b905e204404540f18916123408240e98cda265206fc5c90be502e600d85cb0171035e27080f08173122439c81a28167138c42340b182160d0426a8571097d029610881b1047e1fd204dc64f084e1ca2043c23d015d02160c981970d41020e2e581c080fb0a4412b4055858e16d2028c0511e261c047c94051809e3e8c27d8f14809f13dc27a8f1c80970d9c379404780aa0c8402582a901c60a340bb8173008e012c0288055009e0694071819b064201a42ca833d065e160c0b98177010e0224030807d122a03a40b4891d123615bc2bd810b124608343ea87d3100e226420c87b3093a1294666404f9142013c04181b080ab0144023817302ee05c448887d71186015403f800a80ab05c40b9804700a21f5c0bb89111186015404d8a2c80ab021440f804702e605c402581771222013c0288add00d216542c181b100aa1062042c17102e6011c01a804b00a21f5c56e81771222013c2ca8591100602940428a2c814b05cc0b888c302ee244404dc081001502160d883b100ab0aa41c883931462039c26d84bf097a0a342b48317068202e409c40518096011c0b9817702e200d4028891115ba013c1208a1f146a015451680851446026c3da885911fd026e19e833b037e082462b405582e205cc2ca8591067a0cec02a8a3b11fe0c8c154885f10c21f8c3c683b1037e0e4c0d28a3101ce0a3202ac595067a0cec19785830cba215443090690f1a1ecc2ed81be80a3012c023833d06760cbc2c1817302ee00d419080e302da035c814859d0ade005404d805112322284491891f00aa002c4898125122e1b5405980a5016208d42c081a50e4206fc3c6889c814b165419e832f0b060b3a04dc04b01c60c840b685790b3a035c04d83a90096038c190816d002a1cec2bc8c6d008e05cc0bb891d12360e4c02d8caf008e05cc0bb899103a6029448a40b38552113a028c05101561d8c46582331492002c52981e3024a298a058c921119e02ac3b1800b046629340928a5703c629b2052c2091a05026e12088048097011c052817302ea05c44a9873b12c6012c1908177120222bc00580b112ae08e4055809b0d4616742248961074225740b5895f072601940938d2f079e2592058c17502e6011c457817112a6029439d89630096002c0bb89010162113412080ab046625640f1895b025215ec06f40b182ea05cc02388af02e2254c052873b12c6012c00581771202017411e899112b2078c4ad81290b3a02aa025c17302ea05dc48085950b2200d400b8049009609044aa895d0162255c09985c50be102c61208967047207fc04d860512c2197c1c9885f0fc60ec2052c17302ea011c0bb890102e2254c03e88af0335011e0238321014a0bd40b782a5007a02cc051810302320c7c11c824301620622081c16b0b32082a059c0150162011c17a817502ee090c190816f054a00f411b87eb02410296058804702ea05dc05980a505de040c0de8103014a0bbc08f4103814a0bbc1a780b30162011c190817502ee040c4c88121015601242ce8185023205aa081c0b103e5029605980a50162011c190817502de046c0ea811903060594081803c82cb0c841aa82a7050605920c1c0b103aa011c052832102de057c0c182a7132d060e01e81cb041e113a052c0b1008e0c840c180a5048e07540af828c848f029405980b1008e05d40bb82ef023e06f644f8121010e066a08fc0b3016206f402340a5816602c4023832102ea05dc39d811f069e0bbc17e8581024202ac2ce816b0232047405280170309029612080ab0d46026c22483e1074218dc09980a4823f) (ReplayFast.packedGroup 6 0x151c15bc44501810aa627382b70d95027e21d809e853f384c0f78e40852310f4588428f85120562141c42b0b5a20da13cc6611171091e3648329018212c42be42398b6e27da11bc443010d08d62e286dc845b15cc32641f78ae215cc32a41f5878203020f9c41b018107c61de80c083c712c406041d5847619420e7c01303e1072e1a381fa83933c8c79384f51e6507060f78e0a813f08b404f41bb803a121c0ab40bf8a320c0405f8862832f002464d419382761a9c25980f905ca15ac0bd8aab0a0a03020c7c56f0aea042a0c2c2c10f3d05fe0e581cf007905f621e83c5071505562b8838b087a05520bdc465086a11a20bcc3c300b505d680c824e82e7135425b41719e1605be2ed8f2482af055c232415b849e092c19c82eb007905062dc86a7096600fa001c0030281056600187d082af000c1ac415580061e02078c00301e1052600182de827f000c3c240b9800602e209ec003039104d6001841c8267000c16e412f800607d2094c0030f8d04860018148823f000c0fb41198006205a082c0030e71040e001813c803f000c00f40f9800606ea06cc003070103460018360819f000c16440c3800604d2060c003020900f6001803c810711bc14a405988de400201fc00318da15ac5558465068a0af201bc3e910c9000e02c8c59006e0164196803f020e020c12381c10b5e16840bf817b0b6631fc60e800302b2046464484b9093e03043a88121085a32143ff8723082621d41ce8b6114fa253421c84d1027d000e0018197006e31fc02c8247038216bc2d081790b66322425c849f018210b4642841315d9030601b8c7f048e127c02c832d010606140674037872200dc27480cf018205e40bd803f072200dc274812f190a13d41688c9e818303040018197072200dc274817902f600fc09782b902fa020c14882070412343c0da812d000a090c06140c1872200dc27480cf00b2030408c8cb6819f033c01f40c182f205ec01f84e9025e32cc27a82d1198d016601f806102f205ec09684e9006e0aa401f4037823e020c3a8803700b220c4001817b02fa00740cb8d350c1e031202cc00309261a7a01bc0c100b200fc0838037018204cc0aa40c1806e000c0bf817d018203e4094803f046e036201bc037007e020c0bf817902f60344030815b02061d44409808f082209b41ea8d48820700fc0308003048e05fc0bc817d0046023c20881570182040c141415798961dd462340d18006091c0bd817d0232055c6588d3500520074062846b01a1055e001817f02fa030409480d9800605ec0be801d01b2031203ac751102601d41ea4133810609b201bc0370233065c001403782fa000c0bf81c10b4216bc01b84b9018216a428e803f02f205ec0968173000a04a439580d988d63224068c08308ad00de2d085a90a3a05f4507824702f22bcc0688bc1006e090c0ab403f8006065c08c81331a82337406c8d690106355c27c803e8233000c06c81330106091c0b785d91a8a01643a88831032e116469a40598006016408c416f826618f206cc16f01b2000a0a7c41f13fd04ce2d081c10b5e04cc25d814e826705d40b88601026505d633989e1000505c633989e7000505be2e4800282af07cc001414f8d3e000a08cc2470062008c62040d986c63fd2041c737000631ac00780591851017e3308632800703641b38003010617f44c686730232017c0e085af0b4212ec1d2411981b2000c0ab805f01f231dc1f483a9078604a45214083800616cc2d4840e80bf31fc001824718ee04640bf817d0062055c3a887fd029e020c0b783a900be074c251416f98ee000c1f4807b0325020e00b8082829f055c63b814f075605c20abc00318ee04640068013002231ac0418c28829f091c0188c77037a000a094c321048d036600185b30b52101a067c17902f608d201fc4cd048d000e63b81750252033c18f83e5007e000c11c403f806e0ae4338828e8007319412380290e82418c7f580030f4a053460e83cd06ae0d441ad834909d2145401f82790b0a21f433882b9057616d4127825104e20f6c0c78fc30d16036414f81e3092e126c3f88077029e225201fcc65048e00a43a090631fd6000c3d2814d09d2161433882b90b6a093c1288271031e3f0c06c81e3007e01da067c1d518ca04a4123817b02fa048464280cf000a01840628c5908d600a40b7812902ae0cbc4e28c8e819f05ec094835702f20d441ad834902b604ac0ab82b90f920cbc8208c8f07e207bc06741578b5e05e40bd85a902fa1244062800502ad0b9e0f6832e83ab047c123812906ae0d441ad834903aa1d146428fc103d21cdc82081ef191e0b9c62c83350b090b9e3a28fc1190a07a40f78c8f05ce0cd627b8c8902cb0da40b2432f8b9a1cb20eac11f057200dc3a88813025216842d481070a3e07542748c8507a60fc40b28c8e823f091c0178c71065a040c1238023185200140bf817d023d0cb6123802918b10c860118029185d0c7e17a8c58862313ec2c242f580c61f82094c12918ed0b9e0bf81790ea23fc4409820707aa104404942cf89ea190a03ac0751fe1033e123817902fa07a44d48aaf019e1f12148c24702ef00a47f841559a6a08dc66b412982ee091c0ba812918b20a4463f8031059e05547f842cf852231fc09982a980c2040c251429182fe05e407c8133190a01840b9808f011a)) (q (ReplayFast.packedGroup 6 0xcb40098305079638a416b834904e20b3c2928149007e382c249868a87971714362409b8b8a396c2ed85c5065a0c1433a8013067e38a42c382d7050a09fc04d839587621dac01e42cf88de1284503409b86ea37e46bc80231c520b5c13f82850692397404d8395059e14921cac2d704fe0ca41239005070b0984241855a86eb0c0c36284f0865b1714196436d88de1c7a19fc3490b8a17647204337808e309a04fc4f10b8a027a198c5dd1c610c2e237830a81bb06c40d980dd00b90cb62e48e36863f276c0d5431d896208ce24080c080ff0974140405d800a017402b807f04661a8a18cc02b0066378a163c343069e0b1c2ff824e8177001416888630a3602ea052c5b10631026e2db803d014a08440d8831f01350c662bb8c6c8627098456f430b88b6209c347899a85c7172c2e28e18853b0c2c1f588410fda297429982e30d860cc414e870b0d090b8e341867f05c61c2a185c72f0e6219fa184c1a106da0c22182c5c50b8e3962181c28905ad0bee3a28751101a0bde3fe880a847708ec12542bd86320af204ac06101290ab615382ad0f3100de084803705e717e42e2838485d305fc0d842d7808216e40ad88c104950a0602a83f904fe00f2127c671049e1bdc12682f7054a00f212dc3b1007a096c14083f885930edc25583a48587066477d42bb80522b8214cc2bb005e0a6215dc2bb1cca00946c042bb805600a415d41678d3a059c2bc8c6c85670acc3e742bb8042364214cc0290046360a149c2fd0fdd0a4634a837e85170ff422e427d8d2a0eba137c3e90729094e19680ca84770ce412740898112275a106c313041908be1458006808b0ba4022422d8ce20bea110c541052107ee0098374839717fc3c441af8ad60f5a0d3c2a70591064626e82ba82670ef409940ad8b861a1c3184053889a014c0564187851203ba087c3630fcd043600981ef0f5a1f147e9819103d2079c14c822104a60c143f240a9889a02a2071c5d91ee1033e6ef81ef1bd1030e2b8822c813f1774720407d85ae0c0c03e87d91fe60b0a042d017022d0116086853d008900d639280c0803f17746c340078da21984334870f079e173434c82b1035e0d8c1b385fb0c62001c042811f0be2111420385410e220c741e340078e1e173433486990d8e007c0d783cf0e1e17ec2e6863106c60d941b382f3030e40fc1f080350e1e17ec2e6800700120bcc30286750d9a07ec81f8347043a08bc2f880570c9e042421f872510ba030c034808d0a2614a404f80e3019a1c14442888d066e18ec32c88ef11be239414981a7061609f200fc36306ca0d9c1e781af05e619a42e6870f0d320ac42fd86050cea1b3408380cf0c6208ec19f801f207e09bc0e586c70be200f41e58407030e087401a85290b32153c084885d00d2027c382810f111a233c31d8658813f23ec04f88ac803f0c9c00f433f86c60d9c3b983c684771c3c2e686690d320f3c15881af05e6033c2fd8631088a1a6a067c5fb0e1e19a411d80cf0c2e00f20d7c5fb0b9a1c3c02f4157803a121c339815682eb0e6428780c082bf19cc409875310121e940f7899c825715a425f85a30a4502d6144806102be0cfc075812b016a0b2c01e81af041e08f404640b5849202d40ba412b82860b1409541a18ea21ffc40981a106110cb6196846484bb0974131803c87c711dc417840480b30fc402c439788de0e5c3a8830887c3102411a806b088a138c1e5415587720552192c70f09f9023e047832501210f6e00789d087b3392c0f78e14878319cc14483c104950f5626b84d90c910f3e33485cd0d9d08fe50a826501560fe20f0c23f03c10f1e33485fb0ec104fe1ef813f18d90f163cc83c1867202f21c5c01d00950ce6175833900820e2a1d9c5c903750ec61308054873311a423384b108fe03021c9c3f116020f4a1c5c8c100790e0e138868a82ab17241d2815507450a0e2148192832b172414141638ba612143358387032a058a1c0c3ab0022009c1ce83d5092613a41ba846b08c50dee2dc846483e7109c0f9430d800a04ba0e2c065025d070e134893e833b0714132830d049a092c111831701560bbc2e881c30c4206721b7c01314c10d860a6839886b3004c1ac8a60861b0994186435f8bb235f21adc9c100790d66006813c83870a340e1803c86af16ac838405b83a6016a1aac56f140906861ce845507a905f6234846518da2aac2b5853f03f20302082c319020900662e48019054610dc3af820309aa151c2b8817d018102ae18b81a303420a9c082405b83620d8c1e38019099e016c224800b00fe02aa0d7c20f035d0d4e04b8dba85071a7c4ff83b90ae203c2069c42b0506034c3fa40a7847a029a078c01d0716058c21e80f082db153c062412d825a05b409843518ca20b8432643498b8a396a0a4c5b90a2e0524234433d842200f219dc50514e50cd624389e4865f293c062432d879203120a4c5b90b6e145c032814908cd00fe2dc803f08d10c862dc85b70486163218fc23f054e00f20b5c3e307be01940b5420d8f661e4c106431b8862207217dc2cd0df20c8c12740ab846602aa170c3270e510b7e31882fb0c690ad62e48fdf13460ad44fa869e85bb065c09742c9862e041215ec2f1007903a61b48363000e0b84065409f8b3623f404f4003800603a20b5c56f02d505b618d816c81c7038c2bd81688577) (ReplayFast.packedGroup 6 0x5bc78583c504fe0a1407a84b1065204fc33a876b0d9200f42c380c10f6e0e1209fc0f509620ca41b48f230c1604ee05386c9046504e60b78f0b026b006c09e41338bb23c92055c799015604e2097c5c70aa904a62ec8f12824f03040f98306824b0ce4125411d8ef200f208dc66f08c9040e2558134820339e42098f24815f104c2604045803a121c0808389077600740578487096212cc1c4838f076a0e7c2dc8399018215140224101803a121c1bd838e81eb19cc0be40af88f60edc1a28386809308f42248049015d03ce1da8a03087a2802072c3b902c5023e04780af13c60d1c4e540cf90260bda065c2c10201030e007811a806b1d74300841f061a00d406783a3025e31b403280c3092603cc2f482030bbe03940a7810301960dbc07a8e5d1c3e37bc6bf81ef07b6137c2768e2e8197107c06583a3018617a409780651422046670685db1c05040e7028c6d092603d471d40e78bb636f2065c0cf0c02107c01a80e7019626dc03284290926053c71d80f51c09040627c82728197107c1018035038a033c22984290ad2148429f8545061a107c022c0cb008a0312073c601083e033c229842901ce0f7c2b4879a81cf107c067845306d6039a07ac4f901e9039e1d18429088a039a07ac2c1111209cc415871d1f821b8432a40e985821dc2073c0f3081e16643cd40cf81e6033c20f83a3061a180406185e90b9603960cf840d01d1033e01a812f00ca033c07280f301ce195c06140e79c2e395c7298e511c121bf40f78415075d039630083670c15030e01a841f0c02194432680c305c1033e072841f01ce0e8c2ce8035083e180406740e78682107c2858501018212ac63640e5883e18041d184290962117c0c883de819f112c1a840c98bb63e3a054c0c1081e15a41ef4035883e180401a83df0a22141c1d1842909ae07c2037c5db1cbd01765058e10808b0abc1144035808a081401a841f07ce0c342148119079205b41974045840a0fa401a841f061a18043ae8367074631b425a84af023a04a408c81030802153c2a687cb008a19c43774045818a0abc63680e701ca01bc39383a301520ea409d825107220ae417583390dd203a401e8555043a199413283f3040e011402e80cf151a1fda036c1b9037d01767b68db91e8e01747c54045808a01b40648499013638846b9805d83720172067c36f06e501b603680c99c3611bc708406d83de026a022c375008a033c0f78e0f1c2200ac1b78894808b2acc4a08b6b16be1594036831a806b0c3420f80f506860d3c1a681010192032c11282ef05fa051c02283a30252111401a830e823b0e8c63684b5056d011620f82250c021d741ef8511074610a4060844b077e194432690050f6e086c3738045036504661d18379023103d6186810101e904661d189f1088a04a40c88547096215cc20783c70921040620f8601029e03cc364813f0a8e103a07ac41f07ce1804065820b158a153c1ef405d83de27b402e40f3883e18042e2810904f2198406182e105ba1b6c31883fb080207d41d140c3883e1804061856d074d03a642781d50401035e1dc886c814f171c33681190ed609fc142803d04ba093417886a080fb3b7c2378eda80a70ddc26287f704a23f044e18138808b01f40228327042e1bb42b686df046200f432581ad0a7e029c02980f301ae05dc099878280a716ec02940a78a32117c07a80f280fb01142dd8327042e1bb436f8231007a06b403e805301d501f60d6864b0dbe01f402285bb064e085c376856d046200f4080805301e6178c3c1407d808a191410b864b035a146423284ad07ba03d406880eb01fa178c03e80a708a101f6033810f0b8a1022029c355024e04747f482ff206607fa022c2170dd615b40d685c30aaa0da40bb8355023a1424022867501d1011610b81ad0ada1bac2aa85c306d205dc1aa811d020e1bb436f86cd00a6232402288f680a708c4193803d0dbe06b42b686eb0aaa170c1b482170c8a0d9c09286cd0c96014c03e817282ef03ac4da80f282e7032c0a381430a3d01f61b483670a7e05cc28f80f3020e047403e88f1008a231a029c36906ce239c02988eb11da05dc29f81730a3e03cc083811d008a23120bbc8ed05aa23a429a8709111a18ec11388e105f2032a029c431085e10cc5d38053128d035e26a80d681eb15ec10b8a04817b16dc33882cd017a04e419183210a85037631289511c5903562ed8e54813b16e4345809d0b090006000877680bb07bc0c5400185c618141a482d7060616ec2dc8207035a0cf412682b901aa0004006800b00ba004c6f88e1d03d61efc83180dd09261284252833f1c2d017616b8285067a017407a8211050103d62e48e3a80bb16e419e824d0572081c0f5830305ae09fc06a82850b720cf4126805d0422048202ec1ad0b76003400580010f7e418c36683cf01ba124c3e2882f00ba03d413882d305de032c0bb806707ae10a470684a51c0d0f5e2358aa1105a37842438de682ef06b44cb40d585ae06b44cb81771bda176406a8de282ef0c0c19e83cf0b72093415c820702ed0f3e6fe85d901aa37d21e5c1ef13dd0cf616b827f050a098419e43498b722a3c1328797129e09320cec01b03390cfe01f8e1285c7026c171432d80520b3a0bfc31302fd057623b882f0f5607ea04dc5c506ea37e419f85b70136392c0ae8de90052)))) (q (q (q (ReplayFast.packedGroup 6 0x424392835710ba017c32441d589ee14da04dc9fb01350706235826e813702cc04d8e351c6638c46f0802b0b3d026e0e080b303aa026c6f38e490c3e394204dc0b3013637946f4852d0e8637aa04dc36500561d243a88fe1102607d404c8559013639643348c9a83eb00ac3a687c50bee392a0f3c5db1c9d075630281c4839b05b47d741c98bb63a8a0e2c09b1099070618c80b31c7e1d243a888131fc238f404c85591c863904003846b02a102ee03283670176002a0d0c367033505ae28a866f094d0226044816a833f09440c4415f88d60d0209dc0251b0d04de2ed8fa48233176c7c140f38bb63e82059c0350c4902b607980d880bf1b2c42382b10495013e24e826c804f04dc059815f1c1a02b40138119038a017c2ec8eb50942016c09d804e80bf17640c585bd051206d40208303042a1e8407582b301fa00f46cf826106ba092478b82ed057a017a0c5c2890475013e02781f51b3d057e0598137004e04640af818b1e51057e0598137004e04640af818b890e07520bcc4a1153904fe33082b48277003c2ec8d9e826f009c08c8671024a095c05981371e063c6c7968ebb006207bc4cf800f00b6368a09bc0ad004e02cc338825703cd02ce0ca802680f300b427a8fd6804f04ec03c80b3004e17647884027823202b401385d91e5a004c1f884c71b46074c276899709a639e2080c20f0399009e2ec8013015a04040138da303a6265c11a8e79075200b40d04027804e0eac0d040b3841601e609d8453023202b409f80b31e1a062c026804f002604dc78b83f103de020c03c8f190572154a09bc0131e3a013c78d85f90cc205e473881c11e3211bc09b882b10623f04210819f1d69070678d8453051e182c25e8eb5094223e20bcc1790f420a2475a418b9e36046405680971e2e17142fd80131e36049475a84a10cc21dac0c58f1903820b3c0148e708383412c1408eb51e3605e427487a1132e093c13f82eb023905e63218023132e074c6cf40b3816638120adc0210d5102ce09d8179023202cc05680130452086c27a867902b6070432d86091d6d07063048e7482b7004c14481c10f8104161308248816704ec0bc8013015a041479a80b30d763cc2082c0ad023204ec0bc80b308a6004c31181050eaa056c35d8ebd1b4a008c167415b88a6072473b865b1d7104162e28a19051226240d9804102b616f43308215020a00f211ec4f5046312840fac02304d905e609d8119015a05b410d904b00260d943a181f50bfe1dac09482810486093c274830a827f04ec77b8ef91e0602b408c8453027e3bfc1f882c30f460f4c4078fe102f20a2c1ac417981060a540bc8f00827f0d9408c80ad02723c140598f01027e0d6435d41258ce20a24092898283ab0f040ea42298c123cba113c50314e5079e04b8228839f1c5401e413b847a04ec113419f8b8a0a2414781b5040e067a09dc23d027608c4788413b847a04ec05681cf03cd040620887030201073e05681bd039d08f611e8e08807300e4124423d8232029c2c380f5078a1dac123827f050a1edc1c2803c814f1b2411e832901ea0c74053423d8cd604ba119c289069508c62ec8f0c8453176478b41cf8bb2073a113c15f1e510896364824709060362068c32920960f1413f86c90ed6034410ec2c70079086e78886091e5904ee7818efd0276071408c8ef7037a161c1ac8d9d015a3bfc1f883c10c223aca09dcefd1e0604ec0e2420b8bb23c0a09dc3690cd6171c2e181190cd605f425883290275081606083bd02050626012818883cb095409b41cf80a63c5a0b8c46f021b05c40e7407b87e2043423b8811039e01ec1e883d308e211cc217855703c90806195810c815f00b405741af8ce6011424384a7075a1bd4258852281cb0ee42e4848501ca27fc0d7838683ff0d8c2e78ae883eb025c79541e780a606f479641e1836e07b40edc2350bca0bca0eac34102561bd20e2c5d91df106f61b486730b11067e0f381eb03da0ae40c8c6ad0491057e2ec8f1480a707bc1f8801302be014c1e9846b09d20d02081c1030749062e003870f08d60b64318417787d20b9a0b9c5fb000e09743488667064a40fc247417188ee04320b6c365027319c48194133805e0bea094c2d7201103be3038577021103ae07587bd01dd02b609c8f25025206540568f0e80ff412c03f40ad9df63c94056816d1e4617647898171002604cc1f184ec82db3c940b6812902e61eb40b8817702f311ac1b280a70c1505de0ae813282e707bc7e9416d8cea05c40db816d1b4206c42ec8f130a4e0f0c314820282db06dc0b889971ce60f6c27640ad9e4a3bec790816d015a36840948171027f074c1e18234815b04cc791846f015a3c847928013027e3c4c29785f90cc20f8c3d688671fa607b4179863307d21bec13b86ab0cfd04161308249020a0af4319416d9e4a3c842ec8f13016717e41b2860a815b3c847928171036e02b40b6406b846a02cc035416d846a01ac05981b2815b06dc009816d015a36820b7c25d0f7102b60b889971ce608d405683c3005a3c4a0b6c1b7002605c44cb8e73004202b611a83a900d619842fc85cd0bb23c4c1b281bd0159058e2e480df03c217b2040c01703b6080c3f481790102090209fc3ab06d902ae00d8265015504ce09f81331e25040e08183a2829f19cc2598282828f19cc1d9413f9e3e) (ReplayFast.packedGroup 6 0x42c1d084dd0a1e14140f840a5878a029407a84ab0ce6029c02f80d3073e039c323850c81cf0e7c0d880e70bc218fc2aa40e78472193a069c3a301a6177c2f485550c8206c2069c7f50c9a06b42db85ee818303d42558673140202ce0ba8505073101d603a8116813f3dec0278e8880db0304282806d000a05141c6406d828a04b2027c2c10621005602780bf0029011e2588204802b007c0278061021e0054009805d002a004c00f804f00c21d2c1984015802a01b40278047013e17746da409f816636dc0b680e680db0054027801f0166040c2ee809f03720094431830104a209c42ed806d0f4e1ec40d5820701a63e82081c103009e06e4012868d10c5040e08185dd009e041c3668863060209a40978137066e30ac6bc82011af504de61f8dc5188605c46e1412f82da35d2086c46f0989040e0598d76813f372c6e0816d10c6375412881ef082d011e0cf8862802b177404f804f0602011c4318251003e018408386cd0e9600541348e311c7e37d46408e43005e11bc08680f31c81027e027801f01661774030874b1c79013e04f804f025e19bc1d9801f009e027c09780130bba017471883c30136040a097c00d032e05542ee8e3e813f27ec2ee809e800f1d343e2822f000e0ae423581e902ee2252079c7510ffa3f0c0f08fc681b317ec003870f08d60c54318409f813e089406c40e786a636f206cc09f003e17fc41b842b10da21342ef81cb0c9a19443cd87270426096a04fc09f01b2039c0798db5004a19bc1b4858913d23e02079c66f06d21624029813681cf013c079409f803e132c04f80d9009e3dfc33783690b123e0404b8f82813f007c26580d9009e007c04f812f0cde059414f80e7019e3902097c09f005e005476d40e78f5e1d4c0d4409f834a039c3378a1b05f6027a073c7510ffa204c2ff867113d2267c2f38f9d03da198401b81db0c66086410981df039d036607380b301b236dc7be867102da00944f48f8481b302cc02780e7025e0364012802f1b9603e46cb40d9803e02cc02780e7025e1b2443683a90bb6052c3a887fd03f611ac06c8faf0ce227a2097cdbf1f2619c40128a1b13d2164a073c0b3003e176c2658f98809f013c2ee80130166009c073812f032a2b8c02e412f93f613aa073ce3d032a38ca02bcfc10211013e33880b3004e007c02b812f038217fc4f3804f0066009401781990856080c073404f8bfe19c44f384f70ea227a42cb8f81009e3e420e0c0b3003e009c02b812f0ce217ec0b681c513ce00cc012802f033336d400a8ed2825f19c42ff89e7025e07d4012802f1b6e005476a412f8bba089a02bc0b3004e007c0d2805709ee17740ee820f004a00bc097819903822b8c1858d9a83333b740cc8ee0841f19c43a889e910620264182884d1c8107762ee816d038a00bc6fa802502da005411441c589ee1d347eb82a10f8a10441f48108825f005401280a38bb635f202bc5dd0ce2028c2ff812f03ba071402b41dd80ae00bc2658ed8825f17fc338801500ae009410740578ea227a441887fd1f2a10140978fb2802b005402b40a382da1c6202bc67101fa1d1c12d81dd0146015a084c1090b4e0bca0fac67113d207d20e2c0250389089e33885fb02da279c7be41f58bfe279c7c241c5805e365a0e0c6710386154c2e3812f059a1b94155828c832f004c71a418987663e720c1c0191af905ce3838566829705947d840c982961db200fc01f13f6004c10d407b89d2096201fc3ef0539007e01f80c90bba19c42ff89e702e602cc00f8027017e1b340c18e95197232d47528e8f025e01ec75341838166007c01386710bfe279c43182510bb63aa47488e9b03de0fc4097837109890326059801f004e0b4418080c910c505ce2ee801f0166009c431830105a2032412882090796071409b40c98b8a3fd4064816d018a07d2064c5fb0ce205cc38783230de100fe2ee803e818b2644035403f807e02cc00f80270b8e17142dc85b701660694431830105a20a942a183230e4a0a3438c82e50d92030428486f7052615243c38131000a031201fc0b3109a1c6200fc5dd003e060c01f800f004a29d40b280c90ea2176c748800f0cde033c75440c98166060c0e4403f830603246b6800d0306007c1b48de30016026c01f40c98306007c05980c91b0e06946c4866f14ea05940c98d851b1a0a6417d41838306032400f8013001e19bc1d980e68307177400f80c90166060c0dc802b0e821ec43378209063e3fc20c1c66f0766060c01581a5031205940c98a1b017a08247f882b90f390626015866f06d236d417d85891b85060e01587451f82060c0dc87410f62062412883f904e208240d5418382ca17dc6e640c98166007c08380c8807f19bc01f40ad890e02b201fc197068a19bc0cb803f0962049a08cc203054612ac04d81f281930da4033819a813719bc113401f8136003c064801f1b16004c747801906f9007e064809b001e02cc08c8d89003e004c00781831b0904662ee809b019202cc00981190382006474941199d1a2b8c74540c98232026c4fd8013019104662ee8118830700340c142298bb6371a0e0c4cf038210da0c1c8230382060a107c5db1ba1046604d820f0bfe19c44f381188437176c71c4119802604640b685db1f221a542fb420f8166004c2ff867113ce38ca04dc5dd013507d633885890c0e)) (q (ReplayFast.packedGroup 6 0x18cc2018038829f3eac0508fa68293016c0a78e471bea35d471e823d1c8901d6013805101d20b040a480751b29053e723838b029d032601480c8829f37d40748e0682973eb432d8ee282933e6432d8ed88287050c0a08e3481df03140774145857209220a1c141018e050c0a280350ed605244c48289042a2864103803d04c2092415c82c503d61a540134149828a13d436c86e302b6364a082c2c50209051601a8e32828738ec0a0c3b90d3e27fc0a0846113120a3c32382b482830ee436480350b4607e41ea840b13f904de35886a5178904ce16084f90e9a09b44408688818f19c40638125026627847be8f7f1da63e0c01484210942025c41888511f02009c81982d10602002413880c88267412c2ff80d304fe0e52063c671006a278471840858b9e0ffc2fc80c7010904c6016875b05f617647b140fb8bb203ea093c0130119048e209802d0ea20c2443a4079882601e2090c21101de010208ec149016d02be24f87df045602ba08ac5d91cd9037e36b80df0229046e007835e8233131c0a984cc810b03bc0da40738eee081c309837f00e6021206fc1ef024501d601087490f2201d2065c05b1ef9031e33082de80d7074c035834a816b01940d040b38052008c6c340959db23b8404b8edc803300643d08285024a265c034c3b101bd006633c80191c7e018400cc6790032044402680270f420a2425e8068811b176471c4069932e1e841448217034a02340348e3d132e1e8410b8df50eca0b0427c878b01962f7c208871d034e12a414f8b6c80d301a404a84f9058217646fe849f0f16032c5cb8bdf0166069c10f8b6c812b1764727408d9c8e1764731405d80ba3d147608da91e9a08f47a740618bb2395200cc0610032066c3d089970b820a140bf4019842e02340b087a1050a085c0e88997016a018408080df024209840a180190261012627a826c8033085c0e88223009214742d1853f0032031a046c061012a023411b81b0822f20ac7e087da80c7018c0ac411180921cca087c1ef1cb5024635f84ec80c70a1413f812102dd01260318425042e0bd404880490361040e338823a8193128433b80c90c8503d63ff88130ffa0e02068c3410f52042a060c5d91e9902ae2ec8ec8814f097449f40a58bb23d7a04dcf6705823c0a047cfc106fd0206009861480cf13d40ad4047800a3952022c4f5011500160a78004801b27cc7144005808a19cc006817d0962011c21585a50ce6003419d848314e6023c2a2800504a50116265800c803f01c408b401985664012006c017032a00d400680191cfe3d6c02280a5003d01160a78ec5008a02fc013809b01e900660068067003202940604019801a019c33981030031019e00680670156029c7c3801301a202041b286730b12009c01580130ce6082404e89e91f6903461b286730b12053c006810e814f02ac006811101a10206339833b01021bd408e80a6810312ac0404111801a176c00983650ce616240a7810f9d9e3de401489e881a3176c7b540ab801a0294033c14f0d9a02ac06880670052005433989e902ca3de2081c103047503060e48e86815b1b8c6cb40ab806a004c0078f89023236da04ec2c11fe1026e2958e3280cf3b1400a8ece808b3d6c00fc5db1e750066743801f1cfd00360068067079a06bc0ab85cf0ce6129c0228221018100360338019001a043c056809a80cf019c33980ab013a01ec0ce40678ce600641e6805d0e9605f425584b1024e0cec03340fb9d06004c748409b8cde026c19a8487094e046c129832f09562b141a69004819f033c71040e581ca35f207cc00d02a9033e00880ce81cb004471c40cf86b235c205ec6e300b9027633980ab04ca03ec00d814104960c5c0884019802e006202fc26b0911006602f8019002a0afc02f80f91436006400a81a5079a29d40b280bf017a009c3ce80cf05723d34760827b0139033e1e680bf004e02f400a866f034a1e7415c80cf1d92025c76340cf88420274067827b1ec5017e07283650266028400c867300be0afc09b8ea900a63a42099c0190bb619cc0a283650b12053c07280191cda3aa40998e9081cb039400c81370ce60d94050805f005619cc0b1814b1e99058e015815f8ce627a472d40e58ce60514072414b85f63d8a0a2c2b513ce0ee431f83a281cb006410d867300560bec2ed83650ce6162472d405f81ca0b2402f41378bb60062097c03d04220ba2096c27f050a2704090803d04be0932073c02901cd047623e81f282230444146410f8cde05040dd4019802e0062040c6c903c5005e2e580aa80170d9400b80810015006611280188207412c13f82470ed6140c10e40f581ea0f14249838281bf0a9c08e40d386ca04a2059c5630419027e116824e80f717441a4405d86de0172036c5fb064900560c08014808f12ac023405f8d9202ca00cc0a50ce60f340c980191cf63d0475f804f004e0ecc1e6867303263afc73d802900be042c03d80a680bf3cdc1e6867303260da4255805f0b120e8c79f841103e617ac282815e80bf12c425583bd078601b200cc3cd0ce60294069802702fa0f34339819306d212ac2c4809f00a6040c07280190772017c0b182ad01bd040e7668f73009e3a12073c67313d1027e04f8ed081a719cc0be80d30ce612ac19d81f281a7080c05383a3096212ac1e6867303260ef403640a78dea) (ReplayFast.packedGroup 6 0x1aec022806b00ab0a244c481b3040e0152035ceed01423bc202bc0131dea0a244c480890366081c1f18055836e01e2028ce45002610843fe883106ca182436c84051f7602847de403f8072002400f803f024a3b84304816d1dd900fe33886cd002600a421089e9106221a40288fa5007e01fc2e6866301b100fe69f80131f5211bc43988950936125c01f4051802600a433889e908421ff4418884d080a0c1200fc00900ca393a004c5d900720194009800900aa007c035805100ae0a2410a8041036606d43e080a7036e081c0f681ef00f211dc4178e4308de0ddc1f4807309ea2a9c24986ab0d5e1ad40c38297055203dc5e5407385e63e9a02bcee309ea004c039846f01060a6c1f48edd09ea1eec22d841100ae20aa039c1051dbd014602a806b0026009c0288289042a01040d981b5014e06dc1038079105e1d3404c811680a3009c028814b00ea04cc160807280d7004c76c8f9b05120c0c10a804104761f0405385bd03da07bc7cb8a191f2a021401e8661021e009a00fc03900ca002402a801300d6182400f81050072004c032800900aa01ac304801f012a11bc04f8289131206cc10381b7011d027e01c800900ca015403580130c12007c04f8094815b03bc34b82f2813f004c35d8dfe812b01846fd408f82ba01e63d687c5011d007e1b2802709ee167c2cb89a102b61e543a983a90d260254050807905220b0400f40958c320a244c487db01d60b0407e8dda80d700e4032800900aa004c04a810500d6008439e83e30f5a1f146fb8289131206cc10381b7011d01ae0358e4c812b00e4032800900aa009c04a8021013e1cf4336823b051202b204fc01307c61f1405682891312081c075837f01fa374a04ac0130a7604cc7db828f1dd101ae237801302e50156009802900aa190c71e84f51c8d0156250802900260d9416786430e2e0154013806b0db239840508e5c80d7004c01482cf020a393202ac0e90d1613dc13881c31f6d002601c8065002619c40928009013e025402a806b10c6094403ec01301e501ae03e802680ab04940108d95209619c411d827f025e0154131806a80fb3b640a8800700f9027e004803900ca213404f809705c5027e09286710026027c4f480210159027e42681250a6100262ff803900ca004c014809f015e0c041688271059e0324004860b1c8502be092803900ca027c25e84a10052412c2ff86710026009c814814d13d2236c0578ff4813f128401485ff0026034c138868b004e0b4443182510bfe004c3218fc709d206dc4df809e80cb019472a85d9006a019471f4071824a3b6a032c039016601c403280b50bb2031c7588e6d051202140308e78818f39b414482150082029c75640bd9cde0a3c75740b5802600c429c85d90c020d9c3058eac80cb01c405980390bb2004c1cb806506ce02d405e8289042a010405380611e6102f630083670c163bc205ac02d00261324269874911061f143c880b509f20b0406f83ae816b0224779866d014227a477740898512085402080a71f7901963008013084220c41cd85d9011219b42668fbd09f23cc403280b502323762044c0bd016d01c603880351bc501c6059803901e2180401a801300e202246fa8289036a06cc10381b71c0e01942ae87af0ea6023e0df81eb04a20512044c601006a0d9c30580f900c23b7a038c0f1006a004c063846f00e207f40448fac80e3041c010811b058213e44169027105601c4047411b9dc6372414481b501fa03aa044c46f020e180401a813304ce22545038ee307d2124c10a8089052d031e01a80c71dc20a3c7d440c78c0200d41b380c70c16045e0108edf04663712063c0130266031a078c0f1002603a40148601006a0d9c3058117065a099c0328f1a822f00d472140f98c163c62078c029006a0d9c00980c7065a3eb2063c14f018e3eaa059c039024a02cc07881150ce20d9c00980310bb227a409c8ea881e30d9c3388ff5017a00b400989e90bb2049409c8eec817b00b4009842113d220c41cd830481670494338803506ce02f474d8e6701e2050c05940f1802627a41678148817b049401a80bd01e200840a18d9481e3049401a80bd002619c41b389e902723b7205ec013006a02ec1b38ff50ce2180401489e9017a02be009832d015e163a05ec013006a00a433889e906ce04e47d240af8026128434582710251023613881c2810b11bc1608117105901e63718dd680b70b0407c403980b6023401c40618512085450c80f080b700e4030805b0235018601c8061007202f401c808500f2173c2ec8e4f03aa02bc0138363014207fc33886610242173c2fc8dfd0512085450c87c1007a07b4087c2c5032101e60428078820b1dac031407993f6176472780790512043c3e040798b9202bc03c8ef4815f108443a883107d202ba078c76b020a00f2042c085017b17646f640858c0217244fc8085017a176426987ad1cb607bc0c681b7142237f205ec02d093e108426685d90ffe13a473180e91c1a01944db841108460e741d480f0810b18044fc8084807300e405e84eb00b6282207cc4a10dfd02f601c80f90179050e338904b076208ec13f812e81f303e401cc0390286378a0a4ce9901423a5a0a1c0390282378201cc143007238fa063c66d13d100e60a180c71c620524144828f047616f42e487c103da0a7c33082f30d5a))) (q (q (ReplayFast.packedGroup 6 0x7c312886d106e124c00c800f004a00541dc8e33009238ea00fc6250996028a00cc00501ae38d200bc5db1c3a004600b802d003200442ed85dd006a3e0a008c019006a1dbc1b3801b117e176c2ee80330036007c025801104ca006c2e581a31f5a3c6c0f68494802300446ba40198036000c2e580d5007200cc0f38019006e01bc016846f0bb637f43b7802f01ca079200cc1e7007200cc01b806f09ea006c13281a303da069402c85db01ba396c00c827d1c1900e6016821a806f176c73140338b9600c600d823e80570fc4171401f805600c200cc01904ca007c0d18249050e047a018c033027500b60ca8624803f0994165801e801b0dac0064029800a0342011c7571c41008600280b0803f02e400cc1d900bd002600c8000800f13d401586a88003000402281470003001c00f80011d063a0400280508003000400f80071c2d00060008007000a384a000c0070182001c00f8001014a0f040554001800e0084014803100120d643ad8673000202da004c67306d2008c00490330261008e066802d0eb6180410585d91ece026c04e8585040e13a4011403180520f34209802700620d642ec81431ece026c1b04031882610843b384ef006100a63398029006e0d62014c673005200de01b83c4805319cc0148413084200c607a8758805304743ad4021800e029400fc01f000e377a00fc0071c3a1764229804f000e007c0108031019a00a47a1875500b900a6018803906b200a47a88dab047a3d52014c35900520b3c01d81051eb100ee36c876b00c63d9201cc0311c2603342298754806300c40308ec0806300c41ac80611d86363c76280671d9500c6229803a8043114c00f804f000e009c0188039004200ec1ac40399e9e3b047a28f43142e0a42010c00708a6013c00f80310f4600fc01080391d8500860138007042a0a240da8041040e03ac05380ff007a098412482b903d63fc43e28021105e36bc04c8dac807f001c229803100770d2c14487551d8500c6003804f004e007c02687a3008a033401484a1029a196c22e882910563fac831878f01c2036c35e811304e209d416d803f02ce06d410382bb00ee104401d87cd0fe2166457881c30489007e0278045000e007c0a1812500623b1476180970c362132018c03106b2218c196868080633d0c7a2884d012e130a00fc04f008a001c0a18027024a007c7628ec31b1e26f4360401f804e17fc01484a1029a014c069803104e20d64070801f1e89014e25080531e85013e2ec8035009d014e1ac832d0d1602347a940518bb239f2022c045000e3872027c0071c2501160a0800707d900fe77c805b1ea900e6762815b1b1d00c601a84a1004e196c34587a304e2040a00fc77f0b2d001e018801f000e00141e0803e8063001c01c801f008a03ec018867306d227a42ec85891d51011600f8007000a378a01fc1151ccd007e01c8007003e06f4093802d0bb2057a01cc147000d00de142827f062604ba011c005021607dc068401f800e0f040028df5000e19cc0028369003e008c0298e4105c62ba2011c00700460014339836908a616240c48f808047001c339800501ce0ecc275401f800e00a4339800506d2008c00f801313d216247ca401f8ce602dc009801e8047001c0148673000a008c7be81ff1f2a27a400780cb1b7d008e33980b7004600040028a08804719cc05b801f805227a417140098bfe286c1e080050a2a0f74236816b01a202c426a85990b3a1c9419980a8800f001c0048de6800f001c0048e54800f17640048e55001238fc01c80650012007c7248365000e19b4050818b0c123baa003c0650012001c00f8e491cae008c0308989040e0a240328027009a03ac27d82a9026e0612011c0390012182477586e3007e36641f48080803f002471f801f0052001c00480650072008c01381050072002401b80130bea0fa401fc013015900de3048e5080470d94014801307ee17d41f4804f1f720284056401f8012019472440078012019401c800700e2007c092860902da3baa00fc1251dc9001e01c80650012007c01180290ce208ec003886304a2025c03e8f9c800f00e40328009003e008c0148671002610844cf89e9102607b47ce8007018a00da011c5ff0ce200e430482e30aa9007e0148f93002619c44f481cc8013007c0118009008a00e403285d91d6239b414481c31d5a018401f402380460116022801f001200e40098031093e1764028875110622a7475840518072004c00f85d900620024338839713d2267c7568ea903da01fc331806c808b00240328ea30bb2007e004801f1bc500fe0428026803f00e40328009003e00fc6f2860906ca004c02886bb008a015473480a11cd5014600980bd1cde0f8c02a403f803e008e00481251bb9007e004803900ca004c028801f00463a6c75883650c121aec75480a11d59008e01c80650012014400f84a100463a740bc8a950f1620ac1f483f108223f040848e96804700e4032800900a2004c00f83650c12008c0508eab09ea08c43718d8c804700e4032800900a2004c00f8deb0d7637ba00fce931d460d94009801f1d42028401f401f859e008c00f4051801237b40288009012e378c171884c80a3002401c80651d2605b401fce9f0122007e3718d88801300e400980090246007a004c0390012007c01f80511c8a18241b2801300ae) (ReplayFast.packedGroup 4 0xd406e400b8002389a001c0dd000a00d471280010036172c018800b000638ac0678016801f2d1c002c001003a00940ca80dc8003000400280dc800319cc1e2800f025a000408083c504fe003c1428673062600f2007c3c5050a0f040158011001e00044cb8217005e00840148777005900863398020805f00440008997078a0a141e08068802319cc00883c5050a09fc12f835a805316942ce8523005100b60438092804305ec002812b004100ae0c78168802300440ce4025827a002200fc67104ae001c05f82d1142a002400f80e302da3da200fc0bf05a2285400480bb1c4a007c01586710bf6170c1b280dc803f02fc1688a15001226ec71585fb003e0024710401f8012008c05d8e2510c6094433882d1003e13a437b86fb1c4e11bc02181d6803f00240118e270106388200cc3f1147a1adc1c940179c4e388435d8e2e802b1a8415c867a802707bc714401180f6071c39f400f82220002003c019002e18940078013006a176c00a80471c9e37b40038e62801f007c016800f004a00d42ed801506ca004406181ef005e028409f8e38805f0f643598e5c803f176c0c18e388033189401a801f0c4a005c00c836510da20dc1d48493005a176c301846f18f216240078025002a0044061826d13d20f6427a8e5c805b001406a4019802e)) (q (ReplayFast.packedGroup 2 0x1c0018e0f002238940058005001e000c01180dd001a19c43368e2f0d7638aa006c0dd001e000c0058011001a389400280230032022c4408e29002e38bc07686bb08d638ac13485530b9a0052006ce2509ee13d40138e2f1376218c00f8e2b04a2004c006810c802f38941b2801f0da2009c2ea8e2a8023) (ReplayFast.packedGroup 0 0x2000c09a80088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28865 : (runProg 6 (evenMask 217) (s28865,get4 s28865 0) p28865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h116 h119 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s28865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5029,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1958,Z5816,Z1958,Z1958⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z6932 u6 6) u70 70),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z330,Z3871,Z330,Z330⟩,⟨(R u89 Z1389 89),Z5170,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2168,(R (R Z6067 u6 6) u70 70),Z2168,Z2168⟩,⟨(R (R Z2968 u50 50) u57 57),Z7088,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z595 74),Z4733,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1572,Z5317,Z1572,Z1572⟩,⟨Z2326,Z6412,Z2326,Z2326⟩,⟨Z3175,Z7408,Z3175,Z3175⟩⟩,⟨⟨Z883,Z4933,Z883,Z883⟩,⟨Z1755,Z5511,Z1755,Z1755⟩,⟨(R u48 Z2458 48),Z6732,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3432,Z7736,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1206 32),Z5058,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,Z5902,Z2016,Z2016⟩,⟨Z2773,(R (R Z6961 u6 6) u70 70),Z2773,Z2773⟩⟩,⟨⟨(R Z379 u6 6),Z3980,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1431 32),Z5201,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,(R (R Z6100 u6 6) u70 70),Z2205,Z2205⟩,⟨Z2997,Z7149,Z2997,Z2997⟩⟩,⟨⟨Z653,Z4764,Z653,Z653⟩,⟨(R u96 Z1604 96),Z5360,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,Z6542,Z2344,Z2344⟩,⟨(R Z3235 u55 55),Z7463,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z933 u81 81),Z4950,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1812 u115 115),Z5610,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2476 112),Z6785,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3462,(R Z7780 u123 123),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,⟨(R u96 Z1247 96),Z5078,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5994,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2817 119),(R (R Z7004 u6 6) u70 70),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R u74 Z505 74),Z4100,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u21 Z1486 21),Z5230,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2241 u123 123),Z6160,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3075,Z7310,Z3075,Z3075⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4806,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1642 32),Z5416,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),(R Z6594 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z7500,Z3319,Z3319⟩⟩,⟨⟨(R Z1015 u52 52),Z4974,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1852 116),Z5693,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2518 113),Z6849,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3832,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5137,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2130,(R (R Z6040 u6 6) u70 70),Z2130,Z2130⟩,⟨(R u119 (R u116 Z2867 116) 119),(R (R Z7035 u6 6) u70 70),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R Z538 u9 9),Z4320,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1531 32),Z5270,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),Z6350,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3135,(R Z7368 u123 123),Z3135,Z3135⟩⟩,⟨⟨Z765,Z4913,Z765,Z765⟩,⟨(R u96 Z1658 96),Z5482,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R Z6684 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3352,Z7551,Z3352,Z3352⟩⟩,⟨⟨Z1036,Z5000,Z1036,Z1036⟩,⟨Z1919,Z5743,Z1919,Z1919⟩,⟨(R u116 Z2667 116),(R (R Z6891 u6 6) u70 70),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1160 21),Z5034,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1973 u70 70),Z5849,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2749,(R (R Z6939 u6 6) u70 70),Z2749,Z2749⟩⟩,⟨⟨Z341,Z3875,Z341,Z341⟩,⟨(R u89 Z1400 89),Z5184,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u74 Z2172 74),(R (R Z6074 u6 6) u70 70),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2978,Z7102,Z2978,Z2978⟩⟩,⟨⟨Z621,Z4737,Z621,Z621⟩,⟨(R u32 Z1576 32),Z5337,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2331,Z6416,Z2331,Z2331⟩,⟨Z3181,Z7414,Z3181,Z3181⟩⟩,⟨⟨Z900,Z4937,Z900,Z900⟩,⟨Z1760,Z5542,Z1760,Z1760⟩,⟨(R u48 Z2463 48),Z6740,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3437,Z7747,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3699,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1218 32),Z5063,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,(R (R Z5954 u6 6) u70 70),Z2021,Z2021⟩,⟨Z2777,(R (R Z6966 u6 6) u70 70),Z2777,Z2777⟩⟩,⟨⟨(R Z401 u70 70),Z4000,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1445 96),Z5209,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2214,Z6120,Z2214,Z2214⟩,⟨Z3006,(R Z7165 u123 123),Z3006,Z3006⟩⟩,⟨⟨Z664,Z4770,Z664,Z664⟩,⟨(R u96 Z1608 96),Z5367,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,(R Z6564 u123 123),Z2348,Z2348⟩,⟨(R Z3260 u123 123),(R Z7472 u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z942,Z4957,Z942,Z942⟩,⟨Z1818,Z5624,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z6796,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3491,(R Z7794 u123 123),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z179,Z3762,Z179,Z179⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5092,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),Z6000,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2828 119),(R (R Z7009 u6 6) u70 70),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4148,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1502,Z5247,Z1502,Z1502⟩,⟨(R u48 Z2253 48),Z6237,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u116 Z3093 116),(R Z7318 u123 123),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z721 u70 70),Z4848,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1646 96),Z5455,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z6602,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,Z7526,Z3323,Z3323⟩⟩,⟨⟨(R u116 Z1019 116),Z4979,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1863 116),Z5704,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6855,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3528⟩⟩,⟨⟨⟨Z300,Z3849,Z300,Z300⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5141,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2135 u73 73),(R (R Z6045 u6 6) u70 70),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2924 113),Z7063,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z557,Z4444,Z557,Z557⟩,⟨(R u32 Z1535 32),Z5275,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,Z6368,Z2295,Z2295⟩,⟨Z3144,Z7376,Z3144,Z3144⟩⟩,⟨⟨Z773,Z4921,Z773,Z773⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2428 112),(R Z6710 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3386,Z7588,Z3386,Z3386⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5006,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1924,Z5749,Z1924,Z1924⟩,⟨(R u116 Z2673 116),(R (R Z6896 u6 6) u70 70),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u119 Z1181 119),Z5044,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6949 u6 6) u70 70),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z349 u67 67),Z3879,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z5192,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2183,(R (R Z6084 u6 6) u70 70),Z2183,Z2183⟩,⟨Z2988,(R Z7135 u123 123),Z2988,Z2988⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4751,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z5345,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2335,Z6432,Z2335,Z2335⟩,⟨Z3190,(R Z7451 u123 123),Z3190,Z3190⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4941,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1765,Z5546,Z1765,Z1765⟩,⟨(R u48 Z2467 48),Z6766,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3446,(R Z7761 u123 123),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3706,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1232 96),Z5067,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z5960,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2781,(R (R Z6992 u6 6) u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z497 74),Z4056,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1452 96),Z5214,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,Z6134,Z2226,Z2226⟩,⟨(R u51 Z3017 51),(R Z7172 u123 123),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z669 u73 73),Z4775,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1632 32),Z5379,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),Z6572,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7486 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4966,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1843 u52 52),Z5658,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2484 112),(R Z6804 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,(R Z7801 u123 123),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z185,Z3813,Z185,Z185⟩,⟨Z1307,Z5104,Z1307,Z1307⟩,⟨Z2079,(R Z6022 u123 123),Z2079,Z2079⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7017 u6 6) u70 70),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z518,Z4196,Z518,Z518⟩,⟨(R u89 Z1511 89),Z5260,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2260 48),(R Z6288 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3109,Z7327,Z3109,Z3109⟩⟩,⟨⟨Z737,Z4903,Z737,Z737⟩,⟨(R u96 Z1650 96),Z5470,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z6625,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,Z7531,Z3327,Z3327⟩⟩,⟨⟨(R u116 Z1024 116),Z4991,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5711,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2555 113),(R Z6861 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3536⟩⟩,⟨⟨⟨Z317,Z3860,Z317,Z317⟩,⟨Z1360,Z5146,Z1360,Z1360⟩,⟨Z2150,(R (R Z6050 u6 6) u70 70),Z2150,Z2150⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7073,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4508,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1549 96),Z5293,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2310,Z6390,Z2310,Z2310⟩,⟨Z3153,(R Z7395 u123 123),Z3153,Z3153⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4925,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1734 u33 33),Z5497,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2432 112),(R (R Z6718 u6 6) u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,(R Z7595 u123 123),Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1104 21),Z5014,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1930,Z5787,Z1930,Z1930⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R Z6918 u6 6) u70 70),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u119 Z1194 119),Z5053,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2002 u55 55),Z5871,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2768,(R (R Z6954 u6 6) u70 70),Z2768,Z2768⟩⟩,⟨⟨Z359,Z3884,Z359,Z359⟩,⟨(R u32 Z1424 32),Z5196,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2200,(R (R (R Z6094 u6 6) u70 70) u123 123),Z2200,Z2200⟩,⟨Z2993,Z7142,Z2993,Z2993⟩⟩,⟨⟨Z646,Z4758,Z646,Z646⟩,⟨(R u96 Z1600 96),Z5355,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2340,Z6534,Z2340,Z2340⟩,⟨Z3208,Z7458,Z3208,Z3208⟩⟩,⟨⟨Z924,Z4945,Z924,Z924⟩,⟨(R u51 Z1782 51),Z5586,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2472 112),Z6772,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,(R Z7774 u123 123),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3715,Z152,Z152⟩,⟨(R u96 Z1241 96),Z5071,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z5980,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2785,(R (R (R Z6999 u6 6) u70 70) u123 123),Z2785,Z2785⟩⟩,⟨⟨(R u74 Z501 74),Z4076,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1466,Z5224,Z1466,Z1466⟩,⟨Z2237,Z6143,Z2237,Z2237⟩,⟨Z3052,Z7304,Z3052,Z3052⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4782,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u32 Z1636 32),Z5397,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z6576,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7492,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z992,Z4970,Z992,Z992⟩,⟨(R u116 Z1847 116),Z5669,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2508 113),Z6841,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3514,Z7826,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3828,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1333 u10 10),Z5122,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6030 u6 6) u70 70),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2862 u52 52) u55 55),(R (R Z7028 u6 6) u70 70),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R Z533 u9 9),Z4228,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1521 32),Z5265,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z6316,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7362,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z742,Z4907,Z742,Z742⟩,⟨(R u96 Z1654 96),Z5478,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z6648 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z7543,Z3335,Z3335⟩⟩,⟨⟨(R u116 Z1030 116),Z4995,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1906,Z5720,Z1906,Z1906⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6881 u123 123),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3563⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3864,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1379,Z5154,Z1379,Z1379⟩,⟨(R Z2162 u10 10),(R (R Z6063 u6 6) u70 70),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2959,(R Z7080 u123 123),Z2959,Z2959⟩⟩,⟨⟨Z590,Z4676,Z590,Z590⟩,⟨(R u96 Z1559 96),Z5305,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,Z6398,Z2314,Z2314⟩,⟨Z3157,Z7402,Z3157,Z3157⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4929,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5505,Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R (R Z6726 u6 6) u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,Z7607,Z3424,Z3424⟩⟩,⟨⟨Z1139,Z5018,Z1139,Z1139⟩,⟨(R Z1950 u6 6),Z5812,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z6927 u6 6) u70 70),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3654,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5030,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1967,Z5834,Z1967,Z1967⟩,⟨(R u113 Z2724 113),(R (R Z6933 u6 6) u70 70),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z334,Z3872,Z334,Z334⟩,⟨Z1394,Z5173,Z1394,Z1394⟩,⟨(R u74 Z2169 74),(R (R Z6068 u6 6) u70 70),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7093 u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z606 74),Z4734,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1573 32),Z5319,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z6413,Z2327,Z2327⟩,⟨Z3176,(R Z7409 u123 123),Z3176,Z3176⟩⟩,⟨⟨Z894,Z4934,Z894,Z894⟩,⟨Z1756,Z5537,Z1756,Z1756⟩,⟨(R u48 Z2460 48),Z6735,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3433,(R Z7739 u123 123),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3686,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1209 32),Z5059,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2017 119),(R Z5946 u123 123),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2774,(R (R Z6962 u6 6) u70 70),Z2774,Z2774⟩⟩,⟨⟨Z385,Z3984,Z385,Z385⟩,⟨(R u32 Z1432 32),Z5203,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,Z6108,Z2208,Z2208⟩,⟨Z2998,(R Z7150 u123 123),Z2998,Z2998⟩⟩,⟨⟨Z654,Z4767,Z654,Z654⟩,⟨(R u96 Z1605 96),Z5362,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2345,Z6544,Z2345,Z2345⟩,⟨(R Z3236 u55 55),Z7465,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z934 u81 81),Z4951,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5611,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),(R Z6791 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,Z7781,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z164,Z3759,Z164,Z164⟩,⟨(R u89 Z1281 89),Z5080,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2065 112),Z5995,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2821 119),(R (R Z7006 u6 6) u70 70),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4124,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R Z1489 u25 25),Z5236,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2242,(R Z6162 u123 123),Z2242,Z2242⟩,⟨(R Z3077 u52 52),Z7311,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u74 Z703 74),Z4808,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1643 96),Z5417,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),(R Z6596 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z7522,Z3320,Z3320⟩⟩,⟨⟨Z1016,Z4976,Z1016,Z1016⟩,⟨(R u116 Z1854 116),Z5697,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6851,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1340 89),Z5138,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2131 u73 73),(R (R Z6041 u6 6) u70 70),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u119 Z2870 119),(R (R (R Z7036 u6 6) u70 70) u123 123),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z544,Z4384,Z544,Z544⟩,⟨(R u32 Z1532 32),Z5271,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z6352,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3138,Z7369,Z3138,Z3138⟩⟩,⟨⟨Z766,Z4915,Z766,Z766⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5484,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2409 48),Z6686,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3359,(R Z7559 u123 123),Z3359,Z3359⟩⟩,⟨⟨(R u21 Z1044 21),Z5001,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1920,Z5744,Z1920,Z1920⟩,⟨(R u116 Z2670 116),(R (R Z6892 u6 6) u70 70),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3663,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u21 Z1162 21),Z5035,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1974 u70 70),Z5852,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2750,(R (R Z6941 u6 6) u70 70),Z2750,Z2750⟩⟩,⟨⟨Z342,Z3876,Z342,Z342⟩,⟨Z1403,Z5185,Z1403,Z1403⟩,⟨(R u74 Z2177 74),(R (R Z6076 u6 6) u70 70),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2979,Z7128,Z2979,Z2979⟩⟩,⟨⟨Z622,Z4738,Z622,Z622⟩,⟨(R u32 Z1577 32),Z5340,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,Z6420,Z2332,Z2332⟩,⟨Z3182,Z7415,Z3182,Z3182⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4938,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1761,Z5543,Z1761,Z1761⟩,⟨(R u48 Z2464 48),Z6741,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3439,Z7749,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1219 32),Z5064,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2022 119),(R (R Z5955 u6 6) u70 70),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2778,(R (R Z6968 u6 6) u70 70),Z2778,Z2778⟩⟩,⟨⟨(R Z403 u70 70),Z4032,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1446 96),Z5211,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,Z6129,Z2217,Z2217⟩,⟨(R u51 Z3007 51),Z7166,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z665 u73 73),Z4771,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1627 32),Z5368,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),Z6566,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,Z7480,Z3264,Z3264⟩⟩,⟨⟨(R Z957 u17 17),Z4958,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1822,Z5649,Z1822,Z1822⟩,⟨(R u112 Z2481 112),Z6797,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3493,Z7795,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z180,Z3763,Z180,Z180⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5097,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2073 112),Z6002,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2833 119),(R (R Z7011 u6 6) u70 70),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4152,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u89 Z1504 89),Z5253,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2254 48),Z6240,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3101 u123 123),Z7319,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z724,Z4854,Z724,Z724⟩,⟨(R u96 Z1647 96),Z5459,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z6604,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,Z7528,Z3324,Z3324⟩⟩,⟨⟨Z1021,Z4981,Z1021,Z1021⟩,⟨Z1866,Z5706,Z1866,Z1866⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6856,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3530⟩⟩,⟨⟨⟨Z308,Z3854,Z308,Z308⟩,⟨(R u74 Z1347 74),Z5143,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2136,(R (R Z6046 u6 6) u70 70),Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z7065,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4456,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1546 96),Z5280,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2300,Z6369,Z2300,Z2300⟩,⟨Z3145,Z7378,Z3145,Z3145⟩⟩,⟨⟨Z774,Z4922,Z774,Z774⟩,⟨Z1712,Z5490,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z6712 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,Z7589,Z3388,Z3388⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5007,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1925,Z5771,Z1925,Z1925⟩,⟨(R u116 Z2674 116),(R (R Z6898 u6 6) u70 70),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u119 Z1184 119),Z5046,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1990,Z5864,Z1990,Z1990⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6950 u6 6) u70 70),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z3880,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1418 32),Z5193,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,(R (R Z6089 u6 6) u70 70),Z2189,Z2189⟩,⟨Z2989,Z7137,Z2989,Z2989⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4752,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5346,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2336,Z6440,Z2336,Z2336⟩,⟨Z3191,Z7453,Z3191,Z3191⟩⟩,⟨⟨Z920,Z4942,Z920,Z920⟩,⟨Z1770,Z5548,Z1770,Z1770⟩,⟨(R u48 Z2468 48),Z6769,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3447,Z7769,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1235 96),Z5068,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z5968,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2782,(R (R Z6993 u6 6) u70 70),Z2782,Z2782⟩⟩,⟨⟨(R u74 Z498 74),Z4060,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1456 96),Z5215,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2230,Z6138,Z2230,Z2230⟩,⟨Z3018,Z7293,Z3018,Z3018⟩⟩,⟨⟨(R Z670 u73 73),Z4777,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1633 32),Z5380,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z6573,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7487,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4967,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1844 u52 52),Z5665,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2485 112),Z6808,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,Z7809,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z186,Z3823,Z186,Z186⟩,⟨Z1325,Z5105,Z1325,Z1325⟩,⟨Z2083,(R Z6024 u123 123),Z2083,Z2083⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7019 u6 6) u70 70),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z519,Z4212,Z519,Z519⟩,⟨(R Z1516 u85 85),Z5261,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2261 48),Z6293,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,Z7353,Z3115,Z3115⟩⟩,⟨⟨Z739,Z4904,Z739,Z739⟩,⟨(R u96 Z1651 96),Z5475,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,⟨Z3328,Z7536,Z3328,Z3328⟩⟩,⟨⟨(R u116 Z1025 116),Z4992,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5712,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2556 113),Z6862,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3540⟩⟩,⟨⟨⟨Z318,Z3861,Z318,Z318⟩,⟨Z1368,Z5147,Z1368,Z1368⟩,⟨Z2153,(R (R Z6052 u6 6) u70 70),Z2153,Z2153⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7074,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4512,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),Z5298,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2311,Z6392,Z2311,Z2311⟩,⟨Z3154,Z7396,Z3154,Z3154⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4926,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5498,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R (R Z6721 u6 6) u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,Z7596,Z3397,Z3397⟩⟩,⟨⟨Z1113,Z5015,Z1113,Z1113⟩,⟨Z1932,Z5788,Z1932,Z1932⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z6922 u6 6) u70 70),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3679,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1195 u85 85),Z5055,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2009 119),Z5872,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2769,(R (R Z6956 u6 6) u70 70),Z2769,Z2769⟩⟩,⟨⟨Z360,Z3885,Z360,Z360⟩,⟨(R u32 Z1425 32),Z5197,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,(R (R (R Z6095 u6 6) u70 70) u123 123),Z2202,Z2202⟩,⟨Z2994,(R Z7143 u123 123),Z2994,Z2994⟩⟩,⟨⟨Z647,Z4760,Z647,Z647⟩,⟨(R u96 Z1601 96),Z5356,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,Z6536,Z2341,Z2341⟩,⟨Z3210,(R Z7459 u123 123),Z3210,Z3210⟩⟩,⟨⟨Z927,Z4946,Z927,Z927⟩,⟨(R u51 Z1785 51),Z5588,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2473 112),Z6776,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3454,Z7775,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z153,Z3716,Z153,Z153⟩,⟨(R u96 Z1242 96),Z5072,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z5990,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2786,(R (R Z7000 u6 6) u70 70),Z2786,Z2786⟩⟩,⟨⟨(R u74 Z502 74),Z4080,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u21 Z1474 21),Z5225,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2238 u123 123),Z6150,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3055,(R Z7305 u123 123),Z3055,Z3055⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4800,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1637 32),Z5403,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),Z6584,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7493,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1001,Z4971,Z1001,Z1001⟩,⟨Z1848,Z5671,Z1848,Z1848⟩,⟨(R u113 Z2509 113),Z6843,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3515,(R Z7848 u123 123),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3829,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5127,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6032 u6 6) u70 70),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2864 u55 55),(R (R (R Z7029 u6 6) u70 70) u123 123),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z534 u9 9),Z4232,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1522 32),Z5266,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z6340,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3132,Z7363,Z3132,Z3132⟩⟩,⟨⟨Z747,Z4910,Z747,Z747⟩,⟨(R u96 Z1655 96),Z5479,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z6650,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R Z7544 u123 123),Z3337,Z3337⟩⟩,⟨⟨(R u116 Z1031 116),Z4996,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1911,Z5727,Z1911,Z1911⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6882,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3564⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3866,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1380,Z5160,Z1380,Z1380⟩,⟨Z2164,(R (R Z6064 u6 6) u70 70),Z2164,Z2164⟩,⟨Z2962,Z7082,Z2962,Z2962⟩⟩,⟨⟨(R Z591 u10 10),Z4716,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1560 96),Z5306,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,Z6400,Z2315,Z2315⟩,⟨Z3158,Z7403,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4930,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z5506,Z1750,Z1750⟩,⟨(R u112 Z2437 112),(R (R Z6728 u6 6) u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3425,Z7626,Z3425,Z3425⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5019,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1953,Z5813,Z1953,Z1953⟩,⟨(R u113 Z2712 113),(R (R Z6929 u6 6) u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1147 u70 70),Z5031,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1971,Z5837,Z1971,Z1971⟩,⟨Z2734,(R (R Z6936 u6 6) u70 70),Z2734,Z2734⟩⟩,⟨⟨Z336,Z3873,Z336,Z336⟩,⟨(R u89 Z1397 89),Z5178,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2170,(R (R Z6070 u6 6) u70 70),Z2170,Z2170⟩,⟨(R (R Z2971 u50 50) u57 57),Z7097,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z616,Z4735,Z616,Z616⟩,⟨(R u32 Z1574 32),Z5327,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,Z6414,Z2328,Z2328⟩,⟨Z3179,Z7410,Z3179,Z3179⟩⟩,⟨⟨Z895,Z4935,Z895,Z895⟩,⟨Z1758,Z5540,Z1758,Z1758⟩,⟨(R u48 Z2461 48),Z6738,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3434,Z7743,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1215 32),Z5060,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2019 119),Z5951,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2775,(R (R Z6963 u6 6) u70 70),Z2775,Z2775⟩⟩,⟨⟨Z386,Z3988,Z386,Z386⟩,⟨(R u96 Z1440 96),Z5205,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,Z6113,Z2209,Z2209⟩,⟨(R u51 Z3004 51),Z7153,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z658,Z4768,Z658,Z658⟩,⟨(R u96 Z1606 96),Z5363,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2346,Z6552,Z2346,Z2346⟩,⟨(R u119 Z3251 119),(R Z7466 u123 123),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z936,Z4952,Z936,Z936⟩,⟨(R (R Z1815 u67 67) u115 115),Z5612,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),Z6792,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3488,(R Z7789 u123 123),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z165,Z3760,Z165,Z165⟩,⟨(R u89 Z1284 89),Z5083,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2067 112),Z5996,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2822 119),(R (R (R Z7007 u6 6) u70 70) u123 123),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4140,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u89 Z1498 89),Z5237,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2243 48),(R Z6164 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3078 u52 52),Z7312,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u74 Z704 74),Z4811,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1644 96),Z5453,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z6598,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z7523,Z3321,Z3321⟩⟩,⟨⟨Z1017,Z4977,Z1017,Z1017⟩,⟨(R u116 Z1856 116),Z5699,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6853,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3847,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5139,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2133 u73 73),(R (R Z6042 u6 6) u70 70),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7055,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z545,Z4408,Z545,Z545⟩,⟨(R u32 Z1533 32),Z5272,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z6362,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3140,Z7370,Z3140,Z3140⟩⟩,⟨⟨Z771,Z4916,Z771,Z771⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5486,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2410 48),Z6688,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3384,Z7565,Z3384,Z3384⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5002,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1922,Z5745,Z1922,Z1922⟩,⟨(R u116 Z2671 116),(R (R Z6893 u6 6) u70 70),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R Z1173 u55 55),Z5036,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1975 u70 70),Z5859,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2754,(R (R (R Z6944 u6 6) u70 70) u123 123),Z2754,Z2754⟩⟩,⟨⟨(R Z347 u67 67),Z3877,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1411 u123 123),Z5186,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u74 Z2180 74),(R (R Z6081 u6 6) u70 70),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2984,Z7129,Z2984,Z2984⟩⟩,⟨⟨Z628,Z4740,Z628,Z628⟩,⟨(R u32 Z1578 32),Z5342,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,Z6421,Z2333,Z2333⟩,⟨Z3184,Z7444,Z3184,Z3184⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4939,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1762,Z5544,Z1762,Z1762⟩,⟨(R u48 Z2465 48),Z6743,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3443,Z7751,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3703,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1221 32),Z5065,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,(R (R Z5956 u6 6) u70 70),Z2025,Z2025⟩,⟨Z2779,(R (R (R Z6969 u6 6) u70 70) u123 123),Z2779,Z2779⟩⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,⟨(R u96 Z1450 96),Z5212,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,Z6132,Z2219,Z2219⟩,⟨Z3009,(R Z7170 u123 123),Z3009,Z3009⟩⟩,⟨⟨(R Z666 u73 73),Z4773,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1628 32),Z5375,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z6568,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7481 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z967,Z4960,Z967,Z967⟩,⟨Z1831,Z5652,Z1831,Z1831⟩,⟨(R u112 Z2482 112),Z6798,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3495,(R Z7796 u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z183,Z3764,Z183,Z183⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5098,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2074 112),Z6004,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7013 u6 6) u70 70),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨(R u89 Z1505 89),Z5258,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2255 48),Z6265,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,Z7322,Z3105,Z3105⟩⟩,⟨⟨Z735,Z4877,Z735,Z735⟩,⟨(R u96 Z1648 96),Z5466,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z6612,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R Z7529 u123 123),Z3325,Z3325⟩⟩,⟨⟨(R u116 Z1022 116),Z4983,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨(R u113 Z2553 113),Z6858,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3531⟩⟩,⟨⟨⟨Z309,Z3855,Z309,Z309⟩,⟨(R u74 Z1350 74),Z5144,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2141,(R (R Z6047 u6 6) u70 70),Z2141,Z2141⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7066 u123 123),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4464,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),Z5286,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,Z6372,Z2302,Z2302⟩,⟨Z3147,(R Z7390 u123 123),Z3147,Z3147⟩⟩,⟨⟨Z775,Z4923,Z775,Z775⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨(R u112 Z2430 112),(R (R Z6713 u6 6) u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3393,Z7590,Z3393,Z3393⟩⟩,⟨⟨Z1095,Z5012,Z1095,Z1095⟩,⟨Z1927,Z5776,Z1927,Z1927⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R (R Z6899 u6 6) u70 70) u123 123),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3672,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u119 Z1192 119),Z5049,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z1998 u55 55),Z5865,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6951 u6 6) u70 70),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z352 u67 67),Z3881,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),Z5194,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2191,(R (R Z6090 u6 6) u70 70),Z2191,Z2191⟩,⟨Z2990,Z7138,Z2990,Z2990⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4754,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5347,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,(R Z6444 u123 123),Z2338,Z2338⟩,⟨Z3193,Z7454,Z3193,Z3193⟩⟩,⟨⟨Z921,Z4943,Z921,Z921⟩,⟨(R u51 Z1773 51),Z5549,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2469 48),Z6770,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3449,Z7771,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨(R u96 Z1236 96),Z5069,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z5974,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2783,(R (R Z6994 u6 6) u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u74 Z499 74),Z4064,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1457 96),Z5217,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,Z6141,Z2233,Z2233⟩,⟨(R u51 Z3019 51),Z7298,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z671,Z4779,Z671,Z671⟩,⟨(R u32 Z1634 32),Z5390,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2360 48),Z6574,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7488 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4968,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1845,Z5666,Z1845,Z1845⟩,⟨(R u112 Z2487 112),Z6839,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3510,Z7811,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z187,Z3826,Z187,Z187⟩,⟨(R (R Z1328 u10 10) u25 25),Z5110,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2084,Z6026,Z2084,Z2084⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R (R Z7020 u6 6) u70 70) u123 123),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z522,Z4216,Z522,Z522⟩,⟨Z1519,Z5263,Z1519,Z1519⟩,⟨(R u112 Z2269 112),Z6296,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,Z7354,Z3121,Z3121⟩⟩,⟨⟨Z740,Z4905,Z740,Z740⟩,⟨(R u96 Z1652 96),Z5476,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z6636,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,Z7538,Z3331,Z3331⟩⟩,⟨⟨Z1027,Z4993,Z1027,Z1027⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5714,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2557 113),Z6864,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3542⟩⟩,⟨⟨⟨Z320,Z3862,Z320,Z320⟩,⟨Z1370,Z5151,Z1370,Z1370⟩,⟨(R Z2158 u10 10),(R (R Z6061 u6 6) u70 70),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2946,Z7077,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨(R u96 Z1557 96),Z5303,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,(R Z6394 u123 123),Z2312,Z2312⟩,⟨Z3155,(R Z7397 u123 123),Z3155,Z3155⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4927,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5501,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z6722 u6 6) u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,Z7598,Z3399,Z3399⟩⟩,⟨⟨(R Z1121 u6 6),Z5016,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z1946 u6 6),Z5807,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z6923 u6 6) u70 70),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3680,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1201,Z5056,Z1201,Z1201⟩,⟨Z2010,(R (R Z5879 u6 6) u70 70),Z2010,Z2010⟩,⟨Z2770,(R (R (R Z6957 u6 6) u70 70) u123 123),Z2770,Z2770⟩⟩,⟨⟨(R Z377 u6 6),Z3886,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1426 32),Z5198,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,(R (R (R Z6096 u6 6) u70 70) u123 123),Z2203,Z2203⟩,⟨Z2995,Z7144,Z2995,Z2995⟩⟩,⟨⟨Z648,Z4762,Z648,Z648⟩,⟨(R u96 Z1602 96),Z5357,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,Z6537,Z2342,Z2342⟩,⟨Z3211,Z7460,Z3211,Z3211⟩⟩,⟨⟨(R Z930 u81 81),Z4947,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1787 u33 33),Z5597,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2474 112),Z6779,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,Z7777,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z154,Z3733,Z154,Z154⟩,⟨(R u96 Z1244 96),Z5074,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z5992,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2815 119),(R (R Z7001 u6 6) u70 70),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R u74 Z503 74),Z4084,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1476,Z5226,Z1476,Z1476⟩,⟨(R Z2239 u123 123),Z6152,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3056,Z7306,Z3056,Z3056⟩⟩,⟨⟨(R Z694 u10 10),Z4802,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1639 32),Z5405,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2364 48),Z6592,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z7494,Z3317,Z3317⟩⟩,⟨⟨Z1010,Z4972,Z1010,Z1010⟩,⟨(R u116 Z1850 116),Z5679,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2515 113),(R Z6846 u123 123),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3517,(R Z7852 u123 123),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3830,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u89 Z1337 89),Z5128,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6037 u6 6) u70 70),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z7030 u6 6) u70 70),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z536 u9 9),Z4236,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1523 32),Z5267,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R Z6342 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3133,Z7365,Z3133,Z3133⟩⟩,⟨⟨Z749,Z4911,Z749,Z749⟩,⟨(R u96 Z1656 96),Z5480,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),Z6652,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,Z7545,Z3339,Z3339⟩⟩,⟨⟨(R u116 Z1034 116),Z4997,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1912,Z5733,Z1912,Z1912⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z6885 u6 6) u70 70),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3566⟩⟩,⟨⟨⟨Z328,Z3868,Z328,Z328⟩,⟨(R Z1381 u25 25),Z5166,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u74 Z2166 74),(R (R Z6065 u6 6) u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2965,Z7086,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z593 74),Z4720,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1561 96),Z5309,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2317,Z6409,Z2317,Z2317⟩,⟨Z3163,Z7404,Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4931,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1752,Z5507,Z1752,Z1752⟩,⟨(R u48 Z2456 48),(R (R (R Z6729 u6 6) u70 70) u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3427,Z7733,Z3427,Z3427⟩⟩,⟨⟨(R Z1143 u85 85),Z5020,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1955,Z5814,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R (R (R Z6930 u6 6) u70 70) u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,Z5033,Z1148,Z1148⟩,⟨(R Z1972 u70 70),Z5841,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2748,(R (R Z6937 u6 6) u70 70),Z2748,Z2748⟩⟩,⟨⟨Z340,Z3874,Z340,Z340⟩,⟨(R u89 Z1398 89),Z5183,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u74 Z2171 74),(R (R Z6072 u6 6) u70 70),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2973,Z7099,Z2973,Z2973⟩⟩,⟨⟨Z618,Z4736,Z618,Z618⟩,⟨(R u32 Z1575 32),Z5330,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,Z6415,Z2329,Z2329⟩,⟨Z3180,Z7413,Z3180,Z3180⟩⟩,⟨⟨Z897,Z4936,Z897,Z897⟩,⟨Z1759,Z5541,Z1759,Z1759⟩,⟨(R u48 Z2462 48),Z6739,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3436,(R Z7746 u123 123),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1216 32),Z5062,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2020 119),(R (R Z5953 u6 6) u70 70),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2776,(R (R Z6964 u6 6) u70 70),Z2776,Z2776⟩⟩,⟨⟨(R Z400 u70 70),Z3992,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u96 Z1444 96),Z5206,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2210,Z6116,Z2210,Z2210⟩,⟨Z3005,Z7155,Z3005,Z3005⟩⟩,⟨⟨Z659,Z4769,Z659,Z659⟩,⟨(R u96 Z1607 96),Z5366,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2347,Z6558,Z2347,Z2347⟩,⟨(R u119 Z3252 119),Z7471,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z941,Z4956,Z941,Z941⟩,⟨(R (R Z1817 u67 67) u115 115),Z5613,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),Z6793,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3489,Z7790,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z178,Z3761,Z178,Z178⟩,⟨(R u89 Z1287 89),Z5091,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2070 112),Z5998,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2823 119),(R (R Z7008 u6 6) u70 70),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4144,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 Z1499 89),Z5242,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2248 48),Z6166,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u116 Z3092 116),Z7315,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u74 Z716 74),Z4834,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1645 96),Z5454,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z6600,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,Z7524,Z3322,Z3322⟩⟩,⟨⟨Z1018,Z4978,Z1018,Z1018⟩,⟨(R u116 Z1860 116),Z5701,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6854 u123 123),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3848,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u89 Z1342 89),Z5140,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2134 u73 73),(R (R Z6044 u6 6) u70 70),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u116 Z2879 116),Z7059,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z548,Z4440,Z548,Z548⟩,⟨(R u32 Z1534 32),Z5274,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z6364,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3143,Z7372,Z3143,Z3143⟩⟩,⟨⟨Z772,Z4917,Z772,Z772⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5487,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2411 48),(R Z6704 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3385,(R Z7566 u123 123),Z3385,Z3385⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5004,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1923,Z5746,Z1923,Z1923⟩,⟨(R u116 Z2672 116),(R (R Z6894 u6 6) u70 70),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1180,Z5042,Z1180,Z1180⟩,⟨(R Z1976 u70 70),Z5860,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6946 u6 6) u70 70),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z348 u67 67),Z3878,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1413,Z5189,Z1413,Z1413⟩,⟨(R u74 Z2182 74),(R (R Z6082 u6 6) u70 70),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2985,Z7130,Z2985,Z2985⟩⟩,⟨⟨Z634,Z4745,Z634,Z634⟩,⟨(R u32 Z1579 32),Z5344,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2334,Z6422,Z2334,Z2334⟩,⟨Z3189,Z7445,Z3189,Z3189⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4940,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1763,Z5545,Z1763,Z1763⟩,⟨(R u48 Z2466 48),Z6765,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,(R Z7752 u123 123),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3704,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1229 96),Z5066,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z5958,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2780,(R (R Z6970 u6 6) u70 70),Z2780,Z2780⟩⟩,⟨⟨(R Z405 u70 70),Z4052,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1451 96),Z5213,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2224,Z6133,Z2224,Z2224⟩,⟨(R u51 Z3016 51),Z7171,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z667 u73 73),Z4774,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1630 32),Z5376,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2351 48),Z6569,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7482,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4961,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1839 u52 52),Z5653,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2483 112),Z6803,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3496,Z7798,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z184,Z3810,Z184,Z184⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5100,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2076 112),Z6020,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R (R Z7014 u6 6) u70 70) u123 123),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z517,Z4176,Z517,Z517⟩,⟨Z1508,Z5259,Z1508,Z1508⟩,⟨(R u48 Z2259 48),Z6284,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3108,Z7324,Z3108,Z3108⟩⟩,⟨⟨Z736,Z4900,Z736,Z736⟩,⟨(R u96 Z1649 96),Z5467,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R Z6624 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,Z7530,Z3326,Z3326⟩⟩,⟨⟨Z1023,Z4985,Z1023,Z1023⟩,⟨Z1873,Z5710,Z1873,Z1873⟩,⟨(R u113 Z2554 113),Z6860,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3533⟩⟩,⟨⟨⟨Z310,Z3859,Z310,Z310⟩,⟨(R u74 Z1353 74),Z5145,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2144,(R (R Z6048 u6 6) u70 70),Z2144,Z2144⟩,⟨(R u113 Z2936 113),Z7067,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4500,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z5287,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2305,Z6373,Z2305,Z2305⟩,⟨Z3152,Z7391,Z3152,Z3152⟩⟩,⟨⟨Z777,Z4924,Z777,Z777⟩,⟨Z1725,Z5495,Z1725,Z1725⟩,⟨(R u112 Z2431 112),(R (R Z6717 u6 6) u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,Z7594,Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1102 21),Z5013,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1929,Z5785,Z1929,Z1929⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z6900 u6 6) u70 70),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 Z1193 119),Z5050,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1999,Z5870,Z1999,Z1999⟩,⟨Z2764,(R (R Z6952 u6 6) u70 70),Z2764,Z2764⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨(R u32 Z1420 32),Z5195,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2193,(R (R Z6092 u6 6) u70 70),Z2193,Z2193⟩,⟨Z2991,Z7140,Z2991,Z2991⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4757,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5353,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,Z6448,Z2339,Z2339⟩,⟨Z3207,Z7456,Z3207,Z3207⟩⟩,⟨⟨Z922,Z4944,Z922,Z922⟩,⟨(R u51 Z1775 51),Z5572,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2471 48),Z6771,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,Z7773,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z146,Z3712,Z146,Z146⟩,⟨(R u96 Z1238 96),Z5070,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z5976,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2784,(R (R Z6996 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z500 74),Z4068,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1458 96),Z5218,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2236 u123 123),Z6142,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3022 u57 57),Z7302,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z681,Z4780,Z681,Z681⟩,⟨(R u32 Z1635 32),Z5394,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2361 48),Z6575,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7491,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z989,Z4969,Z989,Z989⟩,⟨Z1846,Z5667,Z1846,Z1846⟩,⟨(R u113 Z2507 113),Z6840,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3512,Z7816,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3827,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5111,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6029 u6 6) u70 70),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2840,(R (R Z7021 u6 6) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z531,Z4220,Z531,Z531⟩,⟨(R u32 Z1520 32),Z5264,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z6314,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7355,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z741,Z4906,Z741,Z741⟩,⟨(R u96 Z1653 96),Z5477,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R Z6646 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z7539,Z3333,Z3333⟩⟩,⟨⟨(R u116 Z1028 116),Z4994,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1899,Z5715,Z1899,Z1899⟩,⟨(R u113 Z2558 113),Z6877,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3543⟩⟩,⟨⟨⟨(R Z321 u5 5),Z3863,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1377,Z5152,Z1377,Z1377⟩,⟨(R Z2161 u10 10),(R (R Z6062 u6 6) u70 70),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2958,Z7079,Z2958,Z2958⟩⟩,⟨⟨(R Z588 u10 10),Z4548,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1558 96),Z5304,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,(R Z6396 u123 123),Z2313,Z2313⟩,⟨Z3156,Z7401,Z3156,Z3156⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4928,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5504,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z6723 u6 6) u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3422,Z7602,Z3422,Z3422⟩⟩,⟨⟨Z1134,Z5017,Z1134,Z1134⟩,⟨(R Z1948 u6 6),Z5809,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u116 Z2680 116),(R (R Z6924 u6 6) u70 70),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3683,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1203 32),Z5057,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2015 119),Z5883,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2771,(R (R Z6958 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z378,Z3976,Z378,Z378⟩,⟨(R u32 Z1430 32),Z5199,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,(R (R Z6098 u6 6) u70 70),Z2204,Z2204⟩,⟨Z2996,Z7147,Z2996,Z2996⟩⟩,⟨⟨Z652,Z4763,Z652,Z652⟩,⟨(R u96 Z1603 96),Z5358,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,Z6540,Z2343,Z2343⟩,⟨Z3234,Z7461,Z3234,Z3234⟩⟩,⟨⟨(R Z932 u81 81),Z4949,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1796,Z5603,Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z6784,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,Z7779,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨(R u96 Z1245 96),Z5077,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5993,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2816 119),(R (R Z7002 u6 6) u70 70),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R u74 Z504 74),Z4092,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u21 Z1480 21),Z5228,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2240 u123 123),Z6158,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3073 u52 52),Z7307,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R Z695 u6 6),Z4804,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1640 32),Z5414,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2375 112),(R Z6593 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩,⟨⟨(R Z1014 u52 52),Z4973,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1851,Z5692,Z1851,Z1851⟩,⟨(R u113 Z2516 113),Z6848,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3831,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u89 Z1338 89),Z5133,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2110,(R (R Z6038 u6 6) u70 70),Z2110,Z2110⟩,⟨(R Z2866 u52 52),(R (R (R Z7034 u6 6) u70 70) u123 123),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z537,Z4300,Z537,Z537⟩,⟨(R u32 Z1530 32),Z5269,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),Z6349,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3134,Z7367,Z3134,Z3134⟩⟩,⟨⟨Z761,Z4912,Z761,Z761⟩,⟨(R u96 Z1657 96),Z5481,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z6680,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,(R Z7550 u123 123),Z3341,Z3341⟩⟩,⟨⟨(R u116 Z1035 116),Z4999,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1918,Z5738,Z1918,Z1918⟩,⟨(R u116 Z2666 116),(R (R Z6887 u6 6) u70 70),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3572⟩⟩,⟨⟨⟨Z329,Z3869,Z329,Z329⟩,⟨(R u89 Z1388 89),Z5167,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2167,(R (R Z6066 u6 6) u70 70),Z2167,Z2167⟩,⟨(R (R Z2967 u50 50) u57 57),Z7087,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z4732,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1570,Z5312,Z1570,Z1570⟩,⟨Z2318,Z6410,Z2318,Z2318⟩,⟨Z3166,Z7406,Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4932,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1753,Z5508,Z1753,Z1753⟩,⟨(R u48 Z2457 48),(R (R Z6730 u6 6) u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3430,Z7734,Z3430,Z3430⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5021,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1956,Z5815,Z1956,Z1956⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z6931 u6 6) u70 70),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28865 ok28865)
