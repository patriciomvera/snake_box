import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s35376 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 12819226767) (lf 9150539919346505515054) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 1157552658723962918) (lf 5302181903) (lf 5302181903)) (node (lf 111225898279994892218925104) (lf 129753378816036) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 783713206245908614) (lf 9372026932528314974224) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669491) (lf 9298086856935755857978) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384979) (lf 6567671468958578475016) (lf 14564384979) (lf 14564384979)) (node (lf 9372063017957162926262) (lf 9076599809669085937690) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 102815008776339) (lf 9298140883638609985564) (lf 102815008776339) (lf 102815008776339)) (node (lf 12684992669) (lf 9372026971011221946454) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 9002956938666584981512) (lf 6241755165) (lf 6241755165)) (node (lf 140204310257855) (lf 7453376416366379712562) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 819750800968704134) (lf 7379535391378320605224) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127008023044231) (lf 1157533965415399438) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642281) (lf 91268994875406) (lf 66528037642281) (lf 66528037642281)) (lf 3506473))) (node (node (node (lf 1677860873) (lf 3211639) (lf 1677860873) (lf 1677860873)) (node (lf 16174686381) (lf 8855256909476329340980) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 1157559256599134258) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 129754318340146) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6493974569610265067656) (lf 6346391615862070296604) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825541145) (lf 9372080998813587701818) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 9076437670186895654920) (lf 5973385241) (lf 5973385241)) (node (lf 9445854496202495295672) (lf 9003074042152501477402) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8117414157133615939724) (lf 6863008537417445982238) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 1319041) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 90169349013516) (lf 6376054815) (lf 6376054815)) (node (lf 3252619) (lf 9076707920249398837318) (lf 3252619) (lf 3252619))) (node (node (lf 128104447402149) (lf 9298086847040151207976) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 11141390374) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621465800) (lf 9002704740385986658318) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375425))) (node (node (node (lf 900812294652502150) (lf 3375485) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 133603213631667) (lf 8043618185729653817398) (lf 133603213631667) (lf 133603213631667)) (node (lf 185823237144659) (lf 1157554860163170378) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135043461982863572) (lf 127557442535506) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429905049) (lf 8043537106642709839900) (lf 14429905049) (lf 14429905049)) (node (lf 34638576115739) (lf 9371900864724097204300) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626206978075) (lf 7305604282303086018568) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140467) (lf 9224173767756588924964) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8191210140627843104910) (lf 8043681222930297585694) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 1044923633363648520) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 9076491715581447454732) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 9224434997425697816650) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034107016) (lf 7896134299634698403884) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1486246157188972619) (lf 17248993398) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 68726792233005) (lf 8560090969007209201678) (lf 68726792233005) (lf 68726792233005)) (lf 3539273))) (node (node (node (lf 918828892453732493) (lf 7895918111459421437968) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915996995749) (lf 9150566945342316298294) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327403610195) (lf 1126027460996972648) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775538359) (lf 7305649328194964455450) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10330573028833030774792) (lf 7527109337371195686940) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124085) (lf 9150666037728258162766) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 7453232278088559411208) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 8707908128071660404772) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11544101029) (lf 9298275992726942973982) (lf 11544101029) (lf 11544101029)) (node (lf 1736904) (lf 909804099200434188) (lf 1736904) (lf 1736904)) (node (lf 1777825) (lf 9224173754562449391628) (lf 1777825) (lf 1777825)) (lf 3359007)) (node (node (lf 11611185293) (lf 9371765740242601426990) (lf 11611185293) (lf 11611185293)) (node (lf 13758980237) (lf 1157562553523453978) (lf 13758980237) (lf 13758980237)) (node (lf 7584178223) (lf 91269800181786) (lf 7584178223) (lf 7584178223)) (lf 3391835)))) (node (node (node (node (lf 303117) (lf 3211631) (lf 303117) (lf 303117)) (node (lf 3288719377) (lf 9150548926545760272430) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 1157559255793827878) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011328954544) (lf 97867675353126) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927837191354310790) (lf 5829873772398985314328) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802505322675) (lf 9150548933142830039098) (lf 135802505322675) (lf 135802505322675)) (node (lf 14967038163) (lf 8559919828922833928200) (lf 14967038163) (lf 14967038163)) (node (lf 113643749955258445950943288) (lf 8707755000186771390490) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981871590655615122) (lf 9372080982320913285148) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228341791) (lf 9150666044325327929434) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 9224416946743304585224) (lf 16980353243) (lf 16980353243)) (node (lf 1153061708849987774) (lf 7748542335944778924082) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1035927981531652230) (lf 9150422822457658785832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575462789254) (lf 1157540562485264398) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621361844068098088) (lf 115458251046926) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457325))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 8043618184630142189620) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 1157536168196784198) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 115462009143366) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269907) (lf 6862900449926877265948) (lf 1269907) (lf 1269907)) (node (lf 12416639145) (lf 9298086864632337252424) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 91268592222216) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 7453232293481722200100) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915343) (lf 9371765731446508404766) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 137449759055994) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 111060070252556) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 9076743949046417866822) (lf 3416479) (lf 3416479))) (node (node (lf 128105521160359) (lf 9371909852132142661672) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027399305) (lf 13288874054) (lf 14027399305) (lf 14027399305)) (node (lf 1117024664621220008) (lf 6567779558648170446862) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3506497))) (node (node (node (lf 24740957921293) (lf 3473789) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089971177462849682) (lf 9150485880549023481910) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 133605092925651) (lf 1157560357721391178) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982617780) (lf 137453047332946) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14429708423) (lf 6862972507520915324956) (lf 14429708423) (lf 14429708423)) (node (lf 12685107355) (lf 9298276018015710412876) (lf 12685107355) (lf 12685107355)) (node (lf 50033349713947) (lf 9076491713382424199176) (lf 50033349713947) (lf 50033349713947)) (node (lf 138005018534075) (lf 8707755005684329529380) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 270361) (lf 8043708244528061857822) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 1157559253780561928) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 7748371178268217606156) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408153)) (node (node (lf 1425580) (lf 9372080991117006307372) (lf 1425580) (lf 1425580)) (node (lf 13826097355) (lf 1157516374034399258) (lf 13826097355) (lf 13826097355)) (node (lf 13429788191944845393964) (lf 9076689875064563744782) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3293515))) (node (node (node (lf 25840603766799) (lf 8855220860888101011472) (lf 25840603766799) (lf 25840603766799)) (node (lf 846777897163571364) (lf 9298239977124063477814) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564368595) (lf 1157560360003092588) (lf 14564368595) (lf 14564368595)) (node (lf 136905775440087) (lf 9076536759274302636058) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 972878685320454280) (lf 8855274910680699322396) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094074909) (lf 9372062995410194464846) (lf 4094074909) (lf 4094074909)) (node (lf 8191345281055680184474) (lf 9224119709167897591816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 9076861023945032040484) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 30239724216359) (lf 8043564134837543878696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762757857351) (lf 1157554856002420748) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2900074) (lf 7748542315054057996300) (lf 2900074) (lf 2900074)) (lf 3178789)) (node (node (lf 15906218125) (lf 9371783754641110941742) (lf 15906218125) (lf 15906218125)) (node (lf 14027432077) (lf 1157540563961659428) (lf 14027432077) (lf 14027432077)) (node (lf 8523702351) (lf 115459056353306) (lf 8523702351) (lf 8523702351)) (lf 3440993)))) (node (node (node (node (lf 13355786375) (lf 3408241) (lf 13355786375) (lf 13355786375)) (node (lf 7583703081) (lf 9371927869829187059758) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728646) (lf 1157562554328760358) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16443662547) (lf 127554489745446) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 8043492068447412797464) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819292327) (lf 9150566947541339553850) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068487) (lf 9224002615577585745928) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554793) (lf 9224281848650087874586) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 8043555122140730982430) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 9372063002007264231514) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 78074720927756) (lf 14832803997) (lf 14832803997)) (node (lf 1056889) (lf 9224281861844227407922) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241161) (lf 7896107275837910876200) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 1157554856136638478) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 135249460641806) (lf 132506789404873) (lf 132506789404873)) (lf 3277107))) (node (node (node (lf 110512261111943) (lf 3506553) (lf 110512261111943) (lf 110512261111943)) (node (lf 168229171806259) (lf 9150512901047276126260) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432137) (lf 1157559257941311558) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 135253218738246) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14161240211) (lf 7822131141761518780444) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 9371909869724328706120) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 115457848393736) (lf 14564368585) (lf 14564368585)) (node (lf 69827243630683) (lf 9076545771971115532324) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 86441664369572614550798350) (lf 7822257243650597011486) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499769) (lf 17248092168) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 134149814779916) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 9076897071433748742214) (lf 3547567) (lf 3547567))) (node (node (lf 101716168319113) (lf 9298239969427482083368) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 14094180434) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007723) (lf 8560027918612425900046) (lf 1007723) (lf 1007723)) (lf 3211591))) (node (node (node (lf 5167620109) (lf 3383707) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864371) (lf 8043708257722201391158) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361377491) (lf 1157554860700041298) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 137454523727976) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963857191877623942) (lf 8043591149838238384156) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 12819325083) (lf 8855401038958056620110) (lf 12819325083) (lf 12819325083)) (node (lf 121510733439179) (lf 7305649318299359805448) (lf 121510733439179) (lf 121510733439179)) (node (lf 1135045111048782010) (lf 8560199067492894195748) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1319065) (lf 8043735266125826129950) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 1157562552315494408) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 9224110704167666089996) (lf 2105567) (lf 2105567)) (lf 3522841)) (node (node (lf 59926403915789) (lf 9297969756748374245422) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 945844442769276954) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 9076707889463073259534) (lf 139104127393965) (lf 139104127393965)) (lf 3195219))) (node (node (node (lf 1216014783430656015) (lf 7600959357463881646096) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1098981675319574692) (lf 9372080996614564446262) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443449557) (lf 1157560360539963508) (lf 16443449557) (lf 16443449557)) (node (lf 135805995245751) (lf 7748380193164053757978) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50031738724379) (lf 8043681221830785957916) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 9372062998708729348180) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956382669815962) (lf 9224173752363426136072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 7748542329347709157414) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 161631833538599) (lf 9371729708147047514152) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167328839) (lf 10805690382) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638257863) (lf 9076743917160580661260) (lf 15638257863) (lf 15638257863)) (lf 3211559)) (node (node (lf 3288719399) (lf 9371846805035894243374) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 1125990077601628196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648386740367212590) (lf 135250265948186) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3539297)))) (node (node (node (node (lf 1368199) (lf 3506545) (lf 1368199) (lf 1368199)) (node (lf 11879702673) (lf 9298276001523035996206) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378695822) (lf 1044932980890206258) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16577880243) (lf 108863597101106) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072136) (lf 9371864807339775852568) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 9298239979323086733370) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 6567680476157833232392) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238745) (lf 8707908122574102265882) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663781805736280076) (lf 8855220868584682405918) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 9372081028500401651824) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 7748272099076415275020) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 7748542346939895201862) (lf 2105593) (lf 2105593))) (node (node (lf 89464347826477860678565896) (lf 7896134297435675148328) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027399367) (lf 1157562552718147598) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 7305604285601620901902) (lf 136905372803273) (lf 136905372803273)) (lf 3424565))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816485367955) (lf 9298239976024551850036) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027399313) (lf 945866983227408458) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 129755928952906) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429659283) (lf 9150296715071022415900) (lf 14429659283) (lf 14429659283)) (node (lf 16711622809) (lf 9372026963314640552008) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 135249057988616) (lf 14564270233) (lf 14564270233)) (node (lf 13946306041455445885018) (lf 7748434241857140441124) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 14966579355) (lf 9150422816960100646942) (lf 14966579355) (lf 14966579355)) (node (lf 96718788214909369626001440) (lf 909815644542287880) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 7305604284502109274124) (lf 17114587295) (lf 17114587295)) (node (lf 3293455) (lf 9224317903835385970762) (lf 3293455) (lf 3293455))) (node (node (lf 8560118009301034123428) (lf 9372080988917983051816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12175328519692063703115) (lf 15839010924) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 68727060930667) (lf 9224110705267177717774) (lf 68727060930667) (lf 68727060930667)) (lf 3342663))) (node (node (node (lf 112711552966797) (lf 6862891436130552741904) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950966136882) (lf 9371900852629469298742) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1089988771796639890) (lf 1157562557281550418) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1684412239320891446) (lf 137455329034356) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963870386419810438) (lf 8043600157037493141532) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 16845856947) (lf 8855419053356566134862) (lf 16845856947) (lf 16845856947)) (node (lf 138003676356819) (lf 8707601867903835865096) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732019293) (lf 8560235096289913225252) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3557138469) (lf 9298140884738121613342) (lf 3557138469) (lf 3557138469)) (node (lf 9445588753034933305504) (lf 17248124940) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 9224119711366920847372) (lf 2105565) (lf 2105565)) (lf 3391773)) (node (node (lf 11879686309) (lf 7896026214343152943150) (lf 11879686309) (lf 11879686309)) (node (lf 14027432139) (lf 1098966830100152346) (lf 14027432139) (lf 14027432139)) (node (lf 138554371571884) (lf 8707908115977032499214) (lf 138554371571884) (lf 138554371571884)) (lf 3342675))) (node (node (node (lf 113811198713999) (lf 8855364976076177129488) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633258023) (lf 9371864826031473524794) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907539) (lf 5239505895649074839560) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372063017957968363734) (lf 7748434236359582302234) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1270064576834289691) (lf 8043735265026314502172) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091067) (lf 9298140915524447191126) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 8707773004689676255240) (lf 6241869853) (lf 6241869853)) (node (lf 8523800671) (lf 9002956955159259398182) (lf 8523800671) (lf 8523800671))) (node (node (lf 127005875314855) (lf 8043600163634562908200) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 747686058359308302) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 9076861010750892507148) (lf 15503777959) (lf 15503777959)) (lf 3326247)) (node (node (lf 11879702695) (lf 8855364992568851546158) (lf 11879702695) (lf 11879702695)) (node (lf 43435743043599) (lf 1157536166049300518) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194665) (lf 108862657576996) (lf 7584194665) (lf 7584194665)) (lf 3260771))))) (node (node (node (node (node (lf 1196166) (lf 3342697) (lf 1196166) (lf 1196166)) (node (lf 105015105872015) (lf 9298113871936450363438) (lf 105015105872015) (lf 105015105872015)) (node (lf 6375989263) (lf 1062940782329954342) (lf 6375989263) (lf 6375989263)) (node (lf 1153054011597586640) (lf 134151425392676) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 927828394321764486) (lf 9298275985030361579536) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416639143) (lf 9371873833230728282170) (lf 12416639143) (lf 12416639143)) (node (lf 135804250415303) (lf 7305541231908302716936) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 9224173762259030786074) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 120409073901723) (lf 9371927859933582409756) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091053) (lf 9298276023513268551766) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 9224317867551502254088) (lf 8389369885) (lf 8389369885)) (node (lf 1153061709118619870) (lf 7748524321546269409330) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1035927981531660455) (lf 7600896320263237877800) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1035945575865450695) (lf 909815644944941070) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129453998121) (lf 97866064740366) (lf 62129453998121) (lf 62129453998121)) (lf 3522857))) (node (node (node (lf 2751602697) (lf 3252619) (lf 2751602697) (lf 2751602697)) (node (lf 11879653521) (lf 9150404814656219037748) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 1157560356110778418) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 135251876560946) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 6420178592157042720796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 9371864833728054919240) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 9224011622776840503304) (lf 8120901705) (lf 8120901705)) (node (lf 2056315) (lf 9224480007033692536858) (lf 2056315) (lf 2056315))) (node (node (lf 990895282853224588) (lf 8043600158137004769310) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292319) (lf 141303082745889) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 91268860657676) (lf 6375989279) (lf 6375989279)) (node (lf 3285391) (lf 9224281872839343685702) (lf 3285391) (lf 3285391))) (node (node (lf 97318121824393) (lf 9371873823335123632168) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125705) (lf 17248337958) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664621465768) (lf 9076491716680959082510) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3408193))) (node (node (node (lf 900812294652559497) (lf 3391869) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 133603213598867) (lf 9297996782744185028662) (lf 133603213598867) (lf 133603213598867)) (node (lf 185823505580115) (lf 1098989370558283850) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982863540) (lf 129756465823826) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12282224787) (lf 6862963500321660567580) (lf 12282224787) (lf 12282224787)) (node (lf 67623924949019) (lf 9371909871923351961676) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905947) (lf 7748326140072920563720) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067229371) (lf 7453376408669798318116) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1318945) (lf 8043699237328807100446) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 1157552656710696968) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 6125057699778824273932) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 9224480033421971603530) (lf 3490065) (lf 3490065))) (node (node (lf 12550791341) (lf 9372026947921477763116) (lf 12550791341) (lf 12550791341)) (node (lf 120410416455883) (lf 16778535034) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314408012) (lf 8707664921597154050062) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3195211))) (node (node (node (lf 112161730035853) (lf 8043492064049366286352) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702322573477) (lf 9298140897932261146678) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327672045651) (lf 1157562558757945448) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204444672231) (lf 7453223280784909303834) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12416393353) (lf 7600896313666168111132) (lf 12416393353) (lf 12416393353)) (node (lf 4094124077) (lf 9298239990318203011150) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855771) (lf 8560036922513145774088) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419772) (lf 9003056033251550101540) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12080971941) (lf 7379481348182792060968) (lf 12080971941) (lf 12080971941)) (node (lf 1736908) (lf 1157536164304470028) (lf 1736908) (lf 1736908)) (node (lf 2105553) (lf 7453376395475658784780) (lf 2105553) (lf 2105553)) (lf 3408159)) (node (node (lf 15906218149) (lf 7600896323561772761134) (lf 15906218149) (lf 15906218149)) (node (lf 130306960629963) (lf 1157516374705487908) (lf 130306960629963) (lf 130306960629963)) (node (lf 8523751503) (lf 97866870046746) (lf 8523751503) (lf 8523751503)) (lf 3318163)))) (node (node (node (node (lf 9597689991) (lf 3244399) (lf 9597689991) (lf 9597689991)) (node (lf 3288702993) (lf 9371909855430677545006) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 1107976778603741222) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818463007429755056) (lf 108862791794726) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1187857) (lf 6862891440528599253016) (lf 1187857) (lf 1187857)) (node (lf 12282388647) (lf 9298122885732774887482) (lf 12282388647) (lf 12282388647)) (node (lf 135804116164807) (lf 8707493781512778776584) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 9002902905366661087258) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983952629915) (lf 6862945487022662680606) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 9298239996915272777818) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 9076861008551869251592) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 8560199075189475590194) (lf 2105473) (lf 2105473))) (node (node (lf 1384489) (lf 9297996775047603634216) (lf 1384489) (lf 1384489)) (node (lf 1035945575865442438) (lf 1044923633766301710) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1621357445551554600) (lf 127552879132686) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162419))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 9150485879449511854132) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 1157540566243360838) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 127556637229126) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1466515) (lf 7379409283991684235292) (lf 1466515) (lf 1466515)) (node (lf 12416639129) (lf 9371873840927309676616) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 97865662087176) (lf 14564384969) (lf 14564384969)) (node (lf 68727732002907) (lf 7748380198661611896868) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 52231030431771) (lf 7379535385880762466334) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 1157502079175065608) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 115458116829196) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 9224317901636362715206) (lf 3449251) (lf 3449251))) (node (node (lf 128104447402121) (lf 8855419032465845207080) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638143177) (lf 17248600134) (lf 15638143177) (lf 15638143177)) (node (lf 893035) (lf 7305649321597894688782) (lf 893035) (lf 893035)) (lf 3522881))) (node (node (node (lf 42333143965709) (lf 3506557) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376486105234) (lf 9371846809433940754486) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 118211795902611) (lf 1157562556744679498) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 129757942218856) (lf 2023543) (lf 2023543))) (node (node (lf 14429905055) (lf 8043564128240474112028) (lf 14429905055) (lf 14429905055)) (node (lf 16845873339) (lf 9372062994310682837068) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694811) (lf 9224065665972369047560) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663513306) (lf 9076689887159191650340) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 270353) (lf 8855364983772758523934) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 1107974028146950152) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 8707601870102859120652) (lf 1827037) (lf 1827037)) (lf 3424537)) (node (node (lf 1523884) (lf 7600869301964008489006) (lf 1523884) (lf 1523884)) (node (lf 14631403723) (lf 1157522971104264218) (lf 14631403723) (lf 14631403723)) (node (lf 139104396091597) (lf 9224263827654508593166) (lf 139104396091597) (lf 139104396091597)) (lf 3342667))) (node (node (node (lf 43432789811215) (lf 9371729694952907980816) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424759972) (lf 9372026953419035902006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771155) (lf 1126029660020228204) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775440055) (lf 9224110711864247484442) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 9372081009808703979598) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 7453286321284087955464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 9224434976534976888868) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1324087980348211239) (lf 8855220874082240544808) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 1157559254048997388) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990887) (lf 8560199054298754662412) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 130304007577765) (lf 7600959373956556062766) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906611405) (lf 1157554857613033508) (lf 15906611405) (lf 15906611405)) (node (lf 8523702319) (lf 127553684439066) (lf 8523702319) (lf 8523702319)) (lf 3473761)))) (node (node (node (node (lf 1171591) (lf 3441009) (lf 1171591) (lf 1171591)) (node (lf 7583703057) (lf 9150666020136072118318) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 1157533967831318578) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 129753513033766) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 7600842268271616311320) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802505322663) (lf 9298140900131284402234) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038151) (lf 78074452492296) (lf 14967038151) (lf 14967038151)) (node (lf 136905775554777) (lf 8707809043382299934746) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 33537051025421) (lf 6862972508620426952734) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 9372081016405773746266) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 5682236762817187397644) (lf 16980353229) (lf 16980353229)) (node (lf 1056881) (lf 9224317890641246437426) (lf 1056881) (lf 1056881))) (node (node (lf 57727112224777) (lf 8855337967672552390696) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 1157559254183215118) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 137448483930126) (lf 132506789404841) (lf 132506789404841)) (lf 3309875))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816619602099) (lf 9298122882434240004148) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948557) (lf 1157560357452955718) (lf 16174948557) (lf 16174948557)) (node (lf 136905641320661) (lf 137452242026566) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161436819) (lf 7895918118056491204636) (lf 14161436819) (lf 14161436819)) (node (lf 16711622837) (lf 8855419050058031251528) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 127552476479496) (lf 16711885013) (lf 16711885013)) (node (lf 69827243630651) (lf 9224119724561060380708) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10551960982613844549646) (lf 7896044219945569435678) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 499761) (lf 747686057956655112) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 135249326424076) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 8707809069770579001418) (lf 3383707) (lf 3383707))) (node (node (lf 128105521160357) (lf 9372026945722454507560) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 17248698450) (lf 1663051) (lf 1663051)) (node (lf 876619) (lf 8707601871202370748430) (lf 876619) (lf 876619)) (lf 3227975))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661834789) (lf 8855364996966898057270) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361344659) (lf 1157559258746617938) (lf 133605361344659) (lf 133605361344659)) (node (lf 69826975031351) (lf 134156257230956) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419859602) (lf 8855247889082935050268) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 16845889723) (lf 9150548944137946316878) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139091) (lf 7453223270889304653832) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052310303523002) (lf 8707773020082839044132) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1319057) (lf 8043744273325080887326) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 1157503178955145228) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 7453232280287582666764) (lf 1826977) (lf 1826977)) (lf 3277083)) (node (node (lf 11068316686594672459788) (lf 9371756733043346669614) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493458444) (lf 1157540563290570778) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 138554573168844) (lf 9224281842053018107918) (lf 138554573168844) (lf 138554573168844)) (lf 3227987))) (node (node (node (lf 1216014783430770703) (lf 8043681215233716191248) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1098981675520925860) (lf 8043681238323460374586) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443482325) (lf 1157562559563251828) (lf 16443482325) (lf 16443482325)) (node (lf 140204310323415) (lf 9076545766473557393434) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 50031738740763) (lf 8043699236229295472668) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 9372081013107238862932) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 7453376393276635529224) (lf 6241869909) (lf 6241869909)) (node (lf 9445872510601273245884) (lf 8707773021182350671910) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100617059377319) (lf 7600869298665473605672) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 17248141326) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 9076842996352382992396) (lf 15638257831) (lf 15638257831)) (lf 3227943)) (node (node (lf 4228243495) (lf 9371864819434403758126) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 1157562554194542628) (lf 1695823) (lf 1695823)) (node (lf 1648379043382935598) (lf 137449289236506) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3162467)))) (node (node (node (node (lf 1630343) (lf 3539313) (lf 1630343) (lf 1630343)) (node (lf 16174686383) (lf 9372062977818008420398) (lf 16174686383) (lf 16174686383)) (node (lf 999912930287337614) (lf 1157552659529269298) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 111062620389426) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 9372026936926361485336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9372026955618059157562) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 7305550239107557474312) (lf 5973401625) (lf 5973401625)) (node (lf 136905641238713) (lf 9003056027753991962650) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164998020239958028) (lf 9371729702649489375262) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325103) (lf 9372081032898448162936) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 8707502790911056789516) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 8560199086184591867974) (lf 2105585) (lf 2105585))) (node (node (lf 97318121824421) (lf 8043708250025619996712) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 10805788698) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803241) (lf 7748326143371455447054) (lf 136905372803241) (lf 136905372803241)) (lf 3359031))) (node (node (node (lf 756688309946753158) (lf 3244411) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 133603213615283) (lf 9372026952319524274228) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728595) (lf 1157540566511796298) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 134153975529546) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429708441) (lf 9297870667660967264284) (lf 14429708441) (lf 14429708441)) (node (lf 1531963) (lf 9372062992111659581512) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 137448081276936) (lf 16711884953) (lf 16711884953)) (node (lf 13946306041455445884986) (lf 8560090981101837107236) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 122608365592731) (lf 9297996769550045495326) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564861) (lf 1157536164036034568) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 7748326142271943819276) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 9076843030437243453514) (lf 3375377) (lf 3375377))) (node (node (lf 8560081976655523119240) (lf 9371765739143089799212) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1486237360290627659) (lf 17248911468) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930637) (lf 7453232281387094294542) (lf 68727060930637) (lf 68727060930637)) (lf 3424585))) (node (node (node (lf 94568470151309) (lf 8043483056850111528976) (lf 94568470151309) (lf 94568470151309)) (node (lf 11363716799950966136868) (lf 8855401025763917086774) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970819895442) (lf 1157554862176436328) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1684415537855774774) (lf 137455463252086) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1261038684137005064) (lf 9150404801462079504412) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 138001260109979) (lf 9150566958536455831630) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356811) (lf 9002749773083725561864) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732019261) (lf 8707809048879858073636) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1315079681447624741) (lf 9371927861033094037534) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14295867593) (lf 1157509776025010188) (lf 14295867593) (lf 14295867593)) (node (lf 1810593) (lf 7748434228663000907788) (lf 1810593) (lf 1810593)) (lf 3440925)) (node (node (lf 11879686285) (lf 8855256906177794457646) (lf 11879686285) (lf 11879686285)) (node (lf 130306155323595) (lf 1157559254988521498) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399170220) (lf 9224416950041839468558) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3391829))) (node (node (node (lf 96217938911367) (lf 9150512881256066826256) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437512784544570728486) (lf 7896134307331279798330) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426781003847) (lf 76974940848136) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 8560090975604278968346) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 102814874558611) (lf 8855392004271011168284) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058221) (lf 9371927891819419615318) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 9076707886164538376200) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 9076743931454231822374) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 127004935774343) (lf 8855256902879259574312) (lf 127004935774343) (lf 127004935774343)) (node (lf 127007083520135) (lf 1157516373229092878) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108013067185733798) (lf 9224434963340837355532) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3408169)) (node (node (lf 11879702671) (lf 9150512897748741242926) (lf 11879702671) (lf 11879702671)) (node (lf 5302214671) (lf 945847192018108454) (lf 5302214671) (lf 5302214671)) (node (lf 7584194641) (lf 111061680865316) (lf 7584194641) (lf 7584194641)) (lf 3309923))))) (node (node (node (node (node (lf 106505) (lf 3178861) (lf 106505) (lf 106505)) (node (lf 855780697969049742) (lf 9371900848231422787630) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300615) (lf 1157554857747251238) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011597586608) (lf 135250937036836) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 927837190414786694) (lf 9372062961325334003728) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135802102669479) (lf 8043735281518988918842) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384967) (lf 7453115184498247565320) (lf 14564384967) (lf 14564384967)) (node (lf 2039929) (lf 7453376403172240179226) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 9150666010240467468316) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091037) (lf 9372062999808240975958) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 9003056017858387312648) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 9076689894855773044786) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035923583082487942) (lf 8043618178033072422952) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 963883583378350214) (lf 1157536164438687758) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66527500509225) (lf 108861181181966) (lf 66527500509225) (lf 66527500509225)) (lf 3375405))) (node (node (node (lf 22541666230281) (lf 3277175) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686377) (lf 9297978767246163886132) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 1157562555134066738) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 137450899849266) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850312) (lf 6641539521041959993372) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 8855365006862502707272) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 84671522357256) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979499) (lf 6567788577942053109796) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1302559) (lf 8855256897381701435422) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 134151224172660) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 97865930522636) (lf 8523603999) (lf 8523603999)) (node (lf 3318163) (lf 8707809067571555745862) (lf 3318163) (lf 3318163))) (node (node (lf 128104984289447) (lf 8855401018067335692328) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 11946696754) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110232232) (lf 9224065669270903930894) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440961))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 837769598330101906) (lf 8043681236124437119030) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 185823505596499) (lf 1157559258209747018) (lf 185823505596499) (lf 185823505596499)) (node (lf 1117027414004367540) (lf 134154512400466) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14429708435) (lf 8043555121041219354652) (lf 14429708435) (lf 14429708435)) (node (lf 12685107379) (lf 9150666036628746534988) (lf 12685107379) (lf 12685107379)) (node (lf 67626341195803) (lf 8707556831907562078216) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067032763) (lf 7748524313849688014884) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270367) (lf 9371864810638310735902) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 1157554855733985288) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 7305649320498383061004) (lf 729121) (lf 729121)) (node (lf 3522833) (lf 9224416987425234813010) (lf 3522833) (lf 3522833))) (node (node (lf 12483674284) (lf 9298276000423524368428) (lf 12483674284) (lf 12483674284)) (node (lf 119860593524939) (lf 17249026170) (lf 119860593524939) (lf 119860593524939)) (node (lf 13429788193594314407980) (lf 8560181040999756775438) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244363))) (node (node (node (lf 918828892453732493) (lf 7379481334988652527632) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702591025317) (lf 9371927874227233570870) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230546) (lf 1157559260491448428) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672215) (lf 7748371185964799000602) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14563877001) (lf 7822257242551085383708) (lf 14563877001) (lf 14563877001)) (node (lf 4094124061) (lf 9372026966613175435342) (lf 4094124061) (lf 4094124061)) (node (lf 138003407790235) (lf 8707610875103090622472) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 9076843009546522525732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12081004709) (lf 7600842277067709333544) (lf 12081004709) (lf 12081004709)) (node (lf 1630279) (lf 1157540562351046668) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 7748524300655548481548) (lf 1712289) (lf 1712289)) (lf 3490079)) (node (node (lf 12684992653) (lf 8043618181331607306286) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871693) (lf 891802896977936420) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523751471) (lf 108861986488346) (lf 8523751471) (lf 8523751471)) (lf 3375457)))) (node (node (node (node (lf 1122439) (lf 3260783) (lf 1122439) (lf 1122439)) (node (lf 7583703085) (lf 8855419035764380090414) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 1157560355305472038) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 111061815083046) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 8043483061248158040088) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 9371909862027747311674) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134471) (lf 9002641686692668473352) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955258445145505848) (lf 9076689881661633511450) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981886983818403986) (lf 8043537107742221467678) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228309039) (lf 9372026973210245202010) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 9224434961141814099976) (lf 14832804045) (lf 14832804045)) (node (lf 1056895) (lf 8707773027779420438578) (lf 1056895) (lf 1056895))) (node (node (lf 22542605918217) (lf 9371783751342576058408) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1157552657113350158) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 129751902421006) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195187))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 168228903354419) (lf 9371864822732938641460) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948559) (lf 1157552660871446598) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768852) (lf 129755660517446) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1728659) (lf 7526983236581629083676) (lf 1728659) (lf 1728659)) (node (lf 16711622839) (lf 8855401035659521736776) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 108860778528776) (lf 16711885015) (lf 16711885015)) (node (lf 68727732002875) (lf 8560036937906308562980) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 10551960966121102983182) (lf 7527109338470707314718) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 516153) (lf 725157614459142152) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 127552744914956) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 9076861042636729712710) (lf 3482023) (lf 3482023))) (node (node (lf 97318121808009) (lf 9298140890235679752232) (lf 97318121808009) (lf 97318121808009)) (node (lf 14564270217) (lf 13557309514) (lf 14564270217) (lf 14564270217)) (node (lf 8255283307) (lf 7453223274187839537166) (lf 8255283307) (lf 8255283307)) (lf 3547567))) (node (node (node (lf 42334217707533) (lf 3539325) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089973376620322962) (lf 9371864823832450269238) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 133605361361107) (lf 1044950573076250706) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511255) (lf 134155988795496) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429905031) (lf 8855220867485170778140) (lf 14429905031) (lf 14429905031)) (node (lf 138001394393243) (lf 9372081008709192351820) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072629275) (lf 6125057697579801018376) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052860663513274) (lf 9224263839749136498724) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1319071) (lf 9150512888952648220702) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 1157560353292206088) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 9002749775282748817420) (lf 1827033) (lf 1827033)) (lf 3473689)) (node (node (lf 1523886) (lf 7822230230848925761582) (lf 1523886) (lf 1523886)) (node (lf 14631420107) (lf 1157533966220705818) (lf 14631420107) (lf 14631420107)) (node (lf 139104396091565) (lf 7748542316153569624078) (lf 139104396091565) (lf 139104396091565)) (lf 3391821))) (node (node (node (lf 43433863553039) (lf 9371765723749927010320) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925874) (lf 9298276005921082507318) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832804051) (lf 1157562559026380908) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 6567788572444494970906) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 32437673631771) (lf 9297996768450533867548) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 9298239993616737894484) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 7748434226463977652232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131196) (lf 9224480012531250675748) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 161631296618535) (lf 9150368779262130241576) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630408775) (lf 1125988426924900364) (lf 179225630408775) (lf 179225630408775)) (node (lf 1982694) (lf 9076707888363561631756) (lf 1982694) (lf 1982694)) (lf 3260709)) (node (node (lf 8707709976289488437388) (lf 8855337970971087274030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832738445) (lf 1157559255659610148) (lf 14832738445) (lf 14832738445)) (node (lf 8523472943) (lf 129752707727386) (lf 8523472943) (lf 8523472943)) (lf 3490145)))) (node (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 11879702701) (lf 9298239972726016966702) (lf 11879702701) (lf 11879702701)) (node (lf 936862535504150670) (lf 1157536166854606898) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846348531) (lf 134151559610406) (lf 16846348531) (lf 16846348531))) (node (node (lf 82208726765350394861289480) (lf 9371765728147973521432) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16577388711) (lf 9371927876426256826426) (lf 16577388711) (lf 16577388711)) (node (lf 16577650887) (lf 5682236760618164142088) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 9002956948562189631514) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51129237069837) (lf 7379481342685233922078) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 9298276037806919712880) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 6051171644292049518604) (lf 14832738461) (lf 14832738461)) (node (lf 2105599) (lf 8707908135768241799218) (lf 2105599) (lf 2105599))) (node (node (lf 57727649128457) (lf 9371846801737359360040) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 1107974028549603342) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915977) (lf 6051225688587089690638) (lf 136904835915977) (lf 136904835915977)) (lf 3326259))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617462112403) (lf 8855419039062914973748) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432081) (lf 1126008769299300422) (lf 14027432081) (lf 14027432081)) (node (lf 136905641320629) (lf 115462277578826) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671562899) (lf 8043492070646436053020) (lf 10671562899) (lf 10671562899)) (node (lf 12416524441) (lf 9371927884122838220872) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 129751499767816) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 7305712384087305895972) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10671579279) (lf 8043618172535514284062) (lf 10671579279) (lf 10671579279)) (node (lf 466993) (lf 1157516372826439688) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 137448349712396) (lf 17114587343) (lf 17114587343)) (node (lf 3211535) (lf 9002956974950468698186) (lf 3211535) (lf 3211535))) (node (node (lf 128104447385737) (lf 9298275998224501112872) (lf 128104447385737) (lf 128104447385737)) (node (lf 50033081294923) (lf 15570575464) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266891) (lf 9002749776382260445198) (lf 8255266891) (lf 8255266891)) (lf 3260743))) (node (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412517) (lf 9150512902146787754038) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954121427) (lf 1157560358258262098) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1684415537923154006) (lf 135255768875116) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 963870386017157254) (lf 6863008536317934354460) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 138001528610971) (lf 9298122896727891165262) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139083) (lf 7748371176069194350600) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 9076707901557701165092) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 8855419026968287068190) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 9395511308) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 8560036924712169029644) (lf 1810649) (lf 1810649)) (lf 3293467)) (node (node (lf 11068532865974057410572) (lf 7379517380278345973806) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114947084) (lf 1157552657918656538) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554573168812) (lf 9076743918260092289038) (lf 138554573168812) (lf 138554573168812)) (lf 3277139))) (node (node (node (lf 113809185431687) (lf 9371864802941729341456) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 8855337977568157040698) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 1126035157578367094) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310323383) (lf 7305712378589747757082) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1270046982769180699) (lf 9371864809538799108124) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107373) (lf 8855419057754612645974) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 7748542312855034740744) (lf 6241869901) (lf 6241869901)) (node (lf 2089087) (lf 8560235097389424853030) (lf 2089087) (lf 2089087))) (node (node (lf 96218610196615) (lf 9150395800859894513704) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007486189767) (lf 1157509776159227918) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 9224416948942327840780) (lf 16577781959) (lf 16577781959)) (lf 3260711)) (node (node (lf 3154436111) (lf 7896134300734210031662) (lf 3154436111) (lf 3154436111)) (node (lf 44535523106831) (lf 1157522971909570598) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386739964330030) (lf 91270471270436) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3195235)))) (node (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 11879686313) (lf 9372080992216517935150) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1062947379399721010) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 115460666966066) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 9372080980121890029592) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 9298276008120105762874) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 7453124191697502322696) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812229816) (lf 9076843004048964386842) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 846764701413228684) (lf 6862999530218191224862) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325087) (lf 88520082333708) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 9076437672385918910476) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 8707773038774536716358) (lf 3187075) (lf 3187075))) (node (node (lf 101716168335525) (lf 8855364989270316662824) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012103) (lf 11007172644) (lf 15638012103) (lf 15638012103)) (node (lf 132506789159081) (lf 8559982882616152113166) (lf 132506789159081) (lf 132506789159081)) (lf 3522871))) (node (node (node (lf 900803498022609030) (lf 3277179) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 133602810945683) (lf 9372062981116543303732) (lf 133602810945683) (lf 133602810945683)) (node (lf 50033618231379) (lf 1044946175029739594) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 135253487173706) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282175623) (lf 9371657643955939688476) (lf 12282175623) (lf 12282175623)) (node (lf 33539064487963) (lf 9372081006510169096264) (lf 33539064487963) (lf 33539064487963)) (node (lf 9150562459341049888920) (lf 6051225685288554807304) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 13946297033705294348346) (lf 8707664933691781955620) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12819095695) (lf 9371783745845017919518) (lf 12819095695) (lf 12819095695)) (node (lf 1564857) (lf 945844441561317384) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 8559982881516640485388) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 9224416983027188301898) (lf 3408145) (lf 3408145))) (node (node (lf 8560118005452542083208) (lf 8043618180232095678508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1486246156383649867) (lf 17248977012) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 68727060930605) (lf 7748380186566983991310) (lf 68727060930605) (lf 68727060930605)) (lf 3457353))) (node (node (node (lf 112160656195725) (lf 6862900443329807499280) (lf 112160656195725) (lf 112160656195725)) (node (lf 101716973740197) (lf 9371909859828724056118) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089990970954113170) (lf 1157559260223012968) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672243) (lf 6125057707475405668378) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1261056277933719577) (lf 9371765730346996776988) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16845856923) (lf 9298140911126400680014) (lf 16845856923) (lf 16845856923)) (node (lf 122610245001371) (lf 9076536749378697986056) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727329366109) (lf 9076743930354720194596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99517413531813) (lf 9150666011339979096094) (lf 99517413531813) (lf 99517413531813)) (node (lf 14228750536) (lf 1157522970164740108) (lf 14228750536) (lf 14228750536)) (node (lf 1777873) (lf 8560090967907697573900) (lf 1777873) (lf 1777873)) (lf 3473693)) (node (node (lf 15906250925) (lf 9150404811357684154414) (lf 15906250925) (lf 15906250925)) (node (lf 14832738507) (lf 1107974029354909722) (lf 14832738507) (lf 14832738507)) (node (lf 8523751531) (lf 9224480000436622770190) (lf 8523751531) (lf 8523751531)) (lf 3539285))) (node (node (node (lf 113811198697607) (lf 9371873810140984098832) (lf 113811198697607) (lf 113811198697607)) (node (lf 101717107957927) (lf 8043708259921224646714) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856315822162) (lf 5682227753418909384712) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9372063017957968232630) (lf 8707664928194223816730) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 120407060603027) (lf 8855419025868775440412) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058205) (lf 9150666042126304673878) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 9224281838754483224584) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889951) (lf 9224317884044176670758) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 100617059360903) (lf 9150404808059149271080) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023109831) (lf 1157522970298957838) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 84671925010446) (lf 1908841) (lf 1908841)) (lf 3424553)) (node (node (lf 12819226791) (lf 9298086850338686091310) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 1157540564095877158) (lf 6375989319) (lf 6375989319)) (node (lf 7584194609) (lf 115459727441956) (lf 7584194609) (lf 7584194609)) (lf 3342691))))) (node (node (node (node (node (lf 303113) (lf 3244397) (lf 303113) (lf 303113)) (node (lf 3288719405) (lf 8855401021365870575662) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 1098969579348983846) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011597390000) (lf 137449960325156) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 927837191354318991) (lf 9372080975723843518480) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819292339) (lf 8043744288718243676218) (lf 12819292339) (lf 12819292339)) (node (lf 135804653068499) (lf 7748263089678137262088) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393833) (lf 7748524308352129875994) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 837756402579759250) (lf 9372026939125384740892) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341815) (lf 9372081014206750490710) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 9076842994153359736840) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118423230) (lf 9224263847445717893170) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1035927981128999046) (lf 8855274917277769089064) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1035941177416278150) (lf 945844441963970574) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1621361844068098120) (lf 111060204470286) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3391789))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686353) (lf 9371765743541136310324) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 909835987185123398) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 111063962566726) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252833928) (lf 6715326497336932417564) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 9150512912042392404040) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 90169080578056) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979483) (lf 7305658340891777351716) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870927) (lf 9150404802561591132190) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 141304022384673) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 108861046964236) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 9002956972751445442630) (lf 3350935) (lf 3350935))) (node (node (lf 101716168335497) (lf 9150548923247225389096) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638077641) (lf 17248436274) (lf 15638077641) (lf 15638077641)) (node (lf 1117020816129196200) (lf 6125057700878335901710) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3473729))) (node (node (node (lf 3020038157) (lf 3441021) (lf 3020038157) (lf 3020038157)) (node (lf 1089973376620331187) (lf 8855337975369133785142) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 120410953392339) (lf 1107996569813041226) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513849524) (lf 135254024044626) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14429905043) (lf 9297933718055750565916) (lf 14429905043) (lf 14429905043)) (node (lf 138001394393267) (lf 9372026965513663807564) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694859) (lf 9002704737087451774984) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578660539) (lf 8560181053094384680996) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270365) (lf 7896134291938117009438) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 1098966828892192776) (lf 1548465) (lf 1548465)) (node (lf 1056849) (lf 7453223273088327909388) (lf 1056849) (lf 1056849)) (node (lf 3375385) (lf 9224480037820018114642) (lf 3375385) (lf 3375385))) (node (node (lf 12483674284) (lf 9372062976718496792620) (lf 12483674284) (lf 12483674284)) (node (lf 119860593524939) (lf 1157515274522755098) (lf 119860593524939) (lf 119860593524939)) (node (lf 13429734148749316948012) (lf 8707754993589701623822) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3260747))) (node (node (node (lf 1171471) (lf 7600842263873569800208) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 9150666024534118629430) (lf 134702859460773) (lf 134702859460773)) (node (lf 1531287651155116117) (lf 1108015261510713452) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 140204444672183) (lf 8560027925209495666714) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119309428007049) (lf 8043618171436002656284) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107771) (lf 9298276019115222040654) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675210) (lf 9002758780282980319240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 9224416962136467374116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1368103) (lf 7895990182247599030312) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 1157552656979132428) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 9076689873965052117004) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522847)) (node (node (lf 15906349229) (lf 9297996778346138517550) (lf 15906349229) (lf 15906349229)) (node (lf 15906513101) (lf 1157536165915082788) (lf 15906513101) (lf 15906513101)) (node (lf 7583948847) (lf 111061009776666) (lf 7583948847) (lf 7583948847)) (lf 3408225)))) (node (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 3288670225) (lf 9298140893534214635566) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 1125991177113255974) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846332147) (lf 115459861659686) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854093) (lf 6862900447727854010392) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388723) (lf 8855419042361449857082) (lf 16577388723) (lf 16577388723)) (node (lf 16577650899) (lf 9076428662987640897544) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955257345633878072) (lf 9224263834251578359834) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 981886983952621714) (lf 6862963501421172195358) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228309023) (lf 9298276025712291807322) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 9224479997138087886856) (lf 16980353237) (lf 16980353237)) (node (lf 1056893) (lf 9076707909254282559538) (lf 1056893) (lf 1056893))) (node (node (lf 57727112241189) (lf 7600959370658021179432) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 1062938032275816462) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803303) (lf 134149948997646) (lf 136905372803303) (lf 136905372803303)) (lf 3227955))) (node (node (node (lf 110510650499207) (lf 3473785) (lf 110510650499207) (lf 110510650499207)) (node (lf 168229171789875) (lf 8855364995867386429492) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448465) (lf 1157554859894734918) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 134153707094086) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12013756563) (lf 7600770212876601507868) (lf 12013756563) (lf 12013756563)) (node (lf 12416622761) (lf 9150548940839411433544) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 111059801817096) (lf 14564384921) (lf 14564384921)) (node (lf 68727731871803) (lf 8707610890496253411364) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10551960982613844549658) (lf 7600896314765679738910) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 516145) (lf 10805641224) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 129751768203276) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 9224434995226674561094) (lf 3514795) (lf 3514795))) (node (node (lf 128104984289445) (lf 9371927866530652176424) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638012041) (lf 17248632906) (lf 15638012041) (lf 15638012041)) (node (lf 7315742795) (lf 7748371179367729233934) (lf 7315742795) (lf 7315742795)) (lf 3162439))) (node (node (node (lf 3020136461) (lf 3359103) (lf 3020136461) (lf 3020136461)) (node (lf 1482805) (lf 7896134305132256542774) (lf 1482805) (lf 1482805)) (node (lf 120410819158163) (lf 1157552661676752978) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827109511223) (lf 135255500439656) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 819742003801768070) (lf 6862999529118679597084) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 12819325107) (lf 8043744299713359953998) (lf 12819325107) (lf 12819325107)) (node (lf 104576584825608357357895706) (lf 6567779555349635563528) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1144052860663316666) (lf 7748542328248197529636) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319069) (lf 9371873817837565493278) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 1125988426656464904) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 9076536751577721241612) (lf 1827025) (lf 1827025)) (lf 3490073)) (node (node (lf 1417261) (lf 9150395804158429397038) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1157536165243994138) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 8560199055398266290190) (lf 132507057627309) (lf 132507057627309)) (lf 3457357))) (node (node (node (lf 43433863667727) (lf 8043618164838932889616) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098979476296319140) (lf 9372062982216054931510) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16443416787) (lf 1108019659557224564) (lf 16443416787) (lf 16443416787)) (node (lf 140204310421719) (lf 7305658335394219212826) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 50029859676187) (lf 9371783744745506291740) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 9372026969911710318676) (lf 8389107757) (lf 8389107757)) (node (lf 9224362949183415074970) (lf 8560090965708674318344) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345000124) (lf 7748434242956652068902) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 161631833489447) (lf 9297942731852075089960) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167279687) (lf 1157562552583929868) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577798375) (lf 9224281840953506480140) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 1433647) (lf 9150485876150976970798) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 1157560355171254308) (lf 15906480269) (lf 15906480269)) (node (lf 1648386740367212622) (lf 134150754304026) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3514795)))) (node (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 11879702697) (lf 9372026949020989390894) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378728590) (lf 1157540564901183538) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16577880275) (lf 135251071254566) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072140) (lf 8043618169236979400728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925158) (lf 9150666026733141884986) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 6051171642093026263048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 9224317877447106904090) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478164998020239958042) (lf 7600842271570151194654) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341855) (lf 9372063014101892137072) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 7305550241306580729868) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 9224480020227832070194) (lf 2105597) (lf 2105597))) (node (node (lf 89464347826477860678582280) (lf 9371864816135868874792) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12101532535098593320968) (lf 1157560353694859278) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 128108608430249) (lf 6567734522651896659982) (lf 128108608430249) (lf 128108608430249)) (lf 3391797))) (node (node (node (lf 110512261177481) (lf 3195259) (lf 110512261177481) (lf 110512261177481)) (node (lf 133602945179827) (lf 9150666023434607001652) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948553) (lf 1157562556476244038) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576213) (lf 127556905664586) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282175635) (lf 8855148809891132719132) (lf 12282175635) (lf 12282175635)) (node (lf 16711622825) (lf 9298239987019668127816) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 134149546344456) (lf 16711885001) (lf 16711885001)) (node (lf 67627146502203) (lf 7453286336677250744356) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 12819095707) (lf 8855274911780210950174) (lf 12819095707) (lf 12819095707)) (node (lf 1056825) (lf 891801246032773128) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 6567734521552385032204) (lf 14966972575) (lf 14966972575)) (node (lf 3244303) (lf 9076743951245441122378) (lf 3244303) (lf 3244303))) (node (node (lf 6789194545579406164104) (lf 9372062974519473537064) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 58829979623499) (lf 17248878696) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941613) (lf 9076536752677232869390) (lf 1941613) (lf 1941613)) (lf 3293511))) (node (node (node (lf 112711552868493) (lf 5829873768000938803216) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 9371873831031705026614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 981902380739747986) (lf 1126015366369067090) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684415537923153974) (lf 137454792163436) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 963870386419859590) (lf 7896026204447548293148) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 12550824091) (lf 9371909873022863589454) (lf 12550824091) (lf 12550824091)) (node (lf 122610245066955) (lf 8560027915313891016712) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732084845) (lf 9224281854147646013476) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3557105701) (lf 9150566932148176764958) (lf 3557105701) (lf 3557105701)) (node (lf 2105505) (lf 10805673996) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 8707610877302113878028) (lf 1810641) (lf 1810641)) (lf 3375389)) (node (node (lf 90673421238059478307602444) (lf 7600878309163263246382) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 1157554856941944858) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 131957301805228) (lf 9224317870850037137422) (lf 131957301805228) (lf 131957301805228)) (lf 3293523))) (node (node (node (lf 96217938927759) (lf 7896134284241535614992) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796967) (lf 8043699252721969889338) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1157562559697469558) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 7453286331179692605466) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1270064576834273307) (lf 8043708243428550230044) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107357) (lf 9150566962934502342742) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 8560199052099731406856) (lf 8389369947) (lf 8389369947)) (node (lf 8523833463) (lf 8707809049979369701414) (lf 8523833463) (lf 8523833463))) (node (node (lf 127005338443943) (lf 7379517376979811090472) (lf 127005338443943) (lf 127005338443943)) (node (lf 113812943986823) (lf 1157515273717448718) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 9003074034455920082956) (lf 16577781927) (lf 16577781927)) (lf 3309863)) (node (node (lf 4228243471) (lf 8043708253324154880046) (lf 4228243471) (lf 4228243471)) (node (lf 5302214727) (lf 1157533967026012198) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 97867541135396) (lf 1974385) (lf 1974385)) (lf 3228003)))) (node (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 11879686289) (lf 7527091336166825705524) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 1157554858552557618) (lf 7583965261) (lf 7583965261)) (node (lf 16309182643) (lf 127555295051826) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059465) (lf 6198817663272125448220) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 9372062984415078187066) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 8707502788712033533960) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302006923448) (lf 9224416956638909235226) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 990895282853224602) (lf 8043591150937750011934) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325179) (lf 141296773898254) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 84671790792716) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 9002920943954426413126) (lf 3219847) (lf 3219847))) (node (node (lf 92919941079177) (lf 9150512894450206359592) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 17248321572) (lf 13490512009) (lf 13490512009)) (node (lf 136904835670185) (lf 8707556835206096961550) (lf 136904835670185) (lf 136904835670185)) (lf 3350935))) (node (node (node (lf 900812294115631238) (lf 3309947) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 102816619585683) (lf 9372080995515052818484) (lf 102816619585683) (lf 102816619585683)) (node (lf 1522266157846528083) (lf 1157552661139882058) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664330421) (lf 137452510462026) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429659271) (lf 6862945485923151052828) (lf 14429659271) (lf 14429659271)) (node (lf 67624059232283) (lf 9371873843126332932172) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 6567734519353361776648) (lf 1794139) (lf 1794139)) (node (lf 13946306040904549089338) (lf 9076599815166644076580) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 122608365592719) (lf 7600959365160463040542) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564849) (lf 1157540562082611208) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 9002704739286475030540) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 9076861044835752968266) (lf 3440913) (lf 3440913))) (node (node (lf 8560118009301034123400) (lf 9371864818334892130348) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1486246157188956235) (lf 16510099574) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129722466349) (lf 7748434229762512535566) (lf 62129722466349) (lf 62129722466349)) (lf 3490121))) (node (node (node (lf 112161729937549) (lf 7379409277394614468624) (lf 112161729937549) (lf 112161729937549)) (node (lf 134702591025331) (lf 8855419040162426601526) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 1157560359734657128) (lf 1744981) (lf 1744981)) (node (lf 136905775538391) (lf 6567779565245240213530) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10330573028833030774792) (lf 7379535384781250838556) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9224227824150620029082) (lf 9371927887421373104206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 9224110701968642834440) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 9224317882944665042980) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 98967590600869) (lf 9372026940224896368670) (lf 98967590600869) (lf 98967590600869)) (node (lf 1671368) (lf 909804095509110796) (lf 1671368) (lf 1671368)) (node (lf 2105561) (lf 8707664920497642422284) (lf 2105561) (lf 2105561)) (lf 3490077)) (node (node (lf 12684992677) (lf 9297978763947629002798) (lf 12684992677) (lf 12684992677)) (node (lf 15906480331) (lf 1157560354500165658) (lf 15906480331) (lf 15906480331)) (node (lf 7584178255) (lf 90170288537626) (lf 7584178255) (lf 7584178255)) (lf 3539287))) (node (node (node (lf 113811198828687) (lf 9298239956233342550032) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639155) (lf 9150512904345811009594) (lf 12416639155) (lf 12416639155)) (node (lf 135804250415315) (lf 6124949611188743929864) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 9002812833374113513498) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 120409073885339) (lf 9150566931048665137180) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091061) (lf 9298239994716249522262) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 8707809033486695284744) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889919) (lf 9224434977634488516646) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 127005875364007) (lf 9371765736944066543656) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173319) (lf 891801246435426318) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642313) (lf 90169483231246) (lf 66528037642313) (lf 66528037642313)) (lf 3457321)) (node (node (lf 11745419407) (lf 9371873826633658515502) (lf 11745419407) (lf 11745419407)) (node (lf 52232104501263) (lf 1044926383820439590) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722695729) (lf 127554355527716) (lf 62129722695729) (lf 62129722695729)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p35376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd541a1856d0c2a18743648c23183e07342d582050ad21fe439187d5088a11dc23d8c1300363ef27edcc171fb318742b64fd58e2e1c542b586cd05b23f527ebc3e106c53f2e38d87171f953f564418ba69f3705b40c58160910715642a88a1f09d212fc38b87151f3615ac36682bb11063f1c5d94fd38bf23142529c5ed0bca294a7e3c56b04521c6438b835106963f1c222844308ee117c3208fd304621e343c8871f0e461dc43fc8f9917263f542b7816f03163ea45f64fd582ce1c6c38a835106860a5c638847b186210347e2864d14d6295c2ef85689fa71c6438a827504f219f46384fc78ad61c6438b87150abe15643e887d70e3e1c943d88793046208bc13a8279049e190c63885750cfa30c423b8fc69593117c1278ac89fa311dc2224fb184f23e1623d8fae97d70ec4576c00d00052b9e3138625159308bc7d58442938f1f8c3eb48838ab2154427482bb04520d2c1a18fb10c4612fc0b3871b0e321c5c38a835506a2220c3c887930e461c943fc87d7088615a42d58ac915ce2c5c58d85df0bc218ac5748a1b147a0f0c0e1820500f209ac2e98acb1f0a271c442804d16d12b9e56486230e2e1c541a8834b0c5218941368a3e9593188c38d871706a20d2c2ee85e9159218a4312826d14712b2622f871b0e322b844e2c3c306c5220e1a182bb0ab2154427484bf02ce1c6c38c87170e2a0d541178f9115da3f3c7e88b15163617942f18a1915ce070c1028079078617544e28883159201342df8b691f0a2faa7e8c6291f993f267e485689f9f18ac7e6c56908863f263fc8fb9901e1f52576c24f0e361c6438b87150b562bb47e485e11f9a3ee450d4fcd8c461c5c38a855f0ab218a4313847515e53f2638d87190e2e1c5458b862716312bb62d586230e361c5c2af85590bba17ac7e486290c4e11d45764fc9849e1c6c38c871714263ee60e185d502ca2faa7d8c6230ad61c6c38c87170e2a3ec42ba856f1856313c7dc82750cfa11dc7e487b10e3e1e343fa8f910ad22fa42d58c511f97078c2ea4fc98abe15647e3c36f071a3f0623a83609f731c6c38b82311f121e342d5871f18a21dc42ea81e302de063c5f44fb18452059c38d871906a20d0c14b8c5504f208c43c687910e3e1c8c3b887b110421fe47dc8c4f0d0e195c7d88a669f731c6c38c87150ae230ac0b78171031616a41c6836d0bce17b45354f9b943e08a42ac855109d2059c38d87190e2e1c541a883430ada183c30a86c9052e3e6c62a8c5304f23f046158fb91f8a1a1c62785a10b460e340c5816f0ee21ddc38f87250f1a1edc116836f0c4e19345384fb984f21c6c38b83c30ba63ee46284fc182ce0d0c1aa8fc1081a3f0e10281cc9f83315413c816704520d0c1a882971f823f0a7e2c71b0e321c545378a670bc629527e1c01b070d3f060b3871906aa0d441cf839d167e313c0df8687032225f27dfc39d0b413e6e2ac855109d21c6c38b8fb51f363ee47d98c649f7316ac2b487f50e3e07343b88fb89f7b10341c54f9b9f6a059c114834306a20a5c7cd4fbb8e361c5c7d94f9b897e3e6c3918775039a3ee60f781709f371c6438b87910faa08b47cd84429f6f15a43b888390fe93ed613c8bc09f670f7c2e94fb18bba15a27d7c44504623eae3eb87e30f253e660fa8170943f186c50f856c9f2709e47c4c5691f1208c27a5c7190e2a28962478678943f1c5c38a861b0d9a137c16c84bf0e36287c60a85b3144a307c7c185d2944b30542d984bf0ad21fdc7c78721079e1f147a5835f06c60dec227c44f0005287e7d78a1f0c36137c38b87150d9a0b6425f8f99057628947c94f9b8c523e2e3158a6c944b093c15d8163031605bc510c7710e3e1e341184a1f8c36137c38b87150d9a0b647c584bf1f3216dc2ac856302ce0aec7c98f9b07e20d2c1a883431f5609b47d78a1f052e19dc0568458943f1c6c38b8a1f144216ec5124faf84ea09e45e0861b0e321c54247867c9f5b0f447c74fab9f1612fc7cc85b70ab2158c0b382bb1f263e6c1f8844f06aa0d447d5800306be165c01881be9f570d441a58fa984da058a7c5c7190e2e3e2a7d3c1711ea21e327d2c22d1f3f1e3438f877102dd3e6e38c871706a20d2c0f081651f1609b27c9c5ab1f263e6c7ca8f9f1f4731c47d0c27904613e7e62281670e36158c2a8835506a215d42b78411186206e45f68c5d07ee17e44ce4f9d8ff215a27cdc5690ff21c8c3c88f91173d3e6638d87171f3231042ea81e303d22f9c0048b628ed320d43b44f998e361c5c2d98f73079e174c5dd4f858ab20d5c1a581e11f093e5e7c88f959f1215a27c9c7190e2e0d441a582690c853e4612a822e9f1f16bc7b94f8d9ea61f127c5c46f0c813e263fc8f87901e1e427c2c11f00c53e0e1e78f729f03194c50d4f7f8ca22ba27bec7190e2e098c3214f7b9ede0f027bcc56907ee1fec1e08f778fc61f227bacbe7031e30fa7b9cf6f077d3dc600b800297db2fb40c78c5c9edf3d6c3e24f6d86e23dae7ae87c289171c6438a848b0cf13da638d8715141a28442f183c09ecf02ac7b2c01300053d8e00580029ec315a41b88f5f8fea3d7641c87b09eb71c847acc7f70ad1272e38c8717139627ec31389fc9eaf2b7c2f28ad89eab123422e4f5390461fda7a8c8390ee13d3e1fb83709e9b1c6c38c85850b0628da7a5cc15182616cc7a4c3f70781) (ReplayFast.packedGroup 6 0x25fc44a881101d2180401c84231495278638a871914de1c5c538855f0ab2188c31289e0a0c70bc4281868f0dd220a43b7c8451085112e38d87170ba6175483585b70e2a1c645378a6b14e21c2c2ac835706961dbc4bf82a304224204225868f105220ac394872b1086204c3008541084e1ba443682f100ae418a225c7150e3229bc24c849f094e297452c88950896419c00150818e2e1c5438c8a6f14e20d441a586230c4e289c7e58272a0ff20dc436802520f303a444a48378ac60d5c1aa8057014d1dbe38d87170baa073c835871906aa0d441a58343031641e430886430ada093c0ae82690166093415d8bb70ae615bc41b900d02b61dbc0b7483786aa0d441a5834317c62fbc50f883717e141e638a871b0e2e17541a8834b20f241f68388a26906f05bc2d887710eea1c7c3918837104a1afc32d907b897e11dc22e50798e2a1c64537871720ea29c283bc35b0c8141d63138bbca0d71c5438d8a6b0e3229bc2bf8a4b0e2e41ac2e9835b20e71c5c38a8a710e3229bc52c8625177941c60ae82728ea31cc43a8506f80b24192836c7190e2e0d541a8856d0c8615e40ae81b8a0d71c6c38b85d30baa1c54535871914de15fc525858112fe0d441a5835b0c821924309815d04d141a66318c3f098e313a52bcbc10d0e2eda291ca570a4624a2833c55f06ae0d4400680e8a0cb15641ab834b0245418e09188dca0c30d2c1a1872505bd287e30d8a1e85b7187416d80af0499417e1fb8c369efb184c7be505d9f6e05c250fc7170e2a287c3654fe38ef23f8c1b7505b891a0e2a82cc0b10005415e38d87170ba5415638a85350acd414e2cd86a0a07708740ae903aa0a308740ae81b6918f414417382e3118d414646182ef11d9413e24c871105360c3432883390d1a40ae81587a4a09b154420c504b868615440a040fb81f6000a824c14f023d411e30c824ca08b152437d884f0fc90bf617e814f01fa047a821c173040940ce2588362938b10ac4e2460b8e36182a4e2c529208240cc4e284b10acd4106282850706c52e7e5cf8b9d06b140fe3d18338a07b17e42f95033885640cc2b3445788ae116430d84ec922b40f4036806b122940f649f806913d540ee0db81c10ae6062281cc175040940de0ae81c0a06b183433d50338736104a818c377000540be10b81c48cfb19f42b58680a05b1cc43f8502b8e5620aa0e9c33903a61e8c814c8450f0d409e0a7851500b20482812c8450fb51fb639787ed0a91408e2a68412909f214442750219dbe132476b501f908a1e5a80ec1bf003a0ec280dc59f0d412fc65f88bf306b1406608d825b0eb61e664168798a02f18542b650158c1e15b2809c15d05f609aa808c5730ad9403e17d821d06b140365d08ba306b1402e29684e8a013007400150078af215b23e9c7c50fa540160028d24a0071f8c41f407380e61dcc39bc8230e6d400616c81cc8e431cdc390877302d93ffe38785030672046c3d187c7908a1d623a9c339102a205c3d340f981f21d4c39187c707813ff63e98ffb904620ea7fcc1e100b53fde30c856c900b20d44024ff587c2017238ec71d100a170a7a5cfb702d926263fa8568930f1c6c38b871515d6179457146b78e361c5c38a8a1d142e16ec4f946b38ab2154405980af09d51ab62b1835706aa015c05146ab8e2e1c5435586ad0d661adc58949818e361c644c489810afe261a358c6171e951aae38b87150d622a543558aa08d631ac43528a929fe702cc0014fdf9fbe0db23dbc7e30f6d3fc60b687278ef2111439387d88edf1da43b74fef8006002c0df4fed824a03e27dac71b0e323ed27f5c3c11fd33dac1b64fe78e4e1de27f2c77906e23f8e39387b88e6b20e439a488387f2220a510ca2102e13e9e13c8fa71f413f8638d87190b42168c1c6818b06da05b47efc7b70fc61dda7eec38d06bd3f5638d87190b0616145334fb58b06161457e4fa3815a000a5b2c47b124f0dc422288db8f6220e43e848838b5e3dea3e2c8230f891c9638b871511061b3c365856b0c1e185430d861d05761c9460b8c551f421e4439187f911b625e462848db8e361c5c2e98fcb07de2fa40048b648e4b0aec46d87d30faa1f5c39087230e4a1f143fc8793124e25e47d18fa1183e1c6c38b85d31f760f3c7ed8c150b660efa7d1cc2318d23e447e58bee92f316ac2b449279f46308246dc8db1f6a2e9a46dc2bb0686059c1a88297124e236c22284411fba3eec7ea8979174d3f566108fd518c93f767ed8979188a13245ed4fdb982a13245e549798e361c5c118878d0e3e208432d86590c4a3e242ee8a68924f1c6438b8c2318e22f7c4938c49099229845738a62924f3eec7ea8c6891b70d2c15d81670ab20d5c4bc8fbb07960f341f08121124e236c5e58bd71fab16ac7c449278e321c54530864d14c9236e38d871906aa0d0c21e8fd50c9a299c46d85e501de2774493807f04093f5638a855f0ab2278623a8a5892f30aec38d87170e2a25e47e2864d14ca29ac52b8a710bce27840e185d5137616f462084c917ad25e623b85630aa2104420b801707120e741cf8979179e2f2c2d98f9292f3059c1a88355037e3f546228c5d169213240c889789fab1c6c38c87151faa29845338a6f099217747c98c149fab1c54343864d187e13245324fbd873a125a441c5590aa2287c2748fbb11063f547ed84bf02ce)) (q (ReplayFast.packedGroup 6 0x29ac12b87970e5220a434784a31546058c2cb8a4a94d72edc38c871515961c5c5668627149608a41a883430ae615bc6048c7114cb0a5c526c27900ed292e38c871515961c5c566862716d62edc38d85a3036a289e0028b489377194422047f38fe615a2494c5691f1a0ef2409c025102522563ac88450e9121b64f9806d157d20563968814902703a444c481186a20d2c3dec62304e51e1e00a80a4822304440e785bd009201945b444fb8d1e0e5c41788170f79112e00a800285fb0d541a88fee80ef1c6c38c87170e2a1c2c5388a6b14de01dc5258423094615fc49489bb041a16f430088130e561eec1cb82fd008a1c5427d889500ee292c2b1835706aa007c01380a710d90bf638a871b14d601dc52584230e3229bc2bf871714e224a44dd85bd0e16083430088110e521e1c17e844b18ca189c51382ef06a20d2c0eb815504e524a638a82fd0e3629ac38c8a6f00ee292c2bf844b0e2e29c41a8834b14ca189c5138929149a16ec62d827312ff1c6c38c815d0b5124a638a871914de13ec44a82a5029201dc52584a30e3629ac494897f00ae21b4109908f210525fe49487150e3229bc38b8a7114ca189c51384fb112a0a9438d8a6b00ee292c2bf84a30846112c1aa834b03da05540ae839712fe1f0410881990f071cc43c14a658e2a1c6453784fb112a0a9417e871b14d601dc525857f0946108c225871714e21c2c632868f0b7620bc526872d0f7a0e5c494c71509f6225403b8a4b003e009c41b886c89f70bf427d855f0ab211d48338fa291bb06d40b042fd8e2a1c6c535871914de01dc525857f0946108c38b8a710e16157c2ac835706a2188c83985a10ad6190c49489bb041a16f417786011022204c394872b108620ac374868f0a0613dc15288dd14ca225417e8aed01d124a683987190e2e1c6c03b85a10ad6190c2b985a90c46112c38a835506a20d2c828815d003e07b4494889520fe09a2494c0450e2a1c6c535871914de01dc525857f0946108c38582a50d1e20ac395892902921cfc46e805510da084c04d4929808a1c5438d8a6b0e3229bc03b8a4b0afe128c38b8a710e16418c49485bb10da015c526507fa0ce41f60558002a0f302ac57650738e2a1c6c535871914de01dc5258a5d8afe2eda52cc0a915d913ee1b080778ac641cc00f855f00ee0ec42be87150e3629ac27d8a4d083e1c5c53885bb09fe1c64537870b06a20d2c52c804507ae1f343e787290e5a204442486010666083410886e9137625fc311862720f901de22587150e3629ac38b8a7109f629342dd8b23083e13fc839801f0e3229bc385835506a20e7400d8c5b0b0225fc0e081bf0af2062452c804507ae41e43e687290fce152403b852383c2017a03bc7150ac60d5c1aa80a500f201dc2914a598e2a13ec5269073003e158c1ab8355014e422c43644fb86b61c5438d8a6b09f625fc839801f0e2e29c42af835706a229642de907f1375296638b871514e21c645378a590c4a1c6c53584fb12fe16042258c5b14ba319227dc44b09f62eea844c11f210b02a40014a5d88961c5438c87170abe1544320860d0c2231a4628839d185e125c23d8a5ca0f341cc00f87150e3229bc2af835706a2129c83c49298e2e1c5453882f10a061c6c53584270426052c38c8a6f0e160d5c347882910561ca439587590e7e1fa408c80970a9203ac0948067209624a227dc7150e2e29c4846871914de1c2c1ad8a590c4a127c27d90850afa1a3c41487290fb6119a842c7170e2a29c41ad8a590e3229bc312871b14d641cc00f85bd13760d541a881c102ba19242fc8c5ca0e7112c38a871914de1c6c535871714e20d541a890850afa16044bf9073168a07042de85bb137629340ae835b144e19243138b48a0e71c5438d8a6b0e3229bc842858112fe1c5c5389089007200dc44a886d0292109c8398a4d09fe16ec845804501361cf439487cd07ad422e38a871b14d61c5c53885bb08962da40259096a0e71c5438d8a6b0e3229bc842858112fe00dc4368039112a422c844909306b6425483989bb0092425e83288dca0e71c5438d8a6b0e3229bc2c0897f08961c5c1aa834b03da41cc0ae8648a12b1c5c38a8a710e3229bc52c862508961c6c535835506962da45b585bd0c9226ec0ae81eca1271c5438d8a6b084e1c6453784a702920114848c09b211f1cfc39590878e96037a842d08d210e4212846c7150e3229bc2af835706a20a948459078a10b1c5438c8a6f14b2127c38b8a710c4a1c6c53590850b7629342de89bb08961c2c1aa834b0d1e20ac395873f211a2d0c41b8b4910da084c3248641210615ac0f6815d0b45423638a871914de296424f871714e21894385868f105e1cb43bf882b0e561cfc38d8a6b210a16ec52685bd1376112c1aa834b2112420c0f683af02aa31740cc864902ba25fa841c04500ae21b40a59082a10b112c842508b85460a944bf803911294226108821312fe00dc436508788961c5438d8a6b0e2e29c41ad8a4d0b7642165a283af18b5420e213809a88971c5438c8a6f0e361c5c2e9844b093e128c52c835b149542062668c3aa0d7084c213860093c30bac374444b88961c6c38b85d30baa1c542ac83570696278483588dd00b2048a835d06b0b6e1c5438c8a6f0e3629ac38b8a710e16157c1ab83510a060bc4374906310860cd415182a50e52) (ReplayFast.packedGroup 6 0x2c643858ae50222285c03682091702025c1fe83f70e822e1439683e10fd6015427f854882230d541a19038812b1c5438d888100021cc444d8149008a26cc012820f001a0444565872b0e7e026c04a841d00ce2b94818879c9597009438a87190e362c5c15284a70292421a563c14921212b0e3a5882d0e7d1e7638a871b0ac60d541ab80a51102154420e842115ca01541f084128e63419c001829b8e361c5438b8b190e322c5c38580b5158602e405b80ab015a02a44af8907160201dc33e84990ca20a6c1878bdf18aa308c07780ed15ce2a6c3459061106609ec398879c90a321443cd4ac38ab20d5c1a580a9023d2b06152868b157f03844188aa38fde1d3a014c583005129be187833893c30bc408d430d8c4e278211ac71b0e2a08d42bf830c846b1c6c38a8235157127ce1aa8351206d07de2c081f693931c6c38b85d4937f15244ddc74b105a1fa24cbc72d0e8123d61fb8ae8913321443b0471f8e3e1ec41b6487590722082436c2c31f111e1e38c871506a20d0c14b860d0aea125433c45bf86aa0d2c02e81ec842330bc628847b18d102f638d87170e2a02f41088b188b73307c6348351068616e2186c585136508d62c08994805300a45a142118b7e272205ec71b0e2a02f2088c71b0e3216a438a8b17113626cc55c858500562d0a05ec5bb0b82270a02ac0bd14de188c3c48045022215f402a87190e2a2b2c38d8ac70e16158c2a8835506a208d483388990292129c347882b0e561cfc108878710ea084c213809b012e007c03381b7003a05d420c886c842308d40888a6f00aa1c6c38b834b06aa1c641a883430b4615ac2b9864304d2084411980131f8508461a5835100aa29bc38c81110e2e1c6c2d1856b0c8609a438a8ac7132e0844565857d0c4602f4385823520ce2264253868f10561cac3d2814900022b344dd85bd137e15641ab8077049a070c16b89f3023e0c3447a82f1067108d60888a6f00aa1c6c38b871906a20d2c00182350b4615ac32180ab04d108d602a87150e362b1c38b8acd137616f44df8003022229bc1a583550f121c642b1855906ae0d445518613015e190c08f823500ba0d7c1d780a5036e07fc81d4aa3817a0444537862300aa1c5438b834b0afa1c64565870b0abe15441ab835104d2190c306861106be0e741d7849701d22b0c44c849902921cbe34788310e5e1d3c06e4a7986960d0c0b98a71815228b616f81cc817b015438a871915960d441a5829f053628b403b80bd000608d41344a6f80aa1c5438b8acd0e322b2c1a8834b04e629ba3c3c56306ae0d541a8802d0f0e06da05ec7190e2a2b2c152829b113202f403b4a6fa0ea28b2535c0190005299662284c718e5292e1a8834b04d126ee82b8bba928b0ebc1af48138e361c642b981ab0b451e2638a90570e362b1c38b8acd06960d5402a81ed137e16f45dd47858e621d120fbc0251685044638c871515961c6c5638111132e16045db411180aa0d54088835103821c6438a8acb0e362b1c0fb8a5d154507de82b834b06aa01540f68715008a007c38c8acb0e362b1c01b803910ea22640a58213084e026c25382a5211d044602a90570e2a1c645658717159a1c6c563835506a226fc2de8c5b0afe16045518997038200dc43a811111ea017c832405580aa05840f081f68a470da4106cf5f0ad101561af871500aa00dc291887480ab07dc38a871915961c5c56685630abe15641ab835506a20d2c02a86230c4e18945168ac102ba11d413680b300be000c0ebc013014901560fb804502aa1c6438a8acb0e2e2b34291887500aa23d4031850305e20574516829f028e406202ac56306aa0d5c052806703ee01140aa90570e2a1c5c566871b158e1c2c2ac834b00aa26fc10685bd05de2c8c0eb87850f121ccc39687611092047c37480eb0a7604b409a89448a47022c29181f7a0ae1c5438d8ac703ee17e45dd46b78ac6157c1aa83510062407212bc01d037d07de38a855906ae0d2c0fb8257024623d20fbc6b7176e1c8c38a90570e322b2c38b8acd0e36158c2af855906ae0d541a889970b5207dc3128ac108ea0ebc05380e910ea22640128b35168a287c36b8b508ef70b7439241f7976e1c6c38c87151596265c15185a90e4605540fb46b7976e1c8c38a81550e322b2c38d855906ae0d2c311812311ea095c4cb85a9054607de38a8717159a0d2c2ac8357024623d41788503028e157c1a889bb10ea07dc00f881283ef1c6c38a8ac7084e084438b8acd0e160d541a181990ef61df4394872b10861cfc3d286e901320ce403381f7040a1ada4ddc71b0e2a2b1c108871915961c2c2b1835706aa029c00f8035033222643bf84a70e5a20bc34742578e2a095c5168bb720ae1c5c566871b158e158c1ab835502ba06d44df80a7022221d2391c71b0e3215cc0d085a284af2edc82b87190e2a2b2c38b8acd0e360d441a1824f0c4e095c6328f7d0c86307c2b5860d0b4631a40d085b994ca301212bc7190e2a1c5c566824f176e1c6c563856306ae0d541a883430b72095c7be86430ad6183430885a30b4206d40d080a7052e21d403b814b042615a412787170e32192438a871b158e2b342de89bf05d62b2c2af85510ff21c8c3ea89bb045629e40e186b7209e3ef456149bb88be308c4dd8c1684af1c5438b8acd0e322b2c14f82eb0c4e093c5db81550e16))) (q (q (ReplayFast.packedGroup 6 0x3f602987190e2a2a7c2c0898c81f703c4076895a816b0d541a580b4817f105c1c340959802317c13c8c1a8053014c38c87151576221401489b680a71c6c38a855906ae0d2c04a80530246241a05ec5db017a2da205ad05703d902465e783d116b5023e5a9800916ed014e38b87150e362c6417885030e322c5c38583510696023c3948843016a014c2db830d0dd21ef451d405380a6023c394871b0e2a03ec07e8aed017e0244577835b157103f638b87150e362c6404787290eb20a6c572889a81f703ec38a871b012a0d2c1aa80b503da270c2b183570092074444080a3014e2bb40e481cb015202ac0ff906117c503ee38a871b016a023c39488430e2e2c6417885030e322c5c385830d0dd2204451d4053816a025438d871506aa0d2c02a905703da270c05e805316d102d608f808f0e521f6c38b87150e362c642818719162e03ec1ad80b515dd03ee047872901f6119c38d87150e2e2c6438c8b170abe15641a8834b01fa188c3138a3b08ea09b40598aec81fb03ec08f83af011e1ca42338055003e210c3ac87170e2a1c6c58c82f10a06051c38c8b170e1615642a886e50dd21a8c39583d101fa226c2538117158203ac3258a57175e11bc27583ca8e571a8c38b87150e362c641788503028e02541a5834302322dac0758f7d05be1cb45ae44678e2e1c5438d8b190e322c5c5778625093e1f6c2818466832b02a416f411f81f6158c1aa8357012a1c5438d87171632140c0a3808f0e521d644f08719162e0bc43cb8155032a28ec08f888101461cac4bf815d0e6308d45db472b8e2e1c5438d8b1905e2023c394850301f6002c0a38759022e03ac0b08003033e2e8c05590610395047e38d87150116012408f89c2832b189c14f825a823f057401f9067008503ee38d8715011e1ca405f8aef0eb21c5438d856306aa0d5c04a80a711021c5c58c8503028e2784025878906b62ae438a871b0ac60d541ab8095014e22042af835101d22cc4013889a817f1c5438d87db0e2e2c642818719162e02d6312849f08cd024638a871b0ac60d541ab8095014e22042af83511656009c074889a811f1c5438d81470e322c5c3a4808f1136129c15280dc811f025438a87190e362c5c2b1835706aa023c44080a7032a00cc01a85a9176d023e38a87190e362c5c0488b01011e0a8c05a89b2811f1c5438d808f14760244580882920ce0d4438a87190e362c5c24c870b0696000c83f811f04da188c34540b586ae0d442af80e920ce1c5438c871b162e12643f387171632140c0a3870b00722ae421285490a42257c05a8002812302e405f8002811f1e8c3b187490e2e1c5438d8b1905e2051c04a8719162e1c2c2b1835706aa0a7c07d889b0e5614f424c8b01017603044af8077061e0ce4099806701462204048871b0e2a0cbc04781330176257a048c7150e361c6458b872b09462ae424c8b010a7a1d2407d889b053e1e8c3b1871716320bc40a380950e1602ec060895f00ee0c3c19c8133041e02444d9803916551cae38a871b0e322c5c3a480fb11360a7c38b8b190c4e20a4385868b20ce047c0014195806600d411a411f8e2a1c6438d8b17017202dc580865100ed03f638a871b00aa0d7c0258035110103ee14f8147094e037204ac7170e2a1c6c58c8719162e0114398889b0292129c152879b0e2a1c6c395895f012a1cc444d81490ab20d5c1a5811f01d603ec0ca80031536210407e83090e662c343b0851d025d065638b87150e362c6438c8b17032a28ec31382eb012a1c2c07d8003153603f458684f70d5e1b92572c1490a0627820cac195012a41f2565cbd50d0e2f7a52bca5717791dfe38c87150aee0a3430c867a840f205c3bf4195832a0d441a5826903a707840b041958e2a1c6c3958195012a1cc42b1855906ae0d541a8834b04d209b40aa819f02ba270c0e982070312033c054811f00b607fc0524a178e321c5481a42ef8e321c5c23786110c81081e3958731032a025438c87170abe15442b585790aee1904237849701ad074e38b87150e362c64177872b12be065438c8b170e62226c1528149008a1c2c0b98a170626081c0e94a6f818e000a44ac33901be1e943cec82d0e951cae04a907d012a1cac06180028e5701dc04a872b00051e6e483850313c2225406e47418f4a0ce2395c7150e321c6c58b872b0ca20314580472b815206540b387150e321c6c58b873111360a94253871716321c2c2ac835706960d0c395811f0c46241c345850305e2209c41487330e521e6c421827b0dca0c1c35182df1535065604a871b0e2a1c6458b8003015602a40ca895f0186031403b8b010cfa19445ef8c0d18461c948308c770e5b0b0c54d41958e2e1c5438d8b190696025400180a90ab20d5c08f890705e21cc444d872b0c4602ac38c8b17054a129c0a4870b06aa0d441a1872d0e521d243d1882901be1a3c345801f0afa192c0df8297136601dc0ca8a6e8e5b1c5c38a871b16320d2c04a8003015215641ab811f120e0bc4281873111361cac31180ad0292011438585510eb2210c08c86e501de1a8c2758b0c8e571c5c38a871b16321c6458b8351069602ac136907514750ff62b88fbe841302cc1364111a0560ce204ac0950026158c1ab8355001a029204ac00d0026006c2b1879d209a025438a871b11021c6458b87311136129c0a480450e2e) (ReplayFast.packedGroup 6 0x153c1f846bb895614bc21585668d6f0d3419e857904091a2600980808bff052c0258501023516fe0a382ed0092046a27dc2a5094e15244dd80dc8987004c84241f78c2a1b3201ac1f7006a3d92245cfe302dd00d601a87170e2a1c6458d835106962ef42458af30c5228fc055826c891700d42af8559015a11d21fec1ff03990a6e14d846687a71c6c38c83fc858315d424541f785820f4c1ce83d303ee0b0438b87150e322c6c029835506a22edc2c089b9073e07021e9c7170e2a1c6458d8053157a15fc5db871905821c6c26142a397262e343438b96822f185c08b4209854606620fbc2c103ee00d438b871506ae158c2af855906aa0d441a583d3110e0294051839f0411130e2b885a084130d841af847500ae000c104816487a70b041e9839f0e2e1c541e98053011607dc38c8b1b157a00fc2bf81b5176d0f4e16087170e2a0d5c2af835101d22274211804507a62af4598802513720e7401a8bbd0e2e1c5438c8b1b0abe15641aa83510696295c0df85750efe09b451f862915e611d4245c61709150f4e38a871706ae0d442af80e9113a1c6458d83d300a5108e5ac8b31011a2dca1e9c4a7084e084c0a5857f004e026c1cb87450f5a1f02160cb7317561c5c38a85630aa2100416041f7801a07da160c41915d507de00d80530e2e1c5438c8b1b05822af42bf85630aa207dc5c68c2d07a630fc20983f915d507de2b1835505821c6c38c8551068616a420c90390e2e1c5457581f700a50f4e38a87170ac60d541ab80a5110e014c38c8b1b05822af42bf8b8d168602341af83e116cd0b0616087150e2e0f4c575441f8fde1d0a1e9c7170e2a014c1aa83430bce287400c82048583158c2a88377083100be38d871906ae158c1aa80a5005e00b42d4429f8426109c04b41f78bce287206fc14901bd075e1ab856306aa029c00580a2806b00d40eb83af06960d4401a81d70e361c642d481b50e2e16842b5864304d21c540fb907f113907de0eb87190e2e1c5455e801f0c462c6c029870b054a0b020ebc7170e2a1c2c31180350afa0d5c1a8855f01d2227438c872f1635045e38c87150ade19e202ac60d0cf100d602a834b0ab20d5c844803480ab003438a871720ce227438c8b1b00a60d5c2b1855f06aa075c55e86b7076226e400b81f7014a221a01ac7170e2a1c6458d805306ae158c1aa805520ce227401a81d7022e2af405386b7110e07dc4dc40358e2e1c5438c8b1b00aa419c44e82a51212188c029870b003e00d41608abc822f1c5438b805506ae158c2af835503ae2af41d88117002e029402e41d78e2a1c5c833889d0e322c6c152862300a61c2c1ab856306aa0b0401381d7110d015638a87170e322c6c029805514ba2af202ac2ef0e2a1c5c02a8a3f1212051c31187191636014c38583570ac6157c2ac855106a200d407483b1113a00a415284a7008a045c5668063083e14044f989b90b02313c34788291056211441680030f9a1fa405483d30a922f541d984c309d22c4a08bc2ef0e321c5c38a85590aa20d6c1f086410c1e2ecc5e28baf09ce131c58940358e2e1c5438c8b1b006a0a8c15289b90072227201ac39f003e0bbc31187170e2a1c6458d870b006a2274253829f0d162ecc08b8baa853f1c5c38a87191636129c0a38abe806b0e7c00f82ef028e188c38b87150e322c6c029870b006a00e444389b90426109c2c08c4f185a045c62f86890c1a20ac320882d06b61cfc566804b0135045e38b87150abe1544325847b092e2c1a02ac7170e2a242431187191636014c38583570abe0d44127829f0c92045c44e80e9003e0b0455e835b20ae0152160c4230afe128c27d405586ae0d442af80e90e2e1c64324871512120d6c01a8039159a221c0b1804b0b7e019402a41178e321c5c12786430c1e184c32482e90e2a2c6c14f814700a61c2c2538bb7174e2f142bf8abd06b62b3482b8501177617fc2d680dd0ad21d3c3a587f70fde20b441187a90eb620ec19c811705821aea3b1c60d0ec315bc2b6475f8b2e15b2227c50313c2113c3744029a10a00a205ec48d01a1015638d8717017a01523acc0af00051d4e1cf835e8e630b5c126472f82920a94253872e889f212c11cc7ef0ebd0486306856c812304d410240298e321c5c1a583430052024416f86130c8608e400140918c1e15b4392834b06aa0d441a18579201900a62ac834b06ae048438b87150e5a113c014856b039607343a980fb17c21cc40f180911212240c35788ee81f703ec48188ef01e622f23a9c357209601fc1c58733818a000a398cb5b00122f1a048c72d089e02440e681cb00a61c542b1855906ae0d541a5834307e207b4394904b040a1c8c07d80b517ad03ee07d893d01de2a5205ac5f917a902462ac834b06ae0484029871b0e2e1c5402a83cb0ba61cc45dd85bb016a0242398c0530e2e1c54484890311de1abc2dd8c6c80531cb4227855906960d5c09080530e321c5c38a856306aa0d0c0e581cd0c8619042b685750af215c4102906d0e5200a47be81e307e216e402a85bb0122242405acb1301e22a82014c3570ac60d5405a835b149641fc02080a70e6200a2396c7170e2a183c366444f8ab2154427586110e321c5c22786408e571acc0014729881a0f32233c7170e2a1b3a14dc7170e2a15642a884ed09d2186c36641d18ea6180208fc39f007d)) (q (ReplayFast.packedGroup 6 0x174c2ea81e90786070c04481d7010d2f2e2d886d712f21af47fd87f6978f17e45d9cfbb180921b60e185d4825b21b47b3812c975f17942f18a3e956717e456c49b1846a25dc2f289b115662ff42658bc8959f1c6c38a8828951b1c5c38a8ad515ae1a9c5674a8b9fbe05c24e1c7170e2a270c48c8a8d0d4e2a2a3efc7df06e12e4e411880a96ef13245674b6980fa000a58dc71516352d1638d8715189231541fb84c716892d9e2a8855909d631dc62c847b16ba0f341f983710f6220e43fa89791f7631b25aecb5d20be312a5aecc7718b22f8462584c916c92d6e2d886f70ecd2d4e37b86be960f16d426683c090db04b42b1855106aa0d0c5cc8b7b170221b42b7820508322e340e682d716ea2d4c25f8b07057616c42b78b8d0e361c6438a867d04ea15a43fa87f71072208c3d88771107605c40b786bf113617941b68b598b0a2b825a9c71b0e2a0f345c283f7099a2d167ab89f6960f11dc0e682bb0b621c6c38c84bf0ad21fd43fb883910461ec43b8883b06e20dbc35f889b0bc6284c2c2816c93871c5c38a89c3150d21b60968b99172e2e0438a85630aa20d541a18205083207342d886f7057621b41e68b8507ee2b7c16b84cd16e921b625f87678d7e3d6c41d412d8e321c5409687671572004c5838c370b622d1433e8275210a21b25a4c2bb1f1121b66098c3710da2f325a2cc370b6211dc2618c2b186e2cc45e64b07802642145834b438b6215a259ac5b11ec12c1e55c87190e2a15642a8834b06860b7c2758b0704ea19f423b8bc50d563d841f983f7079a30ec5e78b318996291a595c79f164716ac4dd4ab38e361c645598b090b0a26aa583c34b06860b7c0e681ef0aa215642758b070d5641745fa886d17912c1e1a5834305be07340f7856b0e321c5c1aa8351160d25ae38d871912d52c7e1618bd48ecf04b42af855106a20d0c14b8ab9092e1d9c589c01315991d9e2af8551092e2bac38a855909d61d9c5898b1f04f2304458dcbfd16362f2258fc5510ab213ac38a8c251796305c58dc6f708f6132c57d4b138aa21564275834b06860b7c38d87190e2e1c542b18c77181a308c62a8bdf09960b0c5478a9315222a542f18ae711de3f1c208476786960d0c16f81cd03de0d4414b87670ad61c6438b835506a20d2c1a180770dee2c1e6088c2502e21de43b8879f10721ff43c6822d049e190c639897904aa31b47e58bf095d70d0c1a88297186e30cc5fb8a4d18251f7e3d985b10dee208c40585f48ecf31dc6068c2317be0b0c510412d8e321c542b1855106aa0d2c1a18b9917022df45728205083207342d882bb05be04b45c48499148e11dc290cabf0cf9126625f84c7079a2e1223ec71b160d04b607581cd0c962c7c2b5871b0e321c5421d80b1162619dc575845d170a040c1fb888513b2148409687670f5a1f7c23e849916332ba44fd8b178bca2b824ecc71b0e2a27644fa4b138e321c54586c48f0cf92c1e5108a5300ed2b965728b98960307bc5104af98e321c540298b050afe2ac2579ca4f0c9e2b4a55dc71b0e322bf43278a5a92cf08d44b385e5134b1c6c4d24a75983630b462f80951f0a313a4dbc2350e361c644c686a913022a5c2c28a74931b1c6c38c8717131926c638d871702d217944d886a7135526964d28fb5155908d638c871500a608d44db8583157527be35f8ffd088927b62bf89f092cf1c6c38c896692df16042c189ee92d31c5c38a897112de1a9c4b4496b942625ac2c289ec95df1a9c4934aeb8ad6138422e4ae586860d4414b8b7b172e2df4526c6f714992b36054813501b126a638c871500a62c142c089a8921302a44844a099f12308a4b3ca0912ce16045034ac18156093255fc2751f1126e63d889b8957b11dc7b04a4988f6291e7e4844492ef1c6c38c89771faa291c2c08a488e4f31dc6128c5904f211ec39381709573004c7d14ab798ee3e9c6124aa1980202544bdca21183525de38d871912f625f42bf89769537158c2af907907612a0e1aa835120f206fa52ecfb702dd26764f58a5d0bca267457085851549267e4ce899f0afe263a4dbc7190e2a08d44db4a818dee17d23dec7190e2a1ef24f5c71b0e3227ec4fc857f13d5297638c8715046a2ba24eccad70bca2b423dec7bd14ba193c32689d894bb1c5438c87bd00ee19445054a57802604d40444a4b8f8617d4404c8391011290e1a88343052e025403b4a3f9fca05c24d3c57f134d28ee13c8c16943b31c41778c5493872be43548afa93771ff42b449b988ee0dc24c6cb151362161455b497f980a31a413c8c1e92bf1c5c03b8a410d4e290a48cc6b50d5e00d248bc0af121304d4087490791de2b7c3548adc92070fdc61748ef8e2e1c5453e8a830d4e2a0245ec715006a284435789e890d3178c434806b123122761e78928913717b42f38052910f1c541aa834316ea2e641fb84cd170215e42ba8205172e1bdc02985e71421221638d8715129e252c2f2891691030fec4944843899a16d47b9482b8ad23d7c1b6482993d62aac2f28aa49023245443840e1828e0a8407047e9804e082c0248ac68c6f18dc2b647db843e028a3e0c52b0e111ef64ee8f8114111e8e21885070acd1e6e21c80a28c7f18fc28786ee8f2f1c5c159863b0d39048e0a781228f130364069800d056203a23a7c0b308b91d2e17886e68e8b18543b047438a96) (q (ReplayFast.packedGroup 6 0x3e144b5897b18013e1653f856f18b62dd47c2808e95df023c033834306aa08140e684990ad61c5c38a8aef0d960b7425f906117ee2ff45b9892695df023c033834306aa29fc10281cd0aa2158c20c84990ade1c5c38a834b05be02a45ba8c5b1f6a25ac6168c63189e10044ff8aef13f925ae38c896a9f6b023c2b78f8583ea2e46033834306aa08142a8856308321c6c38c8c0116e62b3c11a899f16b317945ac499f8e361c644cf4a7f811e019c1a18355040a15442b1841909320d4414b855f092e1c6438b87150ab2073415d8a7f15d6268438f8991080207d43de89ff13f627f46118c550d4e27dc5738fc709cd29fe047806706860d5410281cd09320b745c8906116e52686033834306aa08142a885630832157c24b8aeb080227624c1c9b70e321c5c4d086a91306160453f4f8183163d2a4c8cc37132231da38fc71f1819316e1aa835115da06fa4e0c71b0e2e2b4456a85bd13812f566168c5f08f6313a5c8c4990ad61c5c38a86cb05ba12fc8308bf7151630325bac5630abe2faa5b9c40117ed2d9e2a88563011e019c20c87170e2a0f3453889ff13fa27dc4e586a718e52a0e38d871513ea25b650385e314151266047806706860d5424c82050aa2158c20c856f0ab2269c0e682d709d60f345388a8312da2c6e2a8855909d61c6c38c89f913f627dc4b28fdb0b02318a4b6c5510ab213ac2b1806708321c6c38a81f517ee2ff460884011f0a3d5a4b5c96b12de25b42bf896289331264619808f00ce158c2ac855106aa0d0c4d38c77083208140e682d709d60f345a24aaf8e2e1c542ac855115ae2b5454686a909d60b5c53d471f97ee11ec5fe46b38e321c7c3594a8b96ca2ff2522c58118b512662af8551092e023c03385630ab20d541a184991f96269c2bd8419040a07240e681e105ae13ac1e683f1148a08cc0b1859706bd29c61fd840118512916055808f00ce15ac1ab855f0492093416b904b0f11269e2b587170e2a269616c86cc8933023c03383550686081424c499188f6316224cc71b0e320d541a881cd20020b5c24c8275046615ec4c8838d0b5241e40db49918aa215642758563011e019c20c83cd0ad61c5c38c864313222fdc6148c3103ea0fec4e549918aa21564275855f092e023c2008b67163607d4545471f8e3226947da89a6893315442ac9001039a0b5c275855f092e023c3de81f517ee2c6c60841d786aa0d2c7dd8ff503d904b62d98f78811f2dcc0968015000602b409681ff0392005438a856b0e2e023c36584bf0d9a0b6415d85790e320d5c2b1835506a20d2c24c827502f2030c05b808901020fcc0eb81e102c6029c13680410c820e3422f8ba704621e4c3f187d70e3e110c615471f8e3e1e320ebc551011e1c542b587170d9a0b742ac86cb09d204b400a81ff01120f0c2bc85730ac6157c0eb83b106bd126609681ff002a06042bc87150ad61c5c04786cd05ba1b2c0e485510ab213a42af857306ae158c1aa8499033e07841d880a717aa021224cc12d0e2a15ac38b808f0d9a0b6416e86cb03fe07242a8855909d2157c38c8351069609a4321847506aa0d2c7dd8fd703d9075e09681ff0392005438a856b0e2e023c36586cd06aa0d2c04081d7013a07b2047c12d011e005424c8002811f04b42bb85730e361c5c0474499893204b41a5834303fe29c224cc12d0aee15cc38d87170932023e5cc8b8d172e1bdc02985f9172217547e581e9011d126624c80b3089604b2359c9a5155e16044c84499825a15ac2ac855109321acc27582d7039a05fc1264499825a15dc2bc855f0aa2125c38a8563148a2e645c08419172e2e2424c86f708f62bea522c12d0ffb005483e412d8ad61c5c38a8f8102590e062ac85510ffa13a2096c12d0aea29141c08f7115c90e06522812d16ea0e047f74b75825a29142ba8fe4922f093c3214381870215642a8812d148a245c27685710dee014c7b88ab5971a17e47dd8b90922f0d541a182d71ee23f0a443c5590aa20d541a184eb05ae07347b2820487032914096856b110e11741c08002910f04b42ba89170ae21c6438a8887079a0dd42068b99171a2e5c5c48b750dee132c0298b110afe2ad2443c12d148a221c7f7cf711731221e0968575122e29144438fe59ee22e5a48bc35506860b5c0e689170409221e37b8a45025a3f6c7b887150ac6154420b8b85110e2b7a7edcf8521022f4a7c2c4cb098e2f3a4d7c7190e2a014c5888581135d2916096857501562b9452280ad0ab21544531c0a909d529862ac855109da02c42734a458e5202b4522495f92be24645314a45815215d438a834b06860b7c5228c1117ea2f246068bfd05861bdc528c4cb152929161a5834305be15d41a882970ae21c6c38c8f8518c631dc5f08c5918963094264827900ee298452f85e30afe29441ba8a449f0b15d41a18351052e15c42b587190e2e157c2ac834b1f0a2ecc53180950bf225fc7e582690c8611d41b0837913862f047dec7190e2a1bdc3288b1094c71c5c03b895f0d52298a7c2c91912be3e1413c8bdf099a31227c2cfdb182d2ece38d871700a62c2c3548a8e825b3e1409647fd8f2a1e7c3fe897917653e362d58f9c9f0b1c542b587171f031b3416e872506aa0d441a5834320193d7e25f844495530f3c1af49a19342160c5544f5b96a2001c5f84bd587860d7a0ebc71b0e2e) (ReplayFast.packedGroup 6 0x1b424687bc940b075c325808f00ce1c542b1855106a20d0c502841916e627fc50586f7052e269c6084a0583ae192c0e6806d011e019c2b1855106a20d0c502829720c210645058a71155f13841e64a0580da287c04781d7039a019c2b5871b0e321c5c2b185590aa20b5c0598ac10b52106450282330c862d9c27683c9130601b42b5835b08b128162a88563011e019c20c806d143e15ac38c87170e2a1ef45058a7108020f3461b84470dee190401a8a1b140a18946184a0b93ae0de638c871513fe193c4fd41d7839a023c38d871903ae15c42d4838d06f22b8c5fb8b7306da1ec441c87c30fea221e1c082dd168630421c0c56b0e2e1c541a5834305be1b2c55784bf17f216cc1e0437b8c9a29521bcc1d70ae215442b1808f00ce10640e6871506ae0d544d382d720962b8c5b98c11110a1bdc034887d20f202920ebc64b039a01b4047806706ae0d441a18ac115aa0a5c5718c011136075c505838105ba0dec1bc904b015a03620ebc375110e075a571c1f5011d2b5603680b315822b3e00d80029583192c2bd4aaf80da15ac541c7170e2a27de26f86ca904b203c412483d901e20f24c1c0cd000525ee38d871912ca27ec2c089f892db1c6438a89ff0c9a27ea04ac053143616044b8406d812a11dc036857906aa15c41a8898312da06fc008839f070925b6047806700da15e41a18355040a07344fb896d05ba25ea4b6c06d068615e44fb896d06f6023c0338355040a07341a58a2fa10a0b7a505c7190e2a226c0fa8c01181a304437b805315d216044d149f79306023c033806d0af20d0c1aa8205039a15d42b885590aa2269c16b84eb079a27dc0fa8b1b07f630fc6258c490dee3f6c4d749f7980230345fe8bf91822131c37b89ae933b42148304983811e019c036857906860d5410281cd039215c41ab856306a20dd41bf896d037206fc0f08003014600f483f80a912f741845d1496d811e019c036857906860d54102809508ee15d42b88351110e07d44b58c5f0f7a09d414b8171134e1de4631879f0b6226ea443c3510686300460682350ca61bdc4bb8c1120020a5a430c3570aa20d0c05481408ef7139439246b3a10a13aa04ac08f00ce01b42bc834306aa08142b883570ac60d440e481cd0d6602540dc81bf03c2004405180030ef625ec1f988608ef70d5c2a883430202050204ac6b307e6023c033806d0af20d0c1aa8205039a0aec2ba85710ef60de444d83fb12d630fc62783cd097e221c60d80951f5d221e0368579134e02ac443477b8d66023c033806d0af20d0c1aa82050e361c5444d896c8d67023c033806d0af20d0c1aa8205039215c41ab856306a21acc0dc81bf03c2004400180a30ef627644bdc379128f02e401e477b811e019c1aa83570ac615e41a18205039215c41a881b903c2028c0df801100063f2c0e6857506ea0df401e907f052e02a48308c0d180a300457c85f915751ace047806700da15e41a18355040a07342ba85710e2a075c4ec83790702300462f81f513fe1bdc3bd8c6287032b3c38d871913ee08d20ebc08f00ce15e41a18355040a15d42b8871506a20dd41be86b31802317c0fa87bd14160a5c37b89a718c501b62af8551070215dc24b8563011e019c20c85730ad61c6c38c87170e2a0d5c2ac8351069625ec4c186cd0d960b7415d84e9209601b45ea81d702ee070c2ea821102c217e42d5826900a6190c4a384011866304c3298f88928f0d441a582690e361c6438b8ae115c641d451741d78aa21c542b5871713061b3416e85590d9613a41ab808f00ce412c2b1841907921c6c0e486ad03ae226c434886b00d6246a0ebc5510ac6023c033838108321c542b5871713061b3416e85590d9613a41e481c90d5a0d2c81385770abe125c1ab904b00da00642b98bd506a2251c0bc80d701d2067c0eb4947803215442b1808f00ce10642b9871b0e3206044a3899c93ef267c5ac89ea928f158c2af83b116ea02dc01d406d8aa2158c047806708320f242bb85730e361c5c036817f02ee070c2ea89f715aa26a420085e3157630ca036c08f00ce072454186ad00da21de4a3806910ed260e2a88563011e019c1c084190aee15cc55781cd02ee2b045ea899115de02a45ba89b7046a178c4c14aef870215dc5608991155e15442b1808f00ce106438b87150ab213ac1e68a711fb6241a560c381155e07340bb817f0abe15442bb84970ac6023c03384190ae6156456084eb14f602a45ba86b315ab10046164a7b8e361c6438b871514f62b4456b8ad315aa26642c086a918c52b062a88563011e019c20c87190e2a0f344e18a7118ee2ace5798ad6955f25ec1c0834b068629fe16f8a4f803242124fbc7190e2a2b5c5698a4f1382193c6344861950601b6036806f10c125ee1c0856b12f607340bf8ac092f7269c2af8551070215dc24b8563011e019c20c85730e361c5c2ac82d709d60f34538849912f6070c2ea89f717aa26441088fdb156527de55789c118d925ee2af8551092e1c5c38a89d913fe27f44fb86a7132112662a8855909d6157c24b871b0e2a07bc4ec89911fb63d5a1c0c08f00ce0d0c1aa8a7f040a12642b587190e2e1c540e682bb15de11dc33e827512f61b2c16e906117ea0e04118497b8e2a1c6453f8aef08ee19f413a808f00ce0d0c1aa8205039a0aec24c856f06960b7c0548b7518b6))))) (q (q (q (ReplayFast.packedGroup 6 0x59c83082dd0abe154424b8aeb06860d4414b82bb08fa240c1e684bf0206041453a896708022c4c572496782ce157c2a8849712060d0c1a8829706aa295c06c8ae5001a07d40df897a9207059c1a18351052e157c2a884970ac62c4c826447d82ce157c2a8849715d60d0c1a882970ac610444818c2518ee09e423e49038ab21544273816706860d4414b8b450dee1ef403b889b10f2276224cc02f0ada1c6438a85590aa201b416b861309d612646198c2d186e2f346158c310dee1a1c2658b10893315442ac806d05ae13ac017856d0486158c4b38499079a07245b4841889331c6c38b89670baa01b416b802f0ada08ec12082430c260aec0b3835506862d7424c8fdb03de081417e815f0b6215a43fa87f71072208c3b8883b02da1af47ba8bed0dae08444818b3492cf15442ac806d05ae13ac017856d0482090c0b385630386259c41c87b109320f341f9904d06da0dc417e838d17aa26444d8896a92cf15442ac806d09d6157c24b81670ac61fd424c83cd209a0bf45a18c6313222a6c4b344998aa21564275855f092e158c2088b5d168a1ef444d8498934b023403849839f1215a413a87f50d0220e44dc496d84ea11dc340494f8e321c543d8877106e22b040b8494b85ba1b3a49fcc0d17ee1c5c38a855f0aa2125c5fe871f06e21ec441c878d0fa2111422084bf127e08bc15d89190d9e304249fc45f0e321c5c127864918121a1c48dc62b1605221e4af82bb1441221638b871505ba1dec367487d86da0e445768b4c90f311ec51d48778c52189451940cd805e1c6438a867b0cf2033453748718586132c5488ae7152521ae0178fe08f9700bc3588bf517fa2f2460087190e2e15642a8834b06860b7c60884eb0586132c1e58bb315222a4c2bf8ae714e630241ad860d0c811ce612a815a870300bc2b6417b98c6221c60d407380e605c2060c7e30e710256147867a811f00bc38d87190b4501b638b87150c3a2692018c4cb088900be01785790ae200c2017cae3005d00c604a806d015a316a017c0c100da023c03385630aa20d541a18419040a07340178a7116e62abc830402f811e019c1a18355040a07342a88563083201b42b5803102f602c455782dd070200bc081845d0192000a1c0c56f011e019c1a18355040a02540c587170e2a25346068c4918ee27fc4fe816d0b621a9c1bcc77907821e7c3e5402f868603041a8856f052e023c0338355040a282c38d87190e2a00bc43e887b0c9e294a017c08f00ce00bc001417b868603041a880310ade0a5c047806706aa08140e685510ac610648308bf7181a0e043978f6c8063023c033834306aa08140e681c90aa2158c20c80c1012a01b42b5871b0e321c5c38a835706a206e40df817b1f9607840ae80a30c8621ac83080b1155e000c01881f513fe27f44fc89eb06f121ae033834306aa081438d8c01180a302444285f9139601a443c417b812a023c033886118b5030604a806d016603040bd8002818301b4059809506aa0d440608571037e21a60088002818315442b1808f00ce10641a18355040a0d5c0e481cd05ae412c43880c114e20f24356808f00ce0d0c1aa82050e361c5443b806b10d221aa43bc71b0e2a21a448d40c190e2023c033834306aa08140e485510ac6106404a818b0e361c544ff89f9018221dc2b78c0d0bba3d2a43bc08f00ce0d0c1aa820500da02cc04a8351037206fc7be815d1396000c62e803113d5030643889a7011e019c1a18355040a192c57780c090e3226c1ab808f00ce0d0c1aa8205039a0b5c82581c90aa2158c20c806d0166025438d871906a221dc4a6856f037206fc0f080a3000621ec018887103ea3002438c93f00d221c42bf8878927f252c2bf893e929b07d4606487786ae023c033834306aa08140e682d7209607244d385510ac6106403680b30e321c542ac89e309da0f24356896d10f621f4326898310ed21f64a7806910f921ee4a6806910f5278e03680b30ad611744c1896d811e019c1a18355040a072403680b3012a15ac1a8824920f24142397c7190e2a1cbc7bf80768e5f19343298a5486f32b5460040c18aa2158c047806708321c644fd870b14160de44b689e313ea08cc06089cb0e5e224a4f1c7170e2a27fc4fe89e312da1aa46088a3f186d2bbe2be857a812b0254571ca6b015a01b2553c3e107912a862fc8c2e940b02cc535499f801e000a04ac08f00ce0d541a182050129221e58f8aa086f70dec51f41d78e36267c0eb85850b022a920ebc71b0e322b842c18aa6812b01b404780670e361c6438a83570392075c44385710aea303462f81f512d60dd44bd83fb18920f2455786ad209621a404a488783ae023c03385630aa2221c5028c0d0ade10645b9897b1801281644381d7039a01b404780670e361c6438b87150ac6154450f8a0520c210645578a7113fe25ec4fe89f915aa15bc2d48c3318ee31241c685dd0d4e3faa56ac08f14e201b450f87190e2a15ec6168c63187e177435383c10f8620e43d8877106e23e64560c47704ea19f2502c06d143e023c0eb871b0e3228142b785a9186631dc1c684010b6220aa443c1d7039a023c2b1855f15c62fdc606856f16e62e441c683b106da1ec441c87c30fea41e44434a05940a0a3c2bd4a0580da1c6438a8b0d0af5075e0eb8a051582192c1a88343052e01b400d8ff29583) (ReplayFast.packedGroup 6 0x125c38d871918ee318c4c8872f15a62764568858102e6266252ac5630aa210445194a058ac615442088c4b20be29524ffc17b0b72253c50285b900da31dc0bd894f0ac61544208855f092e27fc505899113b22954397817305ae29ea52ac5510ab213a42af8497189631644c88b7717c127fe2af8551092e158c20881ff2002312c4c8905f13b127ee30d856c929f158c2a884110e2e1c542af8351068630345fc8c110b660fdc03682970e5e125c30d86cb097e3dea397c72f0e321c5455945b98ac615441a583430d4616e44a789ff14aa114e4fd82df039a07fc20c83cd08a600bc2b1855f0006003c2b683b1089a0d82229c02f08a615b252ac8790b71291e38c871500a62ba42bf8aaa93ff05ec6008c0d0dee2f1c029494f8d4615444a78563082216e40bd89ff1466282c46b8a6114d528ce01781ff002a267404480c30895253e0bd85b90ac6154420889ff14661a8c1a58343129e0b7a51dc6bf20061f22519c17b0b72158c2a88411140a27fa50fc1e90395282e53883f7170927fe38c8715180230345fc86f707ee2ba434382ef181127f600c8fa293f7158c2a88aaf137210624a7c0b114d521f6145824c8b73253c35185630ab2154443e85b9003227ec0e681ff08321ace35983cc93f7253c2dc80190d460d2c1a18a2e93eb1c540298ad708022ad24dcc02f03fe00544ce8185135329e400145b98abe154424b817b06aa0d446008c0d0e3e1bdc2dc89a91f9606e243ec94f0abe154424b86a302f61c6438a85630ab20d541a8834b0686104427389a713722f5447782df015221f437b847b00a630ec2fc83f718a22ba47e5858113462bb40e0487d8b62315462483f7098e21f44f1cf6b078126e62b1855108221a8c1a58343151a270c53883f705be2e144d8c1ff14ad269e2ac85510d46139c2af84970e3e2fe41fb8a8c929f26044a7499d83fe00540c44981803241f24b5c5590aa21a8c2738715151a270c1fb82d718923f6c37b8afa929f157c2a8849702f60d541a88c01181a1c7c37b894f13521a1c0dc8f7d1811253e35187190e2e1c542ac855116062c1435486a715122bdc484c2d709d50dee03b871b0e32158c2a884111896294c82f837a920f221439248f58e4a2d72358c583130105ee01785590aa205ec47a86b1120e15b430a890918c6253c1e684eb01523d940b3817b005e23d435885510ab2241c2b686151212318c4a783cd09d602a461b85630abe0d541a18205173207d42008beb13d5253e017856d0c2a30dc3068c73184a158c2a8835506a20d2c1a183f3083226740e581cd039e07bc4a788390ed61fd44bc8c6d1f9625ac5f8499d80262672484c909175525ae0c78738921305ec01789070ada18540b386b10ab215441aa834312120734102896b079a25b626184ea92d707340f783f3129e20e43fa8b42921305ec017890711ea1ac438c87150576418405485b112120f3425f8f6512ce10045c48b7d1f1225b452349678e321c542b487f510721ec44a7837103ea11dc4b5490991ea418405485630aa2259a483c90702f6242461b89838e4a25ee16e81f69213241c2b18551082205ec01781670d62156448481f718b2139c62585b30122318c5f084c920be25ea048c355068602a40878091039925ee38d87190e2a2b7c56d8ad90b0217947a541f78e2e1c540fb4909920e05ec01788f50e321c5415d906105ba312c612905f0b66260a483c909185205ec01781670d6230ac2638c2d0ab2154435184e70ac610441aa8351120e235c5d98aa10bc63f2c0dc89ae920f2424614817b005e059c47a86b11856131c2ac85510d46139c2b184110e361c5c1a5834305760b7c4838a711702295c0e185d5185e2f2c0908c30920f30b42b1855108221c6c4838aa115b1242647a817b005e1ac44bd88ef8ab2154435184e70ac6104446b8a7107ee30545c289090ab2154435184e70e2a3f6c5e78bb30586178c54a48d791de246446b497b8aa21a8c2b1841106960d0c16f80a912f629c41fb8f65170925ee351834b06860b7c15d85b10e321c542b487f510721ec44a7837103de07d423b8a5712d714845be49078152158c2a884110abe0d541a88fcb03722fac0eb48f5805e05ec04ac6190e321c5404a477996561de246bc7170e2a241a2dcc053148617e42dc417b82f6235c05885630aa223d455789679eca106247ac16706860d440bd802f0ada187c14b8611143e1c642b18551082223d46258c2518ee318c639905f04f21a1c52a48f58ac61544208816702f6287c017856d0c3e2bac30885b111ea31241fb895f8ad21fd43fd88390fc61ec43e4890386da3f741e783bc91eb059c1a18351052e1c6438a86f7148601dc13c8c21182a1a1c47a48d791ae41840b3834302f60d540e68ab90409235e0bd8879805e126630f856c88fb1bdc029417b8abe154424b816706aa0d441a1847d09320a5c0bd8727920607320bdc16706860d4414b855f0aa2125c2ac834b0e4a13ac57581cd03de05ec0e58879184a2d745f08c77156e264439383cb04f203c481388d690f315442ac872509d6059c1a18351052e1c6c38c86ab1386257c43c8bdf18aa308c16184cb15222a3c2c08f4a80f702bc087807b000512660b3847d039a0d0c1aa8f67040911f62af8551092e059c1aa83510686126414b906108fa240e589820488fb)) (q (ReplayFast.packedGroup 6 0x30440488b9908021f22048c08f182201ec04a809102f61acc2f4876c811f01ec04a817b01221d8c2b185590aa20d541a883430fae106410283c9079a07340e486ad097e13ac15d8103011e062c80985b10fee100444d8f4b16f51fde38c896717fa2dec5fa8c091396261c573887a8faf004c842807b012a024435983f302f61d8c38c87170ab215441a5834309d60b7c0e681ef10d62ff45fa8c0910e22f22359c0130ab21544359476d80260d2c1a18a2f039902460bd80910eda30445cc8a0b0f911db61a18355012208142ac855109ce158c208807b012a05ec017871b0e321c541a8834b039a282c15d82df01521d8c0e485a10b460e3457681b71f9607843b683f106c6117c1b687b110721e343e887d70d0211dc2208bfd0f922e223ebc275046102462b18551082201ec04a817b06960d0c0488c111896417c43581ef039a295c16f409180f602541a5834311de130c16f407b8ac615642a8807b083202443eb87f710430f3452784ea8fef15442b184190abe125c50587f718ee2644502872f138227623fbca0b0ab21544273856308320d2c1a18a7f11ad1f5e4c0809180f605ec0488ae51342100438f87c983ea21aa048c07b06860d5410285510ac610642ac8091079a24240e6409180f60d0c1aa82050aa2158c20c855f092e02444c88a0b13b101ee017807b002a26741fe89b9047e000a03dc55f0aa2125c38d835106863d9c14b807b1822309463b899104f201dc5d78a5a80f70d0c1a88f67052e157c2a8849700f605ec2ac834b00262b3427582df039a270c38f83cd0bd307bc01783f31fc101ee01785630aa20d2c1a1841100f626741fe828b13620b7a03dc5590aa2139c2b1841106a20d0c03d82970bd20dee6088c2518ee09e41bd45e986860d4414b89a70bd20fdc6248a4d182917a62af8551092e235c589906080f715642a884e70ac610442af8497012226446258a0520be0b5c03d89d8812315642a884e70ac610442af8497134e25ac2d880910ad1177e624847b187502463fa88390ee2177c04888d71fb6226c1fb81711f7a31222efc7f7104620ec3fd87e30f9216c415d82d71fb61afc37b8f49189114862f485df00a505ee0bd8baa83af0f7c1e4417b805e1c6438a81d702f6185c51242fd83fe005404441f78b6210047b0417b83ae05ec01787190e2e1c5404a82fd0c2a07dc365867b0cf20aec25f827508ee0a545fa8faf17f90bf617e852108ee15442b184190fae31645cc8401124e0dc425f87b110721fd42b485b3079a312a3ebc5510ac610642d88821079a12fc2b487f50ff620e43f187b10fae0dc42008445171120862d88a0b1ec11db638b8c171842305460f84c70dae2b72290c1d70eda14823e5c4c7124d1db638c8715052a19f2290c5510ac60bf420c81d7012a05ec1aa834318222fd45fe820516f616c420081cd0576148423b8927097e131c1e68bf88a431c6438a852085fb075c01782fd0b730a544ce42fd85fa075c04a817b09861f2a17ec1d7012a158c2a8834b0686104417e81ff002a073404482df08a7040400142fd8ab2154427385630822075c04a817b0e361c641a58343180230445fe8bf9098e23bc1fb8ad915b60b7c2c080a905fa266a04ac02f0129075e38b87151332075c229861b13ed114e0eb89eb133216e40bd85630aa20d2c1a184531821075e4cc876d079a12fc41081d718be313c5c682a388022d920ebc9990eda20842dc883713fe157c2a88497005e1c6c38c81d708022e245cb847b13ea178c57e90150545075e4cc876d104216e441b89ff0aa2157c24b8bc107920f3401783570ac6157c1aa872f03ae0ec400c83e10ada000c05186c9016e00ec0b981cc906f16e40bd8837182120863b689eb0b7205ec4108a33106f26643b683cd097e157c2a8849702f600bc38d87190e2a3004606871f17fa11143ea880f0ff215b43078c090d0e15a457e85dd160920864dc8c108edb157c2a8849713d600bc38b856306a20fcc20c893f03fe00544ce8185039a072413a82bb13720e0430790130eda306c62f8bd5189e3174118878d0f2620e43f188210fae196443b84408edb26644f5855f0aa2125c2b1841907e624fc4dc81ff039a0e0436483cb0c1e00bc4ce8275057607240e78015030a062c5038837184631c41188f890f2216ac4078c690eda3f2c39c8bee906f11ec41b4a07982e314c1188f890f2216ac4078c510eda3f2c39c8be8906f000c13a871b0186020441b8037174e2be47c485dd0bd6281a49fc9eb02f6300449f8bf493d700bc24c817b0b7201b460885630aa227ac20c89ff9732100453a49eb805e07fc4ce81cd047e112a4ccc5b902f600bc2b185510822253c4cc8a33141627ec4ff41d78e5e1c6c38c81d7148e05cc4ec89eb0c9a2c5a4ffcc7718c6312c2d98f6f07820ef425f83cf13fe2af4056845c93ff1c6c38c861120ae31cc63686870bf22b824ccc17b0b72253c2b1855108221c5c38a855f092e29545058a7513320b7436781cd097e27043978c490b663dea4e0c17d210926662dc817b129e2954505899918aa31245ef85b309923dea4ccc5b90ac61544208817b129e27fc52a8a0b14ea1c5438b855909d21b3c15d855f092e1cbc13a899908f6305c61d85b31f11266638d87190e2e2b4c4ec8ad102e6070c4cc89c10baa291253ac55f0aa2) (ReplayFast.packedGroup 6 0x11dc40b4a0788de0d82502c19102dd136615b869c89a7134c26c856693ff0e741af49f7879e1d4a4fac6d10de60cec38449eb900a1fca4f0c46f06c5276630d845c939715cc0d48283030d270e127822c93830fdc49449b98866181a4d8c42d0c0d269e1e089a18fa6110a4cdc6f50cb526660038cac932317e42c5480b8992202a4c3c3af06c1260622f844292f30074484496b873e0d824b3c399070d253e2b8839d070d25362178410927f08347a749098ae22422438c569138e21c23b2c765067124261ce838890270834409836108be211247ac20d06dd23be1b0835f095214342b348db84aa08b246bc1911e9522161c6845f06c121f637a86cc90f70e34416c82d06c121e62218877879e117c1b14871879e20b41b1486b8d0e18ba422c7f90ad120ee1af8363071a20e622f836f106f236c2204835826a1a22416c45f08810b562648f72859b0b3416a482384ca06740b1482187e624a240fc43501490b5616a83588a2f1b042b643058a2e0c14091481d800a34b240bc36110270e341b7480f89920e1c1c483f308ee202e1e087d30fdd201e18186f290031874055887c8fff1a1c4c488750cb11fee057824a8ff3271c22047f7871a2aa23fac39f002200f23f8c3d107791fbe26484448fd7006c84247e987f20dc23f3c8150f5913ee2d98f68889f10943f44149829213ea0a3c147089d1f9638790628fc7051c7ff40e1894203823a5c70f0e950c36388830c8fc3051c4f047db8e32414a3dfc2af201d1bee38c901a8d1f1c44347468d8e221a3208cc1470231046e0a3811a8dc71c3437d468b8e221a2a0a5c70f0dc5026e0a5809a812f052c04b46018e26180206ec14901b9036e0a480da8dcb1c3c37246e98e1e1ba2370c70f0dc11b9e38786e68f3f1fbc3df47658fde1d923cac79f0f291d563f187548f9f205c3e747bb905a1eea3ebc8450fc11f3642287cc8fab203c40f47cb9046201a3e4c83910011f0641a881c8f6320d43ff45698ff615a22a4c7f10a911eb63f585488f571f9c2a447a98fca152219cc7a906711e9e3d38338825f05140974131828a04c204cc14b013104ce0a281328f4b1c543e0463f8e2e18fa3d0c1530fb51e6e0a9879a853f052c14f47918e2641aa3bec01b20b51dee15790508ee30abc80940a782a6029a050c153014102960a980a48147054c051411d829e0472304c71b0c11181e38d86068c0b1c6c30246038e36180a074c15101d11bce38b86f28d431c6435047098e2a1c2234fc7190d3d1a7638c869c828305340a047078e2a1c1a382c7150e091c0e38a87028de31c5c37846ef8e2e1bba376c7170dd91db60178a168ed70c04813472f832e0ce43d28727905a1df238fc3390a9240b43d546b389920f02340c38d06d917a63d083388bbf09e420a452186721eb43d54453831e297220dc09d00bd10562b487f50ff220e440787710f2205bc0ab822c82f711ec3e541178ad23d4c405408f8836153c20a407b811e01ec0bd848f022d023e03d802f13f6023a04ac5b30b563102047c095011d0dee2d983bc812b27f403d40918b622a02047c07b005e023c24c8aea811f01ec2b1855106aa0d2c1a18095011e024420c8205155e28b21abc1ef039903361368164812b158c2a884110122023c5728a71012a05ec2d8834306a20a5c55e80cc842318442b640cd805e1cbc606894d1fc102561a18351052e0dea048cab900f5023e43c807b80f6023c30a80cc811f2eac2b18551012a114c20c83cd097e023c2008521171229245cb408f812a01ec2a8856308a610641e684bf02f6023c1e483df00da157c24b809104ea0d5c2ef82bb1f1216ac10885e88bbf00bc38d87190bbe07322f4c02f0e361c644ec85df82e6168a1abcc2316ca305a048c4530aa20d0c1ab809500f6158c20c83cd09ca0504047855f092e05ec0178019012206ac0c34453812a01ec0bd808f005e07fc1fe81c908a61b242b644538e460d541a583cb06d30f7c1f081ec812b05ec04787230abe154424b807b00da00bc38d87190ac615642088a551416025427482dd0e5a07340e581cf0b42168c1c6818b02e61cbc6118c7117de1ce41b68f5d0ed50256047807b00da295450585630aa210440bd855f092e00bc38d87190e2e1c541ab83430d9e0aec16e81410b46204c00c809104ea05cc4ec85df0b660254082cf89182d025623d8a0881230d5c2af835101d2035a047c55f0aa2125c03d806d0ac60d441a18297011e304c6198bf704f21c9403b888508221cbc7e285e30c9a2aea047c07b00da0d0c1a882970abe154424b8563011e024420c83cd0ef630345bd84010e5d0246047807b00da0d0c1a882970abe154424b817b16261c94606871f17fa024425f84450faa203c3fc8a8b0a4215a2048c06d17ea00bc38d87190e2e1c5436786cb079a0aec30783f30b4230241c683690f6220e43c687f51f2225e45f18fcb1809023e03d806d06860d4414b855f0aa2125c3518355129e23d416e872680f72eac2b185590aa201ec04780910832208403d808f02f61c8c017835506a20d2c1a182950032061c0d58f5b005e1c640bd871b00f61c5404782950b420e343408477012216c45058522812305ec39180950ac615441aa834b068607fc00a83fd03920b7c04884111f7607b41f08003020a0f2a048c01508a60bf2047c17b011e))) (q (q (ReplayFast.packedGroup 6 0x74102446782621c6c38b886d08cd17ae0fa816c8bc300441c4413182620e022eec1e90391163601b80a489f71dbc3d5445795ee1c6c38c8715163111267f381708537131c222413180f60f4c38b871b0ba60f7c0178131003a061457285d50ac615441aa835103c607041cf83870712105c0638f6284773e5411641318e2e1c6c2e983df0262187411d41318e2e1c6c2e983df0262185411dc23b0b6616c4625423b8e2e1c6c2e983ef07be115c38d87170baa2d8c0f1800917cd04c638b871b0ba601ec1e983df026208ec44d83cf0e320d441a18297053617942f5844909f630545fc8c3f04f21a1c53344fb80f61c5c38d85d3079e08ec09883df07a60a6c44d85eb1251115e38b871b0ba608ec44d889c85370d441a182971136014c52180770bc2006c14d84499252312214dc02f0d0e15a47ce89891eee20943e4865508ee0e241c6858d02d20ef45fc413180f60f4c03d829b0c2611243c3860d0c22183c11d871b0e2e17542e983df07de04c400d8028826315642a884e70b6e2c5c09885e50e360d541a88b350dee30346248169098e26ac0f181b88263179418a871b0e2e158c2a88a6914a6297c20b851b09ee1a9c03386e118962104264889917c204c409a8924889301ec1e9802f00f600740c28ae50e361c5c2ea85d30e32177214dc23b11361c5c38d85d3079e0f7c5868c4484771c6c38b85d50ba601ec01787190e2a08ec00e8ae5030a0f4c1f7829b00a600d450d802909f6317422b89ec85370a6c38b871b0ba601ec1e9802f047600740c28ae50baa1c6422485dd8bba0e7c1ad89f30c9117760178a6f0711112603d802f047600742af855908ae0e241b0844908e9115e38b871b0ba60fbc5b5807b073e289a14dc02f00f608ec00e818515ca1c6c38b85d50ba61c64311829b0c3219c43b8838906b6115c50c89d10c52280a22bc8bd0bb90a6e31187170e36174c1ef807b005e08ec572801d05360a2c22b45dd9636280222bc02f0ac615642a88621163e1df40568389082e0d6c26184568537188c38b871b0ba601ec1ef802f04762b9413a801d030a175430d861d0ee217746248c230b661ef47c482bb053517761e9871b0e321c5c4b48a15143227442ee864d0d0e18a42b487f9189d25a61e983cf0e3222f44b486870c4e30fc62789cd0b660d6c52749698e3222f4017871b142628042ee835b1f3a0e2441284770cb122f6312862b139d13ee311862713a608dc3b8423b8e2e1c6c2e9807b09f625a411d82c100f61c542ac855107be0f4c2738a1120d20f4c38c87151436014c1aa8351117908ee38c871509f6286c029807b06aa0d4411d83d3117a317a11dc9690e321c5427d8a1b00a61c5c38d85d300f60d541a883df07a608ec52188bd8b0215fc4b88a8b13e108ee38a85590aa2184c30f84e7142208ec5328c5284771c6438a8a1b006a189c34389d318c608ec45e44fb89f625a638b871b0ba601ec1e983df0c2a183c1e7896913aa30224b4c9d5181a30044b48bf893ab1c943dec2dd039913ee38b871b0ba60f3c03d87bd0c32184c27d8c7718e60f7c1e98c4b18c625a62d9868715ee24a227dc7bd0c32187c58b87170e36174c2ac85510b621bdc1ef8c4909ce131c2b48f7709f51ef638b871b0ba601ec017835106861ef43c38b1f052e0b0400d838b071225a438b871b0ba6158c2ac855106960d0c1ef841709ce130c16f8fdb13ca1aa4507496998220f7c1e9839f1896318c5a885b311ad1ef603d871b0e321c5c3de8477092a12345a189dd13b6277c2f18a0d13ae0dcc1e98b2b13a91ef603d801b0e2e1c6c2e9802f0e321c542b185590aa20d541a8838b0f7a19f41c48c77181a0e7c1ef83d3169a06fc20b8c5f0322130c276896896871c5c38d85d300f615642a88477092a123458b8b350dee28341ef8c4909ce131c5074b35982231dc13c8c24941b2c5c38b871b0ba615642a886a707be139c2228a0d138e2c12595c57f18c52c7e338848d0c412c6e31389cc962f315437b8c5896270b5c0e64b0d8b6624a2582c5dd0ad12c0e24a867c95cf1aa45734afd93121f242c64afb87ee16cc4154af99fd20ef2577c19f15dd2bde44d871b0e321c5450985e314352bce1f283c895df003c0c2472d98ba1cb46314aeb855a1a7a574c21b0c0d2b9600e818895c70c9c0a0403980720ad40744383896212a41c14ae187360d8256fc5f913d6171a56ec6870b112b6e1c685a495af02240418ad58432029a569c3f707792b4623d83708bdb17b432d4acd8dca2b063b7903e957b058c13a89c2957709e40b745c1839e059412783cf0b822ade1b1845f0c612ad627180b113b12ace1a3834d04d92aae17f826c95430bec10a83589537067c0b04a178da61b342848a16952b2f4c5e8835882d709e40b54a8d84f208b2545c39f037d088611086069513093c0b14a819f3a3e1c4c48f5114f309e40b7818b14f129fe7ac85690f8a1edc4814a7b836a058a409c47b102529e64e1816294b715cc52d4a7588f60dba538c42d070d296e0d0818494ab0abc0df4a4f9eb215a43e289c7077a11041f98477070929361318248949306cc523c26502c5291621a87a0946702cc1264a2f88ee3d3a192c6d10d9a0c943d24a2d8da61b2c17c86f2944b06ac0204a1785fe1bca505c2ad0d392826059824a92070fe4481481788aa) (ReplayFast.packedGroup 6 0x21d6057810e906f063c416c5af1e951df63e1873500e11b6e2668f728cb30a2c0674585803a061a291c1cb07960aec25f86bc89470fcc81e44578dee27ba1dec4e107950e4e353893c85df16bc49442578b5e2702097c5f907ee2a9208cc58b0f92262204ac47b108901b6326852280ab01ec04a802f0efa0154036838d07e602fc6368c4b0b5e2aa449440fd803a0e2204ac05500da316405f8c6d189616bc1c68f9d1f7200bc00d838908ee20b2036c09500da16ac4b480fd071a158c2a886b108ae105c00b871b0e3217e401785590aa23d644c48b930f9240f42c481ef03161ef40c2872509d22f245fe84c91611025603685ab01fa0e3401785630aa217e43588457082e005c1c484770ada18547ac898918922e4c3e48875207a162432c81ef031605a40c28bf880db0e340178119003a0e1c05f802f0ac61544036826b082e0ff460f8189012a0aec55f411981fa0e3405f802f0e321c5c38a835106863014392856d00da260c16e860f0c361ef460f8c6912fe0a5c36781cb18ca31440f78fd514da25dc25f816b0ee21ddc51189c70c56110a07ec055025e16ac36d80fd097e15fc029825700aa16ac36d807b01fa15f41c6835506a2312c60885691eee0bbc08c81bf07e627dc1de42ef964e15fc029851b071a00bc385898d09ee0bbc5a880110712010405cc0b900050bbe4dd8fe7094616141c987ed1e9605bc429831505dd095e01787170e2a15b4367806d0c1e185415d82dd04ae1c94606412f817e00bc097475783ea3d2a36dc07b071a00bc00e8387071209ac53781888db3192c37142ef8c9e1b8a135c5630aa207fc20b4175801e05d212bc6870c9e3e246104175833e010207ec055017e00bc07e812f98da15b405f860f0c2a31943438c6881fb15fc1c685ab01fa20da08cc02f06aa0d4408c40fd8b560e345548f7301f904661c3801104ad03f602a8c4b0afe0e341b0845f01fa31141778f9d02ea30ea07ec45f005e1c6438a86230d0e189c62486150cf619e423b80fd18763f2421f40fd8e361c5c38a83510696111c3678a35046609b202ac38d0d4603f4029826b0b5a246435486a70db21b6c36b87f702320d843ab812f1f3a3ee422f82ef00aa11dc21f8f7318750156029802f0e361c6438a8af50c9a01542218a1c8eaf1a8c2ac855109ce0bbc097cf731889046602980bf0e361c642b185590aa22c2454b8ac509da03fc08183f101d624144ae8045062e149408c8757113204ba48cc26b0b5a03f41c688378fe6201455485c290432c2c48c8a9888cf013443f426b81fa02fc38d87171882119c4108b0b098e314423e826b18d1208638b87190e3603f42338b1500a61a8c05f85590aa2139c4108c690d0e19346328aff0c2225c432048218ab21544273838d005e1c6438a86170cf225c41b04467817e31042da80fd00a600bc38c87150d4e01ec23386f718d20b0462889bb1f3a1e547dc8655183e18647e886788cab1a9c35480bf0e321c5c573822f18ca093c306864288cf01ec05f80530d461c6c38c85590aa22c2427382c108cd03f607e838d0afe17e403d85b5017e00bc2b1855108ae105c00b838908ee26247ce88751f72195463482c10536314232ac6f70ca9115e017897d08ad1ac601783f312fa2bda2e4c3f106bd119e37b8c6884d70b0403d423593d61722098c7c10fe503f605f85f9188102fe38d871702623eec07e838d106e208461f826b189617540e180bf046a26344db86a90d6109ae017856d1f762084233897b189201b460a8fcb17ce20dc61f80fd0e320d441a5860f188a09ac3438255017e3d344ba49ab84f228fa08fc011023d208607e838d06be0f3c2d9807b104226aa4d6c18f02d926361c687190e2e26342c1857f136926ae07e838d026200bc4bec671070d20de07e838d005e1c6c38c85a081fb03f4355c3d300f503f607e8bb682eb3ee422140fd906e287c7dd86ab12f6119c7e5857d017e03f44be40bf9f9601ec7dd8131005e158c2a8835506a206e40e081ff02ea0e7c05f497b80f60b042ac855109ce25ec274498b87e628fa4b8c5590aa2111c27346ab8d5625c4233813100f619c42ac843b1f76154484284e892fb25f45f9480382da3f9c40146ab8d563f2c4e48bf303d225f60048b6e92e31aac4b88c5912fa0bbc639497d8d5625c462c802f09323f2c5f98c770d0e188c2be871906aa0d441a58343184a09ac12a898b18222cd40dc8297031e25f24c5c7190e3628dc38a8a3d1f7604c42b1855103fe105c2f18a3092e315f438c835506a20d2c4b48c5512e2314c343807b1f9601b45f4826b182e0954515839f167e07040c9897492e304c438b87150c1e27240e186cc92d3186c1c0492585ba287a436c18b151103f64b480fc8d5704c403d86ab0ce2000a07ec0fd123226ba41bc1310e361c5c43646ab82621c6c38b886d1f761a8c530800100f615f40988a1f20ca249408586ab106d25a638d87190e2e25a448c86a715322a742c0898a92d31c5c5d988bd0b0226b43548984917b1c6438b8b0f0d522a42355c6ab1f761bdc6248bdf099a2ecc2f18f7a906f00a445e8836924b000403d802f10c201fc062838a917b1c5408580fb15962f6a44dc117012120de38c87151622246454f47f9906e0dc23c3c61b150500d601a862b15e111461c58451079919c61aa8343002e)) (q (ReplayFast.packedGroup 6 0x111402a847708f20504102838b04860fcc17082511f9e18a42f985f512c217ec2fe830b028a1c7a121c0290c1e24f401787190e2a08b413a86530ca2061c3b88a3c847f1c5c0148715006a0aec36784bf0696110a01ac029005e014c2b6860f0f0e02fc2af855904861b241e68475047e2eec38c87150b563e347c48f870ca6194401a822e847f157c2ac805300521e1c017856d0c1e11d403d823f06e60d8211fc0bf047e3e345dd43818ca617d2121c71700521c5436784bf00f60734338802f04860e2c23b844506973ee47c6847c84871c5c01487150d9e12fc0e681ef07e611f42d589890ad23e2440489c70bea194c22242418052014c38b871509ca252a11fc7190e2e3e1c7dc822f088218a448d4195817e3f4a014c05307020d541a1802900f608fc1028559032a187c2a88b1309d6073412183cd2062157c3098fc0847f0654029807b081a005c39583cc80ab01ec029802f081a005c02a419580a601ec1c0802f0ab215440ca840d002e0f34228896c832b00a403d835506960d0c10281cd0fd60b7a05ac1f5144100a603d8381005e007401481cd0312061412089a880ef0f841e5402980f60074001838106960d0c0148243032900a611f843b0ab21544531858d047e014c0e5802903fe218403b80bf0e2e0d541a583cb08461ab48378563021607b439180b509960d464828958805302ac11f843b0ab21544531834b068606541c080530796163411f8351087618840ff807b003a01dc05f871b06aa0d2c0e586ad20de158c0f680290e461aa43538a8f0bf22eda2b1cff500a50d462c683810c1a0d4403b86d717790d461c0860d0efe08fc1a880a9184210ec03b87170ab215441a5834305be2f6c27584cb05862a4a211c71b0e2e20821a8c3810c1a1dfc2c681ff06a20d2c1368ba700f61c6c38b856306aa0d441a583430ed609545cf872302c605945db819f03c217e4052842310fd1dae38d8717147217e41e98bb6847f07fc430858d00f60e0411f877f0c1a185c62980a900ee1b5c60b80530e2e15642a8835506a20d2c1a182df152a13ac0e582c307962f2c49d876b0e4b03bc476423f978201dc11f80ad0cab0f4c627458d83fe01ec00e80bf000621842c680ad18a11636055834b0686065405f8c1f03961c9448c84430fb21e54054843b00ee02fc38b85590aa22f5c275858d058622f454986f70caa31a248cc0bf183e10ec1c080770e2e15642a880a917ae13ac2c682c3117a2a4c37b862518d21834632472580ee014c05f84bf09960f2c5eb906f0215163603b80bf17ae0b0c05f8bd700ee1c542ac855118a213ac528426b93ce27a435389e4818f0f844a240c58316058a03bc6ab18c601ec0298077079e0f242068b9907e602fc63685ab005e15b44dd8f590f2a2e4c81e81ef03ea073460882bb003a062413a82410462309203bc07b00ee0f4c631407780f6006c7d180bf18da014c03d85ab005e31647ac856915be2e4c4e381cf039207bc81e83f300ab0f341c584bf1fa1014e029891900aa02fc2b1855907e200bc2af80ad0ada183c4a3405580f601dc01787170e2a158c2ac855106aa0d2c05680a909d21c9482486cf057601541c3838b018e03145d182fd0312061c0e1858d00b501560558ba700aa11f42d78ba3157e09aa4b4c525062e41124aec9890f9226424a3c47506c509ae03b802f04d60622488c8f3128603b453b490f8162138c08448a191422444078890e910f111c274476d813a00f2029c0531789193616e81ca88fb02fc5dd405380f60f4c02980ad123108fe2fc847c820b06440b6405380a6313c02a84c70b6a1934627405380f6014c3f58fda80a71564351855109ce01542da8077017e1c6c38b888718a217e4001805317662c2c58b82bb0dae314c3b68275047e0412443c0550b6a193603d807700aa00bc7ce8f591f9a3ee43e2844508ee0e2c1f9887707710b061fb8af880ef006c03d405580f601dc05f802f0ac615642a8801d00aa0e7c3a98389070e0fc420b809d128e000a02ac3d3187e015405f8c410b5601dc00e802f16760b0460a8f9d0fe63e1c3d889910316064c0c38abd17cd0b0659d864d188a0f4c61f8055017e31042d58077003a00bc1aa83510efe184c7be8c4917ce07040c9818705822bf2326c0bf18820f4c61f85f900aa16ac03b801d005e3e743f98f870f6226442c3818b03261a1c0c38be7189209d43bf816313863052160cf9d1f0e09d403b87190e2e1a1c6228643049e08b41458c1480ef01ec03b8017058207bc05f8c41005e1c6c38c864d0b420e1c61f83f3022f16ac08b464d858202fc62085ab00f607bc5fc802f0e361c647a5818b0b4630fc0c8839f16750b0603d83d317f202fc62085ab187e0b04624896904ea0a3c60a8b4903990b0605f8c410bf2014c37b89d51895045e08b903c80ef2fe401787190e2e1c541a88343127a30541608c4b0ada1c944c1860f0c360b743de8c49052e311461d86cf03de09e425f817100ee1ddc3ba89c71f0e1114221822d0c9a3e2a160c93d182a01ec5fc83510686221c1608c49052e09e44ae488780f62e1449e801b182a2fe401785630aa20d441a1841703ea0e2c4438495052d221e2ac86a30aa2139c4b48c4904f2221a4b4c7190e2a2c0a4aec07700f60b0437b8c48927b02ac48ccacf00f5241654980ed1201) (q (ReplayFast.packedGroup 6 0x156c1a486a30de22be457b8a7d02a621bc2b283530c0e2a3c109814d126a053c4738a9305e21a94292831702a2225c386855302862bf420c806703fe1d945208aff0dae26ec2248c0695ff319c6018a21051e30723b2c2990eca04ca57ec14d06a60d040a8840d040a2bfc36b8afd18cd2bfe0a6815118de2bf624a829501a52be60a6814f0d6a1aa41a84af7829a053c35387258e4a24ea57ac3e1154e0f2c4f9819506bd28ee2d982c3099a2c1c37b8a3a93ef27dc05f4af1865208142bb870895cf08540f6450b8a164122269c50b09a52b9615884b501d118960ff8184893f127c312868a95bf016449e421f856618f435040a7843e029a56ec47108e602fa569c3df07952b3617d8268959718543694ac5879610a41e64ac38c1e1bac3684abd8a0e0fc2554c42d0c1117861cf85e0954b0b5c0e54aa184c6184c3234a9f840207ec03d4a9d815e092c153824c878f0f841e346bb8632059435d81628ab310a430d82cd0c3627642ac845a953311a41b04a978b561fca54ac1d70a520f2a545c60f0dd62a2636886cd06521e92541c33b05a627144da4a718ae20e742d246818d020d7a537c5b11e9529b6131816294d316ac56f4a67819e034c00d849688af16c422b4a658026020a531c14d02a200640548295019d298659e83911899297e0a981510075294e0a9814d14a3005c206808294870e3401e40bd829a054405680bc947b1b5c11a4a3785e21b9251ac6910b4d0b1e30e82c70d9928c6155818694570abc1538186910f141429388868247041c2858122944f0e9400883868c6b168c2d284b7056618d434e861904d9288e2d98ad2943b0a942538a1b81be2b0c04c4a198956125a50ac069062604ca509c2a9042e05cc0df4a11854a1a2a507c00d01b1032e059861f01960934506c31d0282122450640cb8c3e02cc19180cb02822836296845c9407132c2214a0187c20d7a4fbc4b109520e2231fc2ff0c7d27ce20683c893e30dcc4c6835f0a1a0d824f7c87f14e218224f6c21b0bea21fc2c649eb8aee405a4f4c019052206224f3c21f02c1277e21c80a493bb14a420c479b830e0c84153802882eb003c0ba82b102c505d601d879b02e9276e37686f30a96142438486d293af0cac29c8140830707640c149d5838620824e9c1cb039a077c0ec81fd00f527460d082b302c5060e0ef85730342070c0c1831902c60a9c03d49cd83c227324e7c1e30bad27360e481cb0686251a4d4c5131351272629586c70e092716194831f0399270e25b84b306c119661908658936f0ca43c349b58d9e26be369860f0de526a61b586f1134f0be40e5498393060f224c8c527017e12ac2548360931b08fc2978361095202fa4c1c36307960d7c25885290a0a10ac05f497f815239b21c5c3c9079a0e1c1c5871b8a4e1c6a4bec435014d171e2fc85c692f7078c2ec45338a662b8a4a3c1e103a622f44a3816492ef131c4d3497589f61b924b8c4c70885252e0e581c902c2059448c82f31295251e179894692db0b740864961839607244a5c31b128f085c03d493d8a2a048a48dc511024524660b282af02c1241e0d8816091df06c40b148bd83c2074c15781648b1b00742c6487f886e1822430c19f10c11ebe3d787b1132121860b082fb02c520860d081608fa700741c547bf83be072a3d1c429082d12b625686a08f0f14d4384477f856a033a3b8c00f034e06023b5c57915c900e625c80388e5b167c0e0472b88f6202a391c1cd05ea072238dc4ab04811c661fd83c08e2f0f043e984448e2b079c07fc2cb039501860f48a1f00c20bdc07f90488e170f741cd80be8df715e400e81cd030a072418c86bb85521ab2358c1cd03921ab610e82f500f51aae26686be8ce3060432cc3190399188600a86208ca7054c0a8800f0ca519560a681510cb1194e0cf803a8c53054c0a6862183fe020206bc57501ad17f630f84588bf717542eb82ff0a261bba2fac42d043618222c6c579070d161e2ec85678baa158e21986088abf10dc30145598952154629780be8a8b098c12344d386024122251c0a708fb08640e4447994161984335856c88c712b434f44618a7e150c2a286a906162b32228c0ad091e185c22c4423856e1bea0ead02903a90f4e0e681c905ea087c0f6436b860617443784359897612bc33e40d7803612541c540d381a6000406b435589be0f2a1a5c3ef06bd0d0e0e4831b03950b36283850d08b509c6031805d043e0292014c029154109be01488ee84a300a4269424380520b32120c0290f4508fe01486ba832b00a44e2414580521efa05fc0290acd01ee014835880ab09c41a2826e80a711ec1b540358c12180c10d802f83ba0722014c05300521e1c03d80350caa01ec0298029120e1e1c01a8bfd003a02fc62885ab005e15b43078c530c2a31540ca868713121f244048add0b0e062c1c681850d62015201ac029005e15b430a8bc1005200bc2b6860f00f61a8c05f803518ca051436481cb039a073c0f7823f07a61cb211fc5ab00a62b7c4c483cf1012128c1e44145805200bc029856d0c1e02fc63285ab079a0f2c1f983cf0d56317456f8989039e20240e4805583de40f201ac035127a2e9a01ac035057608fc23e846308c21c5c01487150d9e12fc03d81cd0ce207bc0e58241005e15b438c870b0aa20d541a185ab1f1a26247c38fb91012) (ReplayFast.packedGroup 6 0x1e6436e82e905da044c51489bd158e007c012898502ba1dec80881c08f33054444b815310de053449a814f062e049c189830f01f628744f28a410d1a007c0128a1313091b7610987988257084c25382a505e21b74095879986722a8c06e46dd8a06109c0a440e1841205dc0a88897029e239c0a9886f029a24d41358561069e050c1a4855b0f3203841508299053a26145208a2904f6199c54780fb084e149436e86f30d3a108c482864b14e6140c25289688dbb054444b814f11ce053449a81430c4618f431d8a85120a13f42508974841305dc2b283530e26081e3038a8e81c305dc4298799040e054444b814f11ce054c437814d126a09ac2b0834f02860d242ad8353067240fc3a0841f154619943b7872714e61b744c2802501c22a1410486f30d4224142be85990a061d2c0cc8a8f02aa109c2de809b137a01140f646dd82ee214c3cc820704d61b72429c14d126a053c18b830f01f6199c5204799829e05dc473814d126a0d242ad82e905e228a458589048dbb054444b814f11ce054c437814d126a15840a18339207e2a8c3b7866514e6108c1048a8509420372332caa3094a1cb2104c6230c72241428186e4840f054c437820f0426261413d8a8e82ef09ac0a9814d0286053c224817701da0b9443182070a7a150c29f84a109361294253895112a625044ab820904b603ec196849f0a42083c109890d0f32255224fc561029a0a8414e890d123e18f4211432d8ac20d3c0a68855109a1b8c325869d0c4618e4480425b8aa60d043328708841305340a783070616248c33380fa840f05340bb80ed02a6218c17284490286053c12d890d004a083c150832d01f62c244aa8713084e127c18389230cce255c2c08ac70542083c012814d029e0d241a980450092228406f81ed0e9a05541038208893f0a8436e432d88920a840a9814d01da218c17281430e1a0c2c36e425b829a05dc076815310c611241358143029e0d242ad849f04b60cb414c82a5053a248c4ab891f04f62554213866701f61be4325866d12a6147c37188530fda1a94585c63b0de51be60a6814f01da199c07d815310c6109c172856102861e5c50586a512b21b3c3118c750dca212c37c87ec8ccf154c1a086670e11096e0bb80ed029a053c12d83070616248c07d8b0b161f154c1a08b029617154c1a4855b06821bc437987090cea4052581c7090e0e2bfe30a86d084b705dc0768153029a218c2b2835304b6084c303895492031b944ac48ff8e821e74417425b828605dc076849f05ca1d043ce844904b6037a417c02101bd1e662b283530b3a182a396c02701bd127e0a687130e22255413d895684b705dc0a680ed0892054c010886282ef11241a78153029a050c0a783490ab60d4c45a885b0612127c48086f30c4605dc31d863911a223e4170829d09422c8436e88c104f623f410987410f3a1e6406f825b003e009c0aa872d11e11b76012820f112905de2ad8349029e127c48086f10de6183c311814d116a0c240a9885b089215941a988ff054a129c36e860b11fa084c2138b0315fe0b8c17082bd118a23442b68177118200942c0868f183220bc131899703da011404d4177869e0d4c0ae81b902ee073257fc14f02a6216c10984a7054a1c44311855302860d04290883315fd2c0e0a7849f1202156c1a489af935e1bc2543c60f0da51b762ad83490de21bcc30786d30d1b154c1a087630e11127e0a6814f116a0c240a9885b089215941738a8711fe0a94253849f0dba15f458186d50d9e129c152870f0aa6050c1a0852110661a3236ec2a50e1e053c0a9885b028615941a9860b11fa084c19c8aa316151a3636e868c9617129c15280dc95ff284436ec64b0e11127e0a7814d04d6154c2b28353068231ac24f870501f61b742be860b15fd1b760a6814f116a1494387815310b6050c58488fd0426109c290871f10661b743474b098aca0d4c303449f8e1e053c0a9885b02861594325849f0afa1a3441985211607082c10988c5044223f224fc64b04d631ac387814f02a6216c0a681430aca0d4c3058c6111fa084c2bf85bb0a4223c44888833093e0d6c47c4a878daa053c224826b0aca0d4c44786cf18d62a1c3058c6115ff17e447e4afd8c7a23e2543c26b029e054c42d8891169e009c01288f10b3e2302448c15302a20034448859f007522460a981510079223e2a983410e1205340a886670cca034a135c55306821a8c383826a9117054c0a6885d042624da428c14d029e24e407788ea8e4b05340a787248ecb05340a78151111603bc447472f91fe03b44ab46a581da140c4ac4449829a053c0a8889101da223213dc56506a6166c305426b8ab60d2435186f1029a053c07d8af915ee239c5498503126a149418b8151112e054c437870d0aa6050c2b283530c0e2a3c2f284270bc609ac53e827b0822105c03384490f5204ce44c81328893126c2528a8706e629ca13dc55b06921a8c3788af915ee15941a98607151e178c0a9886f0426179437b814d126a053c4738a930a060bc43528525062e054444b870d02860d0422486230eca08140b3872f130a05cc52082990bd2214413d472f8426009415085210e5e21342fc86e88ecb054c437856506a6181c5478213029e239c1788151112e053449a814300ce07fc3b28a4115fe17e44dd8fe702e22ffc3b18c0a8893)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c386815310ba13e43b28623028618e431d893101262472232c4610f321d940228ac30c4616dc0a9814d0286053c42c88a90b76147407d870d0dc218e431d88e5119e13cc049c4a1053a2f0c26684cb175a11942de87dd204a2d5c3a887ab0126037a370c14d029e22a418b851d02a621643b28561069e05443928af709ee1b844208849109e2054371864b0d3e15f43c888e90b3616643d488be8f3301145618461029a053c2dd80fb0d6a2f0a12cc14d029e11840228ac30b7603ec45a83090892188c0a182bf15f20b0c31d88d1053a40fc80f82588e0b05340a788fd01da2552015c14d029e11842a983410e0a03ec2b0834f0d3e11240a981510b36166402187e30f32009401588728fc705340a788c101da24323e3c7870f8d1f8601282a10136044c29047c78ac20d3c34f815310de054444b859b0b3226143d4c043004a1e665a786f716951e1e2b283530d221822397c4610e5e2a421a8c461029a053c1a841c783c6071a397c14d029e1cba396c461029a053c520892101de2352393c7f30f8218c2372c5770ad91b7e36886cf0c2a1e1a357c5b111351a361a083531f85196e58285f28bcb1bdc32d45bd87ca0f2a2ddc55306821c1a2cfc46f0de5122e0a9814f00b511860a6814f02162e6a1c9c6910b410cbe34885a2862320242f84045829e05340858045173509ae13c823a8413131c7b941778b5a28f2099c47b13550386383807d80fa1abc354895a80fb0e4c49a4045829a05442a983410266011438486730cea034a022c1770c4604cc03e814f01c201140798153029a03c442b8b09116e109c109871302a2222413581430692156c07d89b506161bc463588bb0bf213dc17386e518c2212c42685730ae21fb42908c0f186a126c25282a10532122a0bbc1330ad601f40a780e1008a03cc0a9814d01e2215c58488b7084e084c3898151111209ac2b0834f0692156c379817711761b4407d84f705ce31ac18585f904123184253856f0d3a22e2099c07d029e038402280f302a605340788857161222dc21382130e260544444826b0692156c09986f3117613dc173817701f61b3c1858c6b0b7622b410484a1094a22c4175c35b115508260a68151029e22242b081430f521c7c4278299054a1b8c45388b90c96282a0bbc55b06921bcc587413380fa053c070804501e6054c0a680f110ae2c2445b842704261c4c0a8888904d6050c3118133117613dc17386e510961fb4250849b094e22c445988b90c7a096c45280fb053a1182099c55b06924054378407d81c20114079814f029a03c42a983410a32146c459807d01f501160a9814d0aca0d4c099885d008a109c3038936808b03843b2804510a2129c0a1814d029e04cc45484f902ee082407d851b062108260708765008a214425382a502ee05340a78133115213e40a9885d02860824175854886231524152815310ba0bae010827b8ea2037a104c0e1029a04cc28c89330aa60d0403ec7090ce619bc2b6404582ee053409980e1029e082403e80450a32146c499825b01f505de0a68133029e0d242b2855b06a61c4c386870f126e03ec49d860b0d1a1bca03ec14d0266053c45480e10eca09ac2b0834f0942126c2528931126624ac12d80fb02ee222c13d807d0d3e1a8410f866d0c722474490872505d60a7418887e280fb05dc445814d126e096c104815310ba0d242ad8353068205442be859f12160094150809b0e7e1c9c0cb81670bca178c489892f040a01f44da803b169d09ee0a6815310ba053c454804b06b624b20bbc56506a605da104c14d02a621742b28353084e109449b892b02ef1664305404581c205340a78133115213e40a9885d0eca050c2b283530fda1eac2a4884b0f021f1c3c28751008a24dc305827b0b32242c49582a10e590116070814d029e04cc45484f902a621743b2826b0ac20d3c1a4855b0bee084c0bb86230de61a8434e87250afa15bc3a585bb0b7a24b445082091262011448e829d0e5a0d6c4954045829a054c42e834f06920cbc022809b004a09cc0ae890a865f0d241a981ed02ba0d6c2d24209829a054c42e814f11520d241a9862b0fc2247402281ed02aa05744858025054206620bbc14d02a621740a788a90692156c51b893b0de618ec48e829d105d04ce099855b069226bc0a9814f01c203bc42c8b0911d2109c109814d026603ec38681770a3a1d9413581430e4a1b3c27b8c6b0bf231841048851054a129c38f87ed0dbe20c4347420982a6053c42c8891169e009c01288df0b3e22fa099c14f01c203bc2b283530266181c474420780420262099c0e101de053c09988c902a6216428e87650aa60d242ad83410e121c1c447864b0c2a2144253820909ee23b437986231422209c44c8a14826705dc070851d01de1d942a9814f0692156c1a983410e121c1c3258615111e2144253820909ee23b43798623040e2844578882700ce04ca104c0e10eca129c1528153029e03bc42c84270e2614740a183490ab61fb4418868b0c461bcc3684207829e0d242ad84f709e623b447286370de505de0a9814f01c203bc42c8765029a0cbc18b8127061e03ec46a8b090cce23a4428842700422872070c1770aca0d4c103815102ee225c0708a91094e0a94104814f11ce054c437814d126a0d3c0a183490ab60d4c10984270256241437886f30c1e) (ReplayFast.packedGroup 6 0x223208ac14f02a600ac42d80970132107c0a8888d022a2874397411581ba053c01588e7029a22d4184814301da049c19c82e111a2044c32e8114824f053c230814d0e1a2ca407d86c1022b198c2b640ed82a2053c015888d05320a7446c88d10cce044a06ec097029e00ac4738461029a22d4184815310b6037429d807d161e03ec076812701321cec08a884f0db1049e0a8814f111a054c010885a822b01f40a7802b11ce0d44173870f029a22d41848151111a01142db8561069e050c39e841f0ede0ce40a582a50c461a7439740ed829a053c23080dd00560d4427f8911116a054c42d80450aa61594033806b11ee0f7c20b40dd86a2037403ec6a30aa60d040a6814f08c20d44015807d11cd03760a7802b11ce0b9c3878097029a22d41848151111a118402285b70ac20d3c0a186e71082212c426884f0a420a64152829d11b21cbc468866701f6149437187ed0c96128457e869c812f053c01588e7029a22d41848151111a054c42d8461008a16dc0a183530a8e15042108427083a244438288f70b9e172c1a888c7012e1b9c426852105420a94460872f0b362aa204bc4610aa605340a783410d4601f6354804b8e0e03ea015c46101ba03b403e804b005605340a7830b01f60c1c49180658aa60d0438387090cea405a025c153029a118406e80ed10c601140a787130e1e1c144ac85cb0b9a250c032804b163901f60a9814d08c203740768863008a154c0a783410416084c45087050b9a2c0c0a9814d08c20374076886304261c14022814f041622842e78943009617341a886cf00fa287c5b6402b829a118406e80ed05ca11240a1814f0692156c015853d0a7e126c25084a7094a254c4a8872f1282096c24f80fb0a420cb43518af90c721bba015c14d08c203740768449008a16dc0a7809705320a9414e89230e5e247c33380fb02260d4435286cf15f21d2c4258841109e045428f89530cda00ac37c8704822b054c0a6846101ba03b443181430fda109c37187050c9600aa089c5610692156c3cb863b15961bba04bc153029a118406e80ed10c60b942248143029e40fc19c86651282044c04b81150e3e140427e891106b6254208ac46101ba03b40a681151281046e2ce8608822b019c0a6846101ba03b42a9814f0aca0d04201894908320dcc1ba89530a3e03ec38387090c2a038628b86d0812f050c06e82e5207e044c290884d0f4e265c0a9814d08c203b443180450b6e154c0a78341022a025c29d80490096228448885d106a21b9c35180e08227054c0a6846101ba03b443182e5008a16dc0a78421084e244438285cf114201240ea40dd88c201140a9814d0286053c2b2835302a224d444b886f0226037408d81470e5e1c442538127158616ec07d83170dba08e454741158f4e1c7c4cb8115012d049e0a88897028e1cbc25387110236044c0a9886f029a24d42308143029e0d242ad82e9151e04ac10984270dba2a4c18b812706260c3c37780fb143a279439686c1003e0094013898514e61d7c50942e9829a24d42308553029e15941a9834105d20c5c07d86090e0e1d1438442e982a2225c0a3872f094e046c06e811302a621bc02281430aca0d4c11cc239053f15f430442398e2216dc3f2868f152620cc2e68521041626f20a3c11b01ba044c0a9886f02a2225c23080450b6e15841a7814310a6051c59286a10afa074454787db0b3226140218025168d051e230885302360374089815310de054444b814d008a16dc0a1814f158616ec07d870d028e2a3c10986dd0a4214fc250884d150a1ba431c8a92828f05340a78461008a2b0c2dd87c701f5046e06e811302a621bc0a88897029a24d423080450b6e050c0a7833705320a9414e872d0e5e28a433380fb0a4a046c31d863d06a22a1428184a10dd2051c425804900961fb44de8911084e173c547411b82a2225c152872f05321cb42b0847881bb054444b85610c46037414c82a50e5a11e439740dd82a621bc08d89bd0416044c0a8889708c2050c06e85430a7e129c2df872f0472214c19c40dd82a621bc08d89bd02a2225c230814d029e113c53980dd0a0213f4488835b150903760a9886f02a2225c08d89bd0b7e1d6c3ce80dc8237188c0a9886f0ac20d3c1a4811b06a20a7c1078213130a2a3c3ed872f0c4e41c4514429f82360d44281815310de053449a80450b6e154c2b2829f151e173c53b842100960bc44cb87cf012e0f54033806b05d10bc60a9886f008a046c1a8829f151e173c53b81130eba17fa14fc5030e1e044c0a9886f02a2225c0a6893508c201142db8561069e050c0a7812b084e1cbc35088530afa1e4440c881b102a107c29087e10532261439684230cce29cc07d84a50a4a1eb208dc11302a621bc02285cd0ba22a3c53b804b0a020a7c3ae811a853f054c4378427008a16dc2a98565132e1f3c14f83d500ce0fec174c3b3082e29f2089c461008a0cc419982ed02260ba417889bd14522a4c2e68a8f104e054c437842702a2225c02285b70ac2026c563841f0942129c40c8a850e5e18042be821e904f054c43781510042225a27dc6e9084213ea0e8c213084e07423f3c14f02a6216c4738461008a082c10988c50b9a1c123eec61317491f362e58af68f53109c3f387908dc3108402587ab0f9a0f52049c14d029e11840228ac30f32119407785bb01f6)) (q (ReplayFast.packedGroup 6 0x11c04d404d829e054c01088588097053c0158461009203bc28e80690eca129c38880450b6e154c0a681430682037406d88bf00fa1eb43f687cf1096044c461804d11c2172c070804b0e49044e06e814f0b6e0d3c1a485cd0e4a0c3483888ce809b054c0a78859009a0f5a070c0dd0b6e053c2e785cb118e1b9c392407d8056118402480ef029e036c45f815310b2109446f859d00f9036e0228461005603bc06e8153029e216428e80690eca0a9425387110aa605340a1834101b6108447085cb0e4a0384025c6a30d4e012a070c0ef029e054c42c81430eca147406e80db084223842e587250b9e231c01285b70dce04a442340dd829e13dc27a87250b96238206dc025041e026608985490f0a0262049c153029e21642db81430a82108447085cf0b96231c3928521109a1b9a024c461005601140a9814d029e2174454809301f6038406e8421084e24b449b85cf0b962284367804907de2db2049c14d0126242c0a9885d00d200ac23080450aa60d0406d8421084e24b449b87090e0e172c57f40db8eca05340a9885d004a053c45484f9054a129c38885b70aa6050c1a4855b068209ec426881b0a9213143a587250dde1b0404b893700fa15b42b78708812f16043c84093829a054c42e8461008a053c2b283530126222c10588a10b9e24b421080e101b61822049c02b029a053c45484f902a6217403484610eca0a942538711008a16dc0a1809301f6146c013892b012e03740708421084e10744968937125e173c2e585f511421c9448982ed0dce0c5456040e188c200ac0a6814f01f6146c45484f900d21d94388814881bb0d242ad86a30dde2bda04bc14d02a621740a1857d0b3a0372013c027084a03b2049c02b029a053c45484f902a6217403484610eca0a942538711008a16dc0a18093012e15f406d80dd8f5224da06dc5530682164c38490170e0d025e0a6815310ba15941a980970c1224da04bc553069e050c1a98341084e152413d87090e0e007c30a86e5037d024e0a6802b0aa60d0428c89330e121c1c337867301c101f62b283530c1101ae2cd860880d300ac230806901de05340788939008a053c0358ac30b76024c07d8af7178501ae230802b00d203c40a8814d01de24e42b0834f0d3a1a842b7856d0cc2197c06940698056118402285b70ac20d3c0a9814f01ba119404b86a100fa04543b2885900d201ac213842511d2166446f406b82a6053c42c88bf004a083c08d809880d3054c0a78859117e0094150814d11520d3c2b086a10afa16dc033806900d62324471812711d21e4440c8aa301b5049e2b785530aca0d4c1a08599040a106424a80fc8237054c0a78859117e0094107834f0ac21a842be873f083e1eec40c860111d2166446f84a5072d04561a7856100561194350857d08c2054c0a6814f02a203cc42b8889113e0a841078025022a22dc2cc88ab094a109408d8781032e049c50d41298f3a037a093c167029a053c1a9834100ce07d410288a28237053c0a9814d10ae10940a88889094a154c2b2841f0f3e02641ca806706ca100420c88ae822b05340a8814f08c200ac079888902a6215c012820f054201142db84270f22206440d841f0f06026c004819880fb118401580dd069e158423286a10afa01142db807d0846046c0a9814f0eca2164474811511bd046e1a7856100561194350857d08c201142db8153029a053c0a880f310ae222445b88ab022b109c3c884a5004e20643cf839681bb05340a7885101e622e204bc02b0ac20d3c232869c80fb00ac2b0834f029e01f447584650fb501f601584610ac20d3c0a6814f01e622e43cc87da805711842b0834f02a6053c01588e710b6025c107821311821c1403e872f0fb6166c3c3869e80fb00ac04b8461029e239c0a9885b04261c1406e833502a2223425380df0056025c3f38351029e054c42d820b118a011423088e704261c142e788f309fe0ccc2db87490ede01f43734113825203b64df80de81bb053c0a9885b041e23040a8888d0aca0d4c013811b11e1025e0a6814f005622d40a8888d02a6216c4738461069e0d241a980dd022a019c03488cb029603b419882e3057a0b8446288d102261cbc253809701be007c0128027118223c40ae81c104e61f743af4097808a053c01580dd022a019c0a688b502a6216c03488cb0296239c07682e111a2044c397846105c623142e6870501f6049c0948097061216dc3a3874d109e205409586010b021f8a076c14d029e118401580dd022a019c45a815310b601a4465814b01f61c34093812911ce0c240a8888d0ac20d3c0a1814703aa1cbc07685e90e82213c3ce86e301be192c250869d0c7223e20eac4a7054a22520a5c55306a60d0457885170e0d051e0a7802b02a6216c0a88021111904ae0a7835306821b8c327904311b1049e0a781530056216c0a688b508c20374473830902a222340a183490ab61a8c15f86ef0b7603ec38682590e5e129c15288fe822b037404b814f0056239c230814d116a0c240a8888d02a6216c0a183490ab6045435182bf0dde16ec07d870d04b21cbc15287a7132e081a08ac14f00560544446815310b6008406e8097029e00ac473814d116a0c240a9885b008a15841a781430132107c08a81270e5e1a7407687971586234459482e10671049e0a781530056216c04b8151143a) (ReplayFast.packedGroup 6 0x2469245158156349208ec11d05ee0c0618081ca8a07132c1618bca8a031ddc3c982a489ff02a46f044fd8152347a27dce1d015e37a227cc5f90322200c2c544f789ca0f3227ac1ef0f7913c60548dde89df1ee43ec82e8898b02a472f44c1815237b2253c0a91bd512960ff8068894706140c482a9038112862d585b11dd5127e36b85f91471126e2d58e1288f31ebc1b64465858616b47cb4461800e32c2227c007195d112616c81ca884f0e4441544258b5e202a211c54b0aae1042210c5f300da26b2150c2a12001016e02d805f0a2a412220fc477022910761e683c90a4e141c275440380b6207c03143d785661a821eac5b3127d0c5e1f2831715e50efe3ea8630876f1b5c2d68726862f14a418b83b58aae10621d2c2fb05e6072a1d0ca8d072f3eac2204395864200a21c9c31900f50dae0078a2486af0bdc8244351879a2b142a8433980320a0c3bf8186866f003c0c34335834e061a199cdc90d0e3712198c3f714750cbe2d58568865b086405243178a5201842178418861f02cc1874315839e0aec0e5431389920efa187c28d04910c361458092861702cc124430985b2287a183c01b074212141c442f1842a0812176c5050a1a0f2a175c25515190ba61b883f31ebe0f32173c2d901bd0b9626f83550ab20f32171c011074a0e22170c2d70ff50afe24a801b07110af616e86d2854b0a7411842a183de26b214fc4c70b6a3f3214ec17105330aec1ab427b83ca03fa12dc4eb0041096638d83cc847315ac31a421f8b5625720bac19f02e9084e18d8946841f0e64385409988520262105c3df1529081e0fe867083ab029c25141d18df61daa0dec56f072506ee2b7832e8333005431241978c3e1d3a0aec1bd069a06ea0a5c3ab153105260f1894a828f02b47aa414381561952095c6130a8904a616b887480d30064034406581560192013c31f004d049e1808ade823712cc10f40bd803602f208ac5790fa5044e2b88a2681fb15e407e40fb816617f2078c31f139103be289836a81db187c51940e18032272a06fc61f141103760f1816481b70c0c04dc50f0de10266215835e812f10040fa8a3e812702ac124407d89e2152c277406d97261dca034c577052a0622032c619051e0922026c6130c89012e28486ee80930ac4136404785f21b0c37740459b8a0fdc6e7402b87b20d7c21583c8804f1b1c29587068043154c0a6814f0682118402380fb160605340a78461008e03ec015802101e603c402280270a3222cc02485170b7501262a983410ce61c22022c6a30b75009e230802b004203c4079814d029e009c02380fb060e01944534027829a053c230806900560084078815101e6222415284a702a6215c38880450b6e050c025804d11420b8c01384f709ea13cc45d88ad1162172c02488b6804f21342db814d0286053c2a486e7004e22ea026c14f02a6053442b8143009a15242108427115a173c45b404d829a053c036404b80d21184015802101e205340a8814f01e62224152815310ae1c440228143009a2284025806d89ee13d445d85d11159012e230814f029a00ac01080f3028601a438880f102a6215c0a88889054a0134450804701f6129c02285b70aa60d3c1a98341009622ec01387ad102a173445b82130f52025c38f857d113e0b843838709114a1b040ae856d0aee06e2026c2e304161482025c06908c200ac01080f1029a05440a780f311120a94253815310ae1c4402285b702860b9c37385211096084c10587ed116e228421085cf1159011e034846100560084078814d02a2053c0798889054a129c0a988570e2201142db81430d6a146c1858047117613dc17386e7109621343f685210842109c10588ad116e173c450404780420c2c015806908c203c40a68151029e03cc44482a502a6215c38880450b6e050c02384f509e622b445885cb0ba222dc45082e3009307442bf82ea808f0114230802b004203c407980270a3601a40a68151029e222415284a70e22050c2a48751029a05440a7888902a620bc42b4027829e054c0a688570842109c45685cb116d00860348711005611840228153029a050c0a78765094e0a940238ac3009203bc27c885d0b7603ec28d8027005605340a78461008a011c561804901de16ec07d851b02a6217427c862300d21d9425387110b6e050c495802108421b843f684cd09920ed41db883118ae24bc508861100da15b41ba8c34804300ac230804901de05340a78045008e2b0c2dd80fb0a3613e431180690eca0a9425387110b6e15941a9892d0042012c2e58725053e1f92025c14d02a621740a18937084e03b2010c14d02a6008442e404988c200ac3b28153029e2164010814d029e11840228047158616ec07d802b115214740a988590c4601a43b282a5094e1c442db81430092012c474804d0666082c46185cf0b9a238427d8724809b053c0a1876502a621640a688a90a3a012c47483170132108404987cd11c1012e1098427013101262308045008e2b0c01584c11785011e034846100561d9415284a70e2201140a98143029e012428e80ef10b2012c4748213084e011c461804d013213dc27a87250ba22382026c14f0056118402480ef02a621640108764808f00ac230804901de1d94026846100560124077814f02a6216402588e9084e084c0348765054a129c06f874d132e))) (q (q (ReplayFast.packedGroup 6 0x960a981511126219c0128964911315842b290071111222e1fb83fb16fd22262b983b090fb2dc45d68ba90b6615421b4c34906a60da243ac153029a2992432c00516ad0dfe2a9856506fe106242fc3cd0aa615941a0856d0d961c242ba84189023154c1a089eb0e1101be0a9814d122a2044432806f10bd20460a9814d102121ce15d802090df08740df48638c26293242ec50d08e9216e0ce825d02c521664e1869e86af14441ab404d84c601320d6c1ad13ce010a42bc4b501a512b60b186ad02c9118e2958196861f187c0598463061e046c13184ad01f5118e34f84630966116242ac187042e0622429c4af096a1162191c32301a9214617f86ee8faf0034067474d8f563a143a68f188f571eac79584cd1d0d1eae26484c71d1d133e3d587d7099d213e1548162909b07840e2484b83b206b40b046bb8c26098c35d4393854e0e4a1cac2a708920e5480048498dd62b0c366852b0a0a13a2423c2950032061a420c613049520ce2b8856c9063366c6e684cd1bad20be4178e6b1cca131c731482fa04213342658ece905727dc20c48278c3e02cc22d435185da0d4240fc42d15d1200e131815e867302cc228848f051e019413fca0f15ca034a13ec80300f9024e13e80ab00320ce413f80929037173c11048198f86202404843018602041a40ac3f303ad202e82084ea84ff09fc15880ce900713ac28383c88ff7077c13081648fc3066c3f0430b8c3e0c2a3f6c0150301024e2b580928fcf144482447e5868e41223f1c2d703891f860ec81608d771aec12547dd8c2200043d784588fb7184422d407580ba10bc03a82708fa7006c24280e9019d143e2eb85d30606143c37747cf8c2211bc22c47cd8ad60f2c22d845d0a1a0d4625483508a4f14142548527017d1ebe3d783608f8f2b1482a83cc8f770a9c15686428e371c6c1ee823f07991ebe1b1871b08b51eb629480be8f5308543cf47a783ea269215ec2bd09ed1e962ba81208b07003c2c146e787661b9a0bac34d02e90cd60068334861f185c187476d80161db2183c571060d0b8e2b882e2857f15d415f41438032050a3cfc10f064e08123cec1e30e5f0594397816081af007406b479b8dd61b2a19bc437044106ae2b981ab066d18a62b986288e8316ac78e45bb802e16ea389c7130e811e6637585d881c302ac0704797815625fa070c00101c11e460558e1881c31d740d0857301c20d240b1901504d91e1e0f187858dd617523a8c5b30ea11e0e3da87b91f0e1e067f38a78818b11ec06247419eba3d441b6874102d91dfe37a867c8c5318a40ff83fd0332072416981a90d590a9623d82a48cbb16ac72a45f385061dc2152c279054a13ba2c1c8610ca6067c54d81d90efd11062d58e38872f160c2f940c5872e11043e887d91ea21e540628a8c8cab19745a78654818b093c11580c4872f11ec1cb8fa08eff081c03d47738b4e1dbe11286068ecb02a46f246558caa1974684475f88f61102360c47b04f21b0222bc47b08ad011e39f8a1f0b7a1424023473f83d21cfa3aec5730ca918ee7c3883d045e18ec35e46e58c1a1b9218bc3170b791d6e30c87608ea311ec1fb880a8e9f0fdc0bd474d89963c8a3a5c5b11d810af615e87bc8e9316c476b46b98dee1ae20f3c1e70592072a144c28902551d1e29887028b0f15ac3758ac30d9a161c19f87a48e83062c56d473f87ca176239ec1e9143e16f41f286c50bb11cee50f85dd057607bc7d3472f849e062c7d2429d853a3e82396c32b0e111c9e2d88f428e4b2a2c0e6471f8b622d4a2f2c5b10bc91c4e2fb85f28e1f1bac323470d84f23e62361c6c30bb11c2e1618a031f563e82382c0a91d391bee2d88efe819b05240f18349069e033237cc5b30b623d02374c4c913420c4a373c5b30b623a42371c5b11cad096e1a0855b06920b7c12d40398aea000405480388d1709b406e411182221a2a370c5310e0d1b760568e468db309d406946c78156388a360c4410d6b271c28046a9815237c2352cdf1015e388a2f2cf9d104a1792347c0a919491976329865c8d0f02a473546719eee17f2337c0ab1c490966529840d04b227ca2c0c0ab0b0119b60558e1a8ccf07840b2466593763e247f3829c8cc31a4433c465f8d22059406dc64501b6190a32ec86115de067c54d818702c608541908a2b00f5195652d81a102c61e6c0b040c5818a05ba327ca2b0051189e18f8708891727340f0848a81af18a40ff81d0807300e4034862701ae14dc571463b8daa18e612786468c6b15d480b4631815a38a2313c0d7007201fc03444c5815637da24ac0ab09890cd6141833480730a5424a82bf030e00e4069462585e609b22dfc5dd0b7e287a311c5ab207910862d584208c0316cc4dd45ff8b660fec7bd45fd8b6615a22fac4e507950af64db84e5057917a62fc8dc48b9b1b5443e45cb9bca02bc70c45bf85762c022ddc40d14a60e2a2cdc3cd07920f0c2c6871b022916662d78844844f18142af8227044a00fa2c0c0a91ced15fe15686a08ab302b427d4521815a14822a8c3f913c61fa2210c5f90841152605680a91cc9151e0568e0e8a8b02b47204543815a3cd22a0c0ad1c6914fe0568dfc8a7b02b4721451d815a147229dc0eb01621472292c0a91bcd0a967f38795054914860558e1c8a3f002428d451d815237a228dc0ad1a5514660f786888a2f) (ReplayFast.packedGroup 6 0x8a40a6814f06920d04037802108b6186c08482de80df06dc25f82290076114405e817916e20d3c0a683490682054412d829706c6034c1e78477037e0b7c26f806f175906fe25f84e110f906de0bc825b0d1905e601d80ad04520d3c0a9814d0682054400980d1019e123c3108296804b00ec0568229029a054416080250fae05e4097cb2f000e2e72037c3f90fd23dac1dd4025858206fc12d803b017a02b41148553069e05340a785650ab60d4c1a08151052e123c30b845d0f9e034425f84ed00260034102806f0c0e0da413883cf02f215b43a281b70cd604bc01288911f1e300a1b4c5650ab61722037c3530aa615942098561069e0d2c3b0856d0d42182403742c184b600ec056814d02a20b04247861701a611743e780d1002600341b4836f87be0d7a1b4c34f0c2e053c0a98ff50ac215941a9835f07861d842b6860b0d4201be33a806e858306fc12d803b015a08a41a7814d0692156c1a08151052e034c06780130582008456982df06c2186c2cf885e8583111c1b0406f80de22b41a98341040a1004432881084b727f401d41bf8076281c1a98229007605340a780ad021213840bc834f0006006400681b7017a154c2b284c30826243c2b0834102a20d841af844d088e034c14b8707040a072440d87610d4201bc456888b004a20441c88bfe804b0d4c1a082050aa61594209888b102207d40124179869e054c0a783490aca156c1af83611ff211bc34583f082e71c84038403b807600340b6cb2f020f001c5ce8153029e225a01dc03b020e22641b28229000602a412d89eb02da15bc2ad856108ea0d3c2b2835306c20e341d88bb514be06e40c5821f019a2ee20b6d01704b503860a981511119014e2d982c0807722641b28229114e00ec1b2855302a605342b28621083100ee5d8822911320d94453803b0ae605440a685610aa6125c069889f0152096c02980e107920f342b686c906d2072a029c22911320d940a8814d0ac2154c24b80d3113e229c00c81530106156c0838475015209d42748021057608c43c687931eba271c0b68361071a014c5ee84c9188d014e1b2805311162dc201dc22911320d94453801902a605440a685610aa6125c069889f0ab6041c23a80a904ea15940bc8021057608c41e687930f161e544e3876906c20ec4329803b031605cc0e481cf037e0dbc6378bd9188611ec3f7436f8e722e720dfc601187105e6114889906ca05440a685610aa6125c069889f015209d445381070ab612fc27483c902f20aec0e681cb02e6219c1b4417984621e4c4e38bb102db111423d8bbe820f22641b282290ac2154c0a6815102da02a4455816d015205340a7810705ba05340a7816d015205e408484bf020e0aec006801314c622642a9855b09ce0d3c1a98763037e15841b28565076218342a983410ada0dfc383820500de0f240e48a6106d20d84564816282f305b430680a9029a054406780d10cee15b20b6c8990452096c0bc8151029a104406984770bce178c80a86690aee183c0a98623007600f40c5836f0db21ee45fd8fe70bd605b428c8b868db30dbc41d87b506b63e1c7dc8645088a093c25f8873045d188e80a856f06ca15842b28bb1076220e41b045e3a02a15bc0a9814d02a20e3401e83611762117c5da83910ff20fcc04185e28bcf05440a6841101a611dc0bc822911320d942b085530aca0064009800d1152226c20c83b10ce60d84037845f14c21fe445785e388022cb2208c179045222641b285610aa615941a98341052a1044009800d1152226c1028419076219d4304806f14c22224456406f8aca0d4c304834f037e0d04102806f16f22cb45c588290322264c2f18994882305e414a822904b60d3c0a9856506a60544208803b007a062c1c683af037218243c38bb9043e2ed2208c56506a610443048179045222a2208c179045222641b2856102a605342b288a90762179c43a868903de0fcc14a827506ca154c2b2841106be0f0c1ef8021057608c43c688090db2300c3118bfe8bcf08a40bc88a9069e05e414a8353037e158444c83650aca0ec42a98341040a10642f38899114a22b659683911715229644c8a610aca0d942a9841906a60d040bc8295040a08a412d901511130d3c14a8353037e15841b28565076219ac1b0845f11620d9c4088391004a07d45ff4811869e0d4c0df8b41166607d44b2896f13f105e6114825b0c1e22641b285610aa6054c0a6856506a6054424b88a701a6006444d88a502f220440bf8a5f0c120204444836108be22b453088af16962cb423d88b188021fe2457c391176922b62b283650aa610642b0849700de2e1c5ca847b10522ab42f18ab09157227c53345e780de2de45968b8b0322264c4b185e7131d22a62b7889a914f15842a9834f029a0d040a88497052e034a452c5732029228e0c8821e914315d480a489f8ac2154c1a7814d0682054424b82970032034244dd01504b522665d488939126054c0a781510fea2cbc44bcff910c9224e0a9815111262e7244ac39d06c1224e3fa8007165d096e2a9825a91232ce44488c26825f15941a986090ac20ec42a9841117062cb45c58b8f16fe0e440974891987a15842a9856506ca0e4420983b100dd222e200888b184d223e0f7898a8db305340a88f5d1ea20dc40b884770db12236006803c90cf0d3c1a480ab1f51)) (q (ReplayFast.packedGroup 6 0x1e340e5428585260a1403d48bf87be40cc1b748bb800212a41c448b98b561b8a40dc433103522de1c6821e8e3b16ac54b85f90e39146630b845c855716ec15582cd15a6082c0eb826d0a0a1462109ca1f0426177245ac02b089a0d8a459c0af0c320b5c11b48b189661b7a457c2d7048922b60a6859d139d10e621c835e830b00742bc8184837f06d41d781be915715c41ce85a109662252403c1cb0d9e144c40345e7873a179a454c4c71105064e0c681931c21229e06980d501520502329ccb30ca6329a452c2250c11090612084db0e85227e11f835e913b2264197489b8812005c1cc838491330fdc3db8f77112f288c449c3cf0d0122461ec80be8e1f183c387488f81da009c33e488d83ea045a3cdc60f0f351f6e23787da8dc3082c226840703ad0c7e33f867b063e1b82269c855031228ac35e4131826221aa02ec05d09a6017a445c56b0c8910ae2158439010522261b081bd0866113243ec4070791179e1c483870bce12a243dc43304dd166e2da859a85df0f441774079885e01e20bec56b030e058c0c2817d02c121d610189e890e702cc010409784f2025a433c6bd02c921961fd811690bf097401448398b66292c38c482b87f222741b148298aba408a40cc7b71eee240a38cc5b30e31204630e824a8fe300640c043018602275a1c9c2f307251f760ec89c500f51f5e25b869c8f9b085c1a6833f071512a6297826e82270b8c4c38753022612a4286852f0bce02fa3e3c31902ca058c15483748cc315bc33044938926102c1c240b7875e02dc4cf47b987de2512125c2d9046f092c11b824c835706ac364432d8a6e2aba084c10f02120bdc49e407980f20cb22cbc5bd15e614a41f2836f01320d8c2589041017d08de15381cd039619640144233846608dc192417f81560a1c167824482fb05f40bf85968b0b15e42c2458d82ca246410b86bc8823163407e842908211ebe0e7852281930324087462f89ca25b219cc1310c5d0cae0cb8351104d032e055832b01960ce23d6c245028a072a3b5c28b0ed51e861e881768f1b02bc1258a9d00510b6e30e82db072a0b823c5c21913bd1e26154807a80d70894035475d80360e744a78909060e14bc202844d017e0f741ae473985be0c6c0e446ed8dda0c0c4d3472185f201ea010c02110c50bd617a871b85a601ea2cec2250b3a21fa36fc3ab06c11a6634c80be897714b40a040a7886a029a15cc4bb05721a7235ec2f3063601ea315cf871f7220f411784430c561af236cc01d0af206142c2816302c2165e19085968d93075c569819506dd1aee23480be8d6713dc27282dd0dbd0dde1bb842b07611ac60ca83ca8d5b0f841a4456188de1582350c347067608140e2468d827a04d4345c07f039a1c8c16f4173880207d40b946699bea06446ff4653831e32a2327c3ef06c5188e0038cc886470c8c0a043c189aa0f2a195c339091e07ac0818196860314e419584a50e110b261648300862316c41fd88190781069e2fc83111311053e23d878d0f263d744e3814e8347068c0d3807a8c0f329c6558255196d179e21483a706bd178e297835f085209ba2e7c61108de11622e4c35f07d209ba24bc4a9092d166e2638f7a88b3166c22c459f80020212010c0210d75166e01087ae8b2f0084327435180420d422b2c0210f8d158601087dc8ab700843e6439580420e52293c0210a4d0e4e0108392895b0084256455380421c6a28cc02110551236010875c88fb00842cd42e580420b92226c02115b9111e0108af4887f00844e9414980420522209c021153d104601089f0830700840c1438b80421ac21bfc02112c10dd601086ac86d700844c842138042084a1b4c02113190d4e010894a841f0084107434f80420e2a0e8c02103a10d26010898280530084014426f804209ba128c02104a1090e010824284830084120423f804208fa1a0c0210f110656010819485ab008482a41458042051205fc021017d01ee010807a859b0e641ec835e8583008400b83850a4e0f32155c3df0002075c818835e84db0f7c1b141ab881a075a05bc1ab016e0daa12dc99b0da507ae1479046814f015c05341bf82c2058c1af83610b9e16942d4856f096618f4159869c836f07ac112816082f3028c3d0847c82db16cc16a415b81a20aac0744147804202b41cf848d070a0e242b5815b06c2051c166842908d21eb20adc37506bd054e442843e82a30fdc583414f90f629d20a6c1e302c1041e2d787f081c30b64076403b831e056a010c107165e00841c680e0804300ec43280208077008401d8153029e3fe4449800717c9050e0558ace804300ec01080ab000641e400d8b3680770084055814d02a200ec13a87d702d900ee010814317420084055814d02a200ec23b80d100262dc40bc87b908020db20bccfe71f3100ee01d809716e100ee01080ab029a0544009803b04ea033a097cfe302e102f61fd806f8b661aca01dc01302a60534344888f010500865d2803b017a00845d4402588320f32010c03b015a08a41a7814d06820544010800d0fae0344247899f052d008601d80ad004a02f41148561069e05342b2834102a20ec40378021088e113406980d100321d8414b4021804208a41a4803b015a0d3c037846f04da00942b080bd0aca0ec41a0817905be186c2b6859702c604ba0bcc14d029e0422037c03b015a) (q (ReplayFast.packedGroup 6 0x243e3dc890c91b7236c0038cbf04f209542d9823a921b002469b48db800e331a40fcde713f6001c661881f1d26405474a87f71f0e3f641758e78903f0ebc1a580091a751e0e22f829e8a671d3c6f243898a660e22361c2e30a6711dc14d43a184aa0e82229ccbf1ec6365a1f5c27907d61fda216c2790b5e114a208c1e90d86287a1f5cf8711b506360c6827914b90d760c68a5c819f033c29980d484d310441af4185803a253c4bc852f073a15e40c28a710b4e086c40f842d04d211341f5835c89a7186414684d2883f0fcc20f413d827a1a22396c1770dae0f3c55b426f8aea0e7c008826e8923156c07288d084df0e24396849104dd0afe1ce82be818b1e0c0628885910a29d2485c01b085524160568aec804f009c0cb49018ac23e8a47fc5611fe523f618587c701bd227e1c88afa8fff11ec3ff488783ea29ba3fbc5af1f390ea61d683a88e6711bc4f08361079e0e3402947119992001c73444b1896a12c401e45658c360fc423784690aca28b2041c73301050116022840107f63c6a22dc54d01d1094e0038cca82231c4412a825302210c8e26384cd1cf1034619180d086a3185c22d83510a3104161c88fdf02091a0e53487f7043d19e60f181ca8c5718ac7ce4505910e141480580d88b3b078c2ce457f8cf215fc34142f9868e081204dc2f9013510de21b836e88730b0c117404b9f662b4c02585d6878f11b444f83c709e610e402e43c788da0f1a44fc4e1078f065c44f83c69183101c460404b8606012a47cc36f0c0903ee25884ab01f523de2a5854d08e923ce35883c887c70f8c1e5415b82b6036235dc50d0d750bfe2b5888b05fe1902478c017070923b630f80b3046d13ce23483e286871ca429683431ee103be07784f30de123ae7198de505863862474ce2d1c661b5c71742ff85fe1bc2473c46f0c221152458c8b111c518960b289190c4923961f080b10211156e006804086ff0e2c0e48723067e07b2154c61f05510dd6058855a855308dc15482c5059e0dd41bf43e987d20d7a1f6c46d07d917261ce85c88da3155c2ae847511c91b2e36883250d9523961cc836091c328b419289f484b327cc12c88e091c715c41ce877287530ea405f489195ce07322a9c9e10aa6281a293c571202913561ee8890878b0f2426a83ca86e709b41ef82cd0a4e0f141b9836e89e70bfc0b244cf89e6133a283c9f30a0e1ca2470c01b081a124c1ec8385090a02fa46fc46f00d5122630d80bf04a2122422e48d994463dac7a7455b89c2156a268c009000a329a124c24d05e609221f1c4d709a10f6e1f183db017d23560048d228337066c0ce807a8dc30f7c45f8ad306c64104370847491a30d8442e835e8a9f153c2a583f10de2136c36948cf80ca07ac12e88cb859e01ea464c2790a01231e05982e48df311ec3f446bd8b561be2014c1fb040200a435e81ca918b1bdc0d348c38b6a26ea457c007190522b60038c8a8ff311ec598417b87f205ea277c47b09dd134e26982488e430c6c390405780ae29122e8c3030ba22b9a154c2a9055e0c2a35acaa7080e230a04ac8ad1bf202541c6853f1bfe15bc2b98df5098a22bc7028a750f6e140204ac8ad1bf2131404a8dff0ade14fc1b0845f115e1ad41f987f908f6381235ac3cd097e1ad422148af84f2381204ac53f06c2117c1b788ad115e23147568ee10aee025477248c586c2117c1b7856f0ae63abc75880958b560252461cfd714022a9c17684b11183103c05f48af9d8e15cc753429d84f20a72456c5e71bfd22967db8a04911f001c64c4889800e00246404849856a28c20d3c5ab034d20e641c8f13099a3c2241cc4c909963c421f6c3ed06b909ae12a826a8fbb09e47cf88da8fa70f3c3744707938a1c1a3b9c7730b411e661a6834503da1ce40e544d189a202fa32bcabb04f2062c32b86850b51191e321864709662baa269c4d304991e3600d87d301b11cc6283874309d9182e1f8860b0a1a261a2f0c1cd04f6104a254c01d0af20e1e2f0839f0e5a12a41c3472d8132259a387c84900d50e562d983948d73077c3ee469987f620e2104c5b504110b0620682c08cff16d44bb459d8b3a059233dc5b10d7100e601c9008861f216c1874669815e22ba330c60d0cc1124e00d84928cc702bc39841478022051a314c0150c5107ae05581ea8a7314e439645318cfe14c433d465383f200ba2edc9ed030916760b0836306be18fc2ce85da8c4f22b41af45e7800210ae2b885e6837b0d7c2b78889037a1a442a787728687000404480830686189c56a4343800210ac56b421984320d0c10244838852106424180be8c4f10d41af43e787520f9c1af45d584a227622c7c32906361b322c3c52d063a040c0a043258a62189a14bc6d10a561b32119c233064a0c6414b42b389b60f320c9c653032619a2035c60f0dd61c3c32082b300d60bec0ee807b05a61b340e68329005109a634c860881e3175421988a480d7183c2b686eb0baa183c320858f00d61b44366866301e101ae16c870f0c1e1bac32082f3056609a43cc860f0dd619042ea843300d60582078c0f10b0d135629484d5080a02fa2e3c5ab0b8d0dae1d6836986c212d401e411b86920f641ee836b06d20f32013c0b3051e07ac247802702350e561fb89e31e9d046e185861f032e03ec44786830ade046a173c0e1072a0b9a149c2d71626) (ReplayFast.packedGroup 6 0x2b4c1ee8565145a19cc22a42a189be15ac1aa83cd158a2b4c0a583dd05aa28b214cd01513f615b480b8fd905423c9c7948f0304aa09e411d85ab1e4a011c14c4323800e33b2188c0091ab50a86223800700120e1c643429f801234aa14cc0091ac9010602082a11bce08b422e8df28083379c116816f0f06010414c824b0c960a7c74787ab0af62d6c2ff82bb07fa1c4214fc041053215e400d84ff00050a661508de70b6605bc11687830082377c14c85751d1e1eac295429982ce15ec14c8ea3053e117c4b58622853316cc6f5818f13123d4418880ab0532378a188c18f0b6626247a885eb1eb23fec0b3857b0ad60c446f984c70cf61b5414f845f1ee20c8c13c87dd047618e46d04311831e16cc4c48f510bd6001c18882bb0b4e131c5ad4311831e15ac2bf824c857307d418842a182de37a2125c8a51d1a15e4739422d849601046f3822d0542147427f85770b361aa2150c24b0eca0104116824b0af213fa116cde7049608b40208ddf054217f43db8f770572114e1fb8896857318047f3818f0b66378c3b285750d520a667c9829902d50a861258783094d094e0e783cf14d1092e6f385b30496236c2fe87b71eee379444f87fe849701042bc8de1049601042ba822d1bce236c3008fe71be2063c2f580071576114a125c0410af215d46f385b3045a1e0c7338e5d1cbe39a41f58cbd0c023f9c3868252845b05bc0208de704960ae411682290b661e5c2bb82a08573092c11480410af21e5c11642a18b961a9440984fa8497379c2d9824b11b626247a882a0849708a424a822d849601020b7c43b0a3a01046f3822d057205bc37389890aea3d646f28f5d0f8a001c3ff42b99bce010411685750a92236a129cf631b2908b60568de7008205bc46d8ddf045a207c37389891eba3d643e282530ffe3792129c01f113e230a116cdf11bce05bc37387831bbe094c15c416f9bce010446d816f045a10ec28e889f0bfa3ddc3db85b30ffd08b640f8de482df379c020816f0aea18ea0b7c8db1bce377c173818f1bc637c413c8a5d02de16bc3ba8f87045a09546f688df1bdd236e3c18dea8a9339842d9843b0bfa2bec40c83911b2a32f40058549000522962bb85751cdd12260568488903f15e46f047ff8ffe3292125c56b04951ffe7b189031af902460fa80908f07379c02085710c7714cc6f245b98f9e22943ed453387ee16cc4af433588f624fa020c0410a6616e431d8335121a379a31dc3350f06010431d83451bce1ffc1c388f48fff0cd43c180410c760d143ff8de68647365c74183230bfd18ee020881f1bbd14ce3c1863b066a01046f388db0a66243637385691afa20646f247118e22366246dc7830c760cd40208de711b60e1c29988f59afa001c665841f1985236e02083350c761e0c6f385330fff20bc2ff8d948a670d142998df08f0727f402047119b4a1d3c6cd463b80820cd46ef87110c7602dc6f386e713123d647ae87c51186240c3ff47118c76010405b83351bce1e0c38885339bd214cc6f9478380820054001843b0a3918ee31d8040871721240e04345803a06640ff838709460cfc1a3821d0ed60b7c0e24335808227ac2168ddf008227ec00c8de70b66379c6f88783202a0a446f7825513123d741a283350476002413a818910aa07f403d827b1a76344c37c8d38852306644ce81ff05060a441c547ff800e32523c1d01513f63f6473a8e811cfe39e43c18e7b0b6626243ff8f5d04ea1be44ce8d96915707f40d1442d885a377a20dc3ef0835229623b84bf07291e0e05b878289a7006405584d2903f02dc1a2463b803a10aa2cdc47b07a9107e1fd859a8537166c20f829a88db11b47e64041903e010230bc4c70a570a7c236c45f1f060d8a22ec3f70b3511462268640808337a431d804111562294056861708a2123c236846908ba14ac27648c3800e3302455c04108de11422bfc27514b914ae295857e914b405c020447987ee11e231dc63b103f01046f39017093237ca3c1c007197d1c4e00b842a8c7701042cc8de889230ebc24845a79b4a3d8c665431f8c320c7c12645998c2e1d8226ccfb9130218ea013c48f004d0d761fb818d9312054e4048712808337846f8818d0082377c6f386e7085a0d7426381528933082443b829e82a73e747dc8de508f6054c47a442d870e0d12208c783130d0d764098e8e868b001c65240419bbe063402082531bce1b9c15cc9891ea2378c13c816f031e37aa129cddf000e41e465240419bce10441ae80411d2e3a5473c85b504d501066f38041075e094a020cdf311863f9c12989450296378c13c816f0316169c15c869d0082010c19e83450016015c16f817103de07121aec2111bd1094e1298ca50b6a0d7413c8de2882312646f443eb84f222921d0ca711f7e22ac26c418d9be206346ef8de7202a0fac6ef818d202a15b430e83a10822063c48887dd121910460048d3c87d73f6420883eb031e1f746f143eb9d320fac73d44119d363a842168e7e870f00441c3418d831a37c21d0c3ef082106366ef8de7103e236c4879015031a261c22f8fd90b320e842d787f71f0e0bac4098e7487433a2473e847b074116667458ea108f61662487c113031b40547ec818d000e33141f58cbe831b3a846638e7f0b5e063246dc43b202a3f6446d83af0f72243c48887dd03161242488c0091a7d))))) (q (q (q (ReplayFast.packedGroup 6 0x364224ac7510e8a1b1a037c3f700dd11560798d868853053c54640f3885202f40798454891316bc29e40f381e61d1436e4455817a1482221ccb91a661ee472a44299c6a10a433642eb9c7638f40a782ea885310040fa81330e8a38f21e0c3c1082b001c1f6cc93022636121bdc3fb06f50f06045803b0782179c05e8e28878300042158e26858f1d14790408b800e022c5768c9281170b1c1b2800700122bb4045861b01d600ec0b38c7b195e0fe41738cab04f6000c2b080550c0e0f040ae819312e620a41bb83ed20921224214807487831d840798cb8858f2bb40038acf19590a767f38795053903ce1fc827903ea16cc5108073058e03cc3e187188117022c576838e874b11ec0ab87ee871f001c64943818b5e11b20b9c1130e8a0e02045c00701162bb465840e78b5e29fa045c0bd01ce0e3c003800900760e945768cfb190a18543b08cf7031e0b8c0b98cf9011607a41f7805e874b11ec04b438f8076204470d4381899200244a28987079e117c37484430b5e055c6b387b91e59055e3ec87950fa23d4455d815715190b9636685090de50a862d7841481cf204405e803b01ce18d40038aed19e5039e01d8009000e0a841728381000e07d44348cf719f2063c0734381870233ac67d873b19090e061cf837d869634a2172c1671e423c6c2bd8f01031e40543ee8f1e854300ec05e800700120df4172874512163c841508f0086fb0df44ff811307de32121becd630f7233ca05ec4c9017a07d41fd85b30f863ddc34c88090cb50ba61cf834a85cb3c740898cf8858f07d41fc8f5d1ea220243f483811f310a964eb80d8848f15bc51a4153880207d40a9423f8ea625ac115c45f0fa503962ba856c80ef16cc3ab403b8076137c03b803b00ff186c26f8355079a03941ee8455047e0d8202ec52f06fa106202cc391114500ee01d8dfd00fe016402e8111815a0b9202cc4e50bea13dc02c804280bb01fc02e803b00121ad469d407f8a3a044202cc2dd0f7a193403f8059021500f62fa862f00b2193201dc03b0d6a00f20cac195140100f628e803b808600ec01e8dde81ff1bd42c480f58d0a19f204ac0a5065d010e2fa83df07ba13942fa87bd0c9a2a0c2e886b2807b00f435a804280a309e4332404380ba348402e843b007a091c3708043054a09c404a80eb023a08a47008dff1c0a2a5c19785f90b5620143db87551f3a19940158f8704ea180c07f8055009e234c11580f701ea12fc09283cd07960fcc20784d506e211dc21e885711f5013e028804f0b8d09de38a807b082600ba123c05d007a09646fc41f187be075c56986c51552174a07fc61503e20f3c38e8a690daa073c0e581c901fe0aec209822f0d2a245a04acf630dc215f44a28987075e02541ec83dd0ee640542598474807b147402e8d7f048e00f402e86c904ee007c13842778c2a1d8413b8cd905c6335a13bcaed03e60b8c7004247807a010c02e82a51c0900f628e805d02ce37e41668179037209c41cd8113002200f20dcc4fb0371010e02e80431bed07c612383ca808707c435a804284e3134469041fb8ad202964e387b708f60ba2021c1f1014a07ec30e836502ce15b4021857a848300146a740a583e2017405282591d6902960f886b502ce029424a85ba83f701742be861d03e620420f8c51d03e107ce04a856c83e301740b385491bed02966fc805d82221ad408880eb07c22a9c04c83cb078201742bf82710fca0292088c0090076141a021d017118e1b84163403b88760024120804303f62d5437084af1a5e0e94696818f0bf216ac54b821f1e9619943b487b1071e07bc0f981f104ee16240e48111039e00ea2b2c5ab1a5d0e963a28d3283f70024692843b001209040218fd903f63f9c37084ef058e34ca123c4db116907ee30e82d9089240040f781fb0dc205c40f68275074a091a283cd2b0a360b921e2cad303ae12fc1f98b648483010c0b385490012090468886c91a5a0b8c697424180121d142838565000e0f146b88241191d0f1613c85010f6e0f1469545659ab60904444450780121d146928d33095f2324242c7b7138e0a621e2c4df0c360d5407288168747002468842e38802223214cc8850ebd09064a2898701cb0f6428683df09be1592021c043088e172a021c043001202ee0038c7a810b15c42ae82ab1161010e2e584fb0532004407289f3081a141c39484bf05c60f6c05f8241086a0e14528808508ee02ec0f7804303163fc2171c40d00220e8c242838481cb172c27d80e5037313541e240e78b563d2a072c5cb02ce00442ae83a302f2039401ec03d007e039c3e681b881cb0e8c00882e3095e00f2068c011090a039406842598e52136c283840d13e6005c12c820f0709172e00485a70d6a349a2d3c51d060515fe1f083cb0782136c1d48a008a9318742a443038012349a163c56b05b2112444883a506060b1c2a9c675048d152616c844920020854102833b067a19642c78891048e1bac139452b800e326a28eca0107c21ac455342a18ef21c3214cc2990a3a0a8224ac5750ad60b642249001092a08544f982050d6e0cec32c8891048e1c94139451d888e0a7a27dc40b0565125616c84492002174454442a19c520a6614c82a106aa137c2b583cd158a0df420586bb08a90a8626f82a105ab154c47342a189be01dc15084df0ad6059c2bd8355158a) (ReplayFast.packedGroup 6 0x44267812f0b663aac77a835f06c218d41c383cf08be3bec2b589291ee610a41f984bf1df20e1436582e90daa1c7477b412f825e01cc76c45439eb21f141bd88311ee514ee3ca87808a430fec51d45138b663bca283c5b30e9114062d586fa8817001c672431b94d235520d3c5f9034e17342e242f98dee1aaa107c18b116d04560e481cb06360be439c40fd81fa0454205820e89ef15e41c3844e89eb00246b744e5800e3382271c8ed09c60caa231c74708c61c0a271c2bb097e2d6a12dc2bb04b5137e0048d6089a31f5c2d143e99b7601cc6d6439987320fa223cccab000e37da138c4791a4502ee13884d10175134e6fa82551c29133e0568ace84772974436823a893b324c0038d7e892b1254003800918f1125664b80051a2912268028caa890b37b410f8dea890732e40028d3288f3001465444459aa2001466f42338466191a221c16310de0592078c1e30c4e03c40a640df8fc201ec13082c501bd048e16b81290ff6048a219c4cd0bfd10a612a8130883707bc43243e388d20f8a1ffc4330c150fe6306865e81a3153406843f591e60d7a1e0c3df0a1d012e1ef804a877714bc24143a18ae20e821d2c3d906c50d7643f88f881df144c07742fb89c22392154c0b305510bae1ee836285bb15dc26942938aee211a039c15500e508ce153823284f70e7443d89fe84a315c41d088e313620d3434e423f84e60bec350422b8cc60a4c1908b12825f02f4567812e83b733540028d48825f01cc76280bd025e2bb466a412f87ee06441c88005020a11e40978d4882e3204405ec0bd007601cc6fd412f83de177476d40bd817a01cc0b8812f0b6618d4702827903b608fc27841db8afa059c0c98a5c82e70fec446417180e604bc6fc842109e104be0398dfc817b01cc262408b8156333a03bc5b3047d01ce03b800702e2022c039854501e501de01d807302e2001c03b8541025d01de003817100e601dc05e853b045501de0398f65015a01da0abc6950c8901de003815702e201cc1158001031e001c0048cb11a5609ec128809d02e6016c29e864b03b60b7403b847901c6290a16ece29196209bc72340bd816202f2163cf6319590a8640285c684573d8c658415782e214840ab417182ae00ec115837d02e109ae2d9846c82e3055c0458073007638dc0c780090a4a03ac2278d2904f6027402d81e903b638e403b821f01c605c2128c1e9083505c61c6876c81e73d8c65940d58c1e01ac37580f30e1e0b4c13b80e30f76035428286ca8117055c0b882510e8a022c0b9c0090a361b7413c85bf054214f2045c17304a2055c3a28171007608ac0038009074a32e404585af088505ce128817102ae01cc01d8173045709ac1164173800e05cc115426b80024212128c1570a42055c3a2817104a209ac210825084d7166c35242518bce1e420b8c157007605c43a282dd1c7a094413c854304d6002469485bf088109463a282510bce0bac163425184f2179c12884850a01094621d8f1f0fba001c0c5849119e505c601d87451c7a0d7401d83bb05ba183c13c85010f6e0f040b8846f02960d8440b83a704a10f064c3846f1c690d7601d835c87770b7401d835d202a1d141dd83c1000e33ea1e0c4290d82093c22f888b0b2a0d821ddc74500760b741ae898708be1b0471e435d8a4e389a16ec157007619b216dc56f048f16cc1ae41bb848e0cdc0dd42998b563cfa115c713195905c60038cf482af3d9403940e78ae2039a099c5ab19f104be7b18cae81cf0e74407408b930e08ac4a2407784f61c6c2f040738076022c11680a90076022c116800700e62964649407380e600ec045822d01ce01dc09787bd124a07bc52c800702ce064c4168cb4825f01dc4928e3705c638e203bc007001234a452c8c89031e01da073c073000e00ec045822d01ce000c1e087bd124a07bc00d8e2b106e38b2073c0070012349c4348c7a80e70b6c01d808b045a05c40738073017a1d147234073891202f403940e7800e04bc09984df14b224943a280e71a1504ce0ab8133053104be0038009025e0fe416e87450006003464742dd95a204ce3db8494825f00243518b6116be1ef43a281ef1ada055c13c847b02661d7c222812f07ea0ffc24e84ce82e3001c01d808b045a29644858cac828f051c6ea407389ea0fe413c817100e61ddc0928f7705ba043c25f83bb079e001c4a28cb089bf1d1426f418d83ea10040c644df800e296467d449584f21ddc27a8170891302f471a43c1995e21a471340bd85ba138c05e8ab485b700ec045822d05b6001c52c8caa85b700ec04582db04590c9616e87bd0f521932106c2dd0f7a193410a820d025903ce375860f05ba1ef414b86cd01e61c22174cac3064a1e6a106c4bf0f3d03ce30786eb0b1d032610686f8817b0324001408b811602b4079808b00760ba41e080bd0842362205ec0bd0a8a063c2d985eb10321dda22ac3ef03d2175a210c4c902590f061e08d89007603cc1be82e88783002401d808b01e60ba41e080bd0a8a146c318818f0c6a1b7413c8a5d0b7e12221e0c08b0a4200ec07980bd05d10df62d9816d89923f3443b816c85d30ba46c3840103ea38dc21089ad1c721ddc3db836d071a00241be42e99b0e07d400380091c4e38dc0c78f4b0b5638e469482e9195d03ce04580ad011600ec1e080f308aa362424a83a50e8a)) (q (ReplayFast.packedGroup 6 0xcd476b830981f63aa210fc003043e39947348019095e397210fc00300320d9452c84c30d9212841828495043e0bb476f806d1d550c16261809987c22a9c1e5809913b90bb60fd821e85030a046d6413980da36ba052c3c5014a2324757410982720422174c3c9079a137426a42b393d63aaa036c70d00da0242152c4210081077666a81dd19bd0a6e247851885031d3c6dc421f8482337210dc7370e6a1ecc3e18902842b117476a41dd99a61d3c66e41a587be0d520cac47108e611340c8c8c1056505c66a6800519b505764cf80ba820b204c70240fb880207d43ef409188020242070c40115a1032e37086c880630f7c4f0402f805e3adc0188ea91da2141c2d5861d1da615b4184857b1a8e001466983e702e2187405980e108b219dc23485d4805f00c46fa803b0e9612840658613005e08ac06cc3df15a6082c27582ed06c5032e01d80cb094100be19584d711da0b1416780b30c3e15b42bd81a500f600bc0ee821b0bae0f6c07d846b10a61a4c23f84bc8197012c21b8034806337ec6ff8df500623ad40658195098a3d8a065cccf072200ec0c8821f1d7a08cc6d481050502165c0f784070d1a0754344408b8796142c03a403182ba37d4065808b006241e466840319cc210ec0c880311d9200ec06c83df04162b4c43e84eb006a0852018c19100763b3426585f9065e2a5c7ac8f4b14ba271c3d88ffb03de09d40188589039a11dc342865105763b2c3bf86be81b300ec76688871b55022e6fa815d019641e406c808b0722064410f828107e6109a140c1d7154e090e0028d4a842b14247d9408b81163d9206cc0d90466127206cc03b035232f464b84cb08020b8c5b2892719b23374045847704862b4c0f5828f0b0e03620aecdf5019605746fb4105872213e408288151d7906566d486c905c63af20aec15d1d8e00ec77388b3154a3b94589822b039e085423d81ef0c260d743ef8ee300960fcc77083c9079e05da0aec0af007605747b188b3154a2c4c115821503de184c1ae804b1e96064466f8cdd118a33620aec03b154a2c4c11582150c2608141ae833b064e012c5738129032a2a9a065cdfb1bea057475a8ec505020a6c0658eca853700ec2718ecc850302cc7b18cd104be00146a2425f87c20f1c7eb415d9bfa37d40ae8df684b70f7c1f383e306c50576059815d000506a66dc823319bd057600986c9007605747738db1080207d435780cb1dc9057601d800d02ba032c0d48c9705c633620d4c463072206440d4899501f60ddc2af89a3136610042fc8db28487075c45f837706dd06a60d48233880207d408241a99b721bdc6db41a58502097c18541858bf21b5c38e8f9d1eb20f3c41e87cb0f5e1712041c00702d6051c31a8f9d1f720ecc1148083053632ea0b5c16b00e606142da8e5b0b5e16d4003827900e60ecc11480831a1a16fc0048c90830b06940038184834b177c0b54185876608a40418cb882d7001c1d98229010605ac00e8ca8821f179c0c281a9034a090c086810f060a14e4367422f8b6a11b20b5c5b302d5082601a85d682d7051c1d982290106000c23684c90d1d051e2678dfd000e0ecc1148083099e32c2035c0d1028e01ac2c08868828f01ac0688869028e156206aca591bcd0346035808301a2379a05ec0091a51020e06a808301aa02f40358011210a0e7c1af83cf04de05ac2148da282d716cc54040bd817a051e1cf835f079e0d8422f80110b66293a06ac06b14b2010205ec06b017a03460548868817b133c2548e70817302f4001409f87a2082203bc413039901ae03b8e1b02260e7c03b809f099e035403580831ec60d84137845f017201cc0a3872701aa133c03b809f022601ac0418f6304de0e7c1b0845f017201cc3858e3e81733b54768870b017a3b5a035c26f01aa044c1cf8077013e05ac1b0845f045e01ac28386bd01ba18fc078406b80ee027c075839f022603540b5838706c2117c11787530a1a15ac008806b091602e40a484cf0e861e8c27488e1070901ae0b380eb0022133c76880bd0b563b4c03580d108e908be03986bd069608bc79d8dd11e86063c443422f80e61c2c27a416b80ee03541cf809f06c2117c0b58077013e03541cf836108be08cc11740b982261d4c425856309160e7c1b0850d00221e1c1f88099086a0e1405c87f4845f0e7c1b0845f070e15ac3a98011137621147e6879508ee12fc1c287a30a6a1b4c15d82d31f2608bc76a824f11de12b2119c07302d726ec7e68fe70996374c3868f42828f01cc22f8fcd099638fa06ac07709523832035c06b0dd6035411985050f360ba4152409f80ee133c784826f09523cdc7788279013e16c42d58f391e6601cc3ce8ece813f133c2548ef104de3cdc13c809f04763b3a04fc0731f260b0c79c407780ee0e7c267809f0b66051c1af83cf010622046df41478226133c04f85b309521d4c77783cf025e20e47b9409f82d6051c041c39f06c20d7c28680110292122c1f884091136027c0414147899e0e7c2d9835f079e03ac2a184cf073e09a41af83cf0a920e1c2b5839f06be0f3c13780111f3a3dcc4948825097e0fcc1fd8147070a09e47c9847704b515266de842987f62c320b5c4a902260e7c00884cf085216cc1af826f079e24a44218f9d13120fcc76f8f451dfa3d1c4128f51070a063c13c816b08ee17b2214c113073e) (q (ReplayFast.packedGroup 6 0x3b601387eb1bf1019629484e680bb0e7c4b582cd0581012e1668909129e1d7415f830706e60942013c02300960b9c025802300ba02cc2dc83b300ca187c013809301b205bc70384cd20f212746fa82b91c090176025802311fe019430f809301b201746fd40d985ae0b8454e823e812702cc30f830d051603b43318249141a024c47f8272817f3fb417e40b1899a04b2025c023009602b405f8f6515da02c205fc1111bf5012e299804a816301c424e407580be02ea025c07500ca012c6fd40758046019403a8ed71d6e3b546d6806d13fa3aa203ac02306ca020402ec0ad00ea017204bc36108622af204ac2fd0c4210bc0ea404b86ca008c02584a1012a02b414d806f15da01d404b84bf021203d204ac0b109c20d42025c03100950236237861105aa0bac1b083a50ada135c05f84b705fd01d60568aed07c22a9c00183cb003201d4084850a8103138455783bd158a106419682fa80df02b423787db0f9e0bac1d284d7090202fa032cab90045011e2a6852f0a6e056a017c5bd03d20f942ee821900c1008e01184c5004600bc02388111d71011e011802f1022008c01780471d6e3d946d480651d4a01bc75f86150ec23aec1198aed199d01be2d983f708f61cac2a88041097e0c92032c0471d6e166c4f58ebe808f00ec5358ea4805f37f404080470a0e29ac0468619051e198c4178619051e198c02081eb057601942838aed1ece0254017806f01f21f0c1ca81251eba11dc1b680d3071a2b941b0402f86ca00bc06c8ea8811b3b0475b84c71ef10206535804701022bb408281dd1ece025402f81391daa3bb47588db71a9e131c0fa808d0efa1c6209cc09508f60a041b881390f663acc6a887370f4d04160828ed51dda3ba42638f67110636da082c507020904e623d874f061104167b3830a81033b0475f874f1d6d011e1d98365010229ac01787630ec215bc7fb8ea515da041402380ba820b12844c481531eca36a2040c0810b2e0f7c1b283b3020a00bc4a280ba820b02042cb815c810312840fd8aed19ba09047b2851c8047008c04081050a663b3a09bc3fd03fe0b4c2f98276825f2a1c4034105811610846fd408b81520102040c0230102022c01d89eb1be9022e29f80cb1c02022c1fa83cf0196128404081050452183437281f31f3a17e438e8a691312073c40481150392072c07581ef05761a1c08185f0811714fc04080cb0942032c700808b020b13c470385031c05022e30681f31f3a17e44c4880901160f3c38e8a69039e07240e581ef057617c470381038d4e1362045c3c9081e22d2040c53f019604142d58e0080d31ad400081ff03920f4c391808103da1f3406187f08087045457381ed039a0cfc16f403d800207fc1fe83d30102167c080831d0d15008e01e8043004618543b08f6500d23b3c09782b280e316cc53f406993d62bb430a876100d20834152406999a6022c75440239eca008c7678daf15da33545358eab03ea08cc16d8ed8804702542838aed00ba000c00c805f004601a4038810308ba022a081cea91b4e22a475740719d6606a4773405f87de0d2c0f485dd0f16017a011c02300e2185c06cc56f031a36b2038cea91b4e19fc22f882a8047025476b8cdf1d6636e440c821b03ea1ddc03880230bd5022e6d682331da101a66668c9719a633640b98cd680bb2bb405d403d808601747b286150ec200f401d8aed011601a46668ead07220db43db86c9065e3aba034c577052a01a4149801910aa0e2c067408b87e61004553849480bb010c02e8edf0b622bb466a8f651b5e29ac755823301163b6202ec05d0085022e2b7818c80bb29ac7b2810904520d9457681db00ba036408a81cf020612fc04584450b6203d4025c1d70416012c21b84188117022c001410986760d1c102872282072b4c1e583cf07c205c42228177021103661148aed03b601741b280d9097e040c1648305088a16c407a813703ad03d60b88445021204e45e58f8d0dae0f3c15d883d1122148a06ccaed03b60d9456983cb079a2b1425083cf07ba0f841dd84190a6a05c47b0844501b2042409c8f8d0dae10f433287d50c5a09d407a41098486336206ccccd000a350a02ecaed06ca1ab4084811501b21e6402e84bf124e11dc0f28529076a13aa0f2c60d0ada1ab406c8799079209f44d4854d0a5a079202ec60d0ada0f2c1e68ac51352017420c854d0a6e079656680e90c8619ac06941098d5a0d9408484dd026e075c0f2413787860fd2081c1370206073417881ca83cb0f2417483d913520292084c3cb079a2b14084841883b70fcc20083c9079a075c6dc8c971b4e0f3c25f8db3027236d43b180591b6104e65e5831502ed0296306869308a1025e252899f0aee0a540348019019e2124074854d0e0e0d6204ac3f7080236b2021c139008629ac05280411bfa025423d8f650ea236b404b8ea8814b010c0528edd1d563b3c7b2827907ee16cc1928daf1f3212fc1bc40a59c0a3d9419284bf05462d941fb83e8812b108476a4043807629ac7588eab012a029201ec03d008504e609c81db0a0e07940018019002608520f2cedf1dba0cc476741db827203ac1148a6b15da000c7b286c9022a128404582ed03b5022e1f08aa703ca022a10fc4cb0586115a09cc21f0a0e010426180030032085476f8edd02723aaa10ac30b042a3bb2185c47b0502) (ReplayFast.packedGroup 6 0xc4dd8f590f2a1f2c0ad800909fa34b421c825502b2171c6bb415b86ca02640ae414f8b5616c46bd4137806a00cc1b280990012003c00186c90aca34cc409851a825b002401a8033025a003c4f580030a3a146c0fd8d32825b0024364851d0ac9043e0f386530aee043a070c0e11c69043e142800f030e22ac0c440e181c238f2068c3ef01a1020e2d9808281a307a410440838b563c3203ac6df09a9017e1ea907b0259012e2d585b11a1a0c5c64840358066001c05d8075196a147444e844e806702e40198d850066012c01a808300be389c719800f20b210cc0b74083810600cc0258e29083e389a041c035006638ca034c46f1fad017e0198998809700cc04c83030067017c019804b00d6223a025c04b026e370202fc033099e01a403583230066017c034803300d6001c20f8cea80d3111c254888880bf00d4019805f00d605c202fc44709bd012e00e804a806701a4087803501a2001c0048033010616d4648805f1a1900ce67c805f006505162d885b319f9043e034800701a216ac0418cae80d3111c0348113017501a601a8579028a0e1c2bc810f029e111c034414f87be09b47d986370a1d05162bc8387000e00742bc81d1069e07bc1f98117196500d601a8e19006a05ca09bc01d0af207441a782ab03de0fcc08b8dc2806b02e409b818d016e053c0a2815b07ce00d400484551a4d056e0c985691eee271c3b2815b0c61063609b81451331053e2d3814593d605ac2bc84f700020b341a781b9073622ea09bc137201237e209bd009133e2662083c573042103d60038cba81af2ae400ac0d7002901a600488ac806700240038c84802b07fc03485dd08960054011803320020ff415d80cb01ea0c440a28107026d05160a78f9100121e4c44c8d68820f16cc79a4069889600540348107026f26242b48f5d1eee18c42298540820f16cc2d58f32820339045348e42802b04040ff80150bba194c019900107fa0aec3de84a50c5207c411680f5026e041c782814f1e6104de013818d001216cc6b640f5806604dc07a41018066040400a81370289053e7c880090f2a18046b1414583fe1ef431483fd0ca607c411685dd020e0024457410786fa3b0a080c033002a040409b81ff004e17748008888820300cc0ff83fd05a609dc15d81010ee209d4083410183fe009c2ee83fd057603d40048007029e3e4464640f583fe0ff41698277028a0a442b587230c521bac3dd864301ea1fb200ac03303fe0a443de84a502ce112c00a81991e5a092c7c6832f0b5601a47dc8f7702023c820ccc4a500d206342d98298831b26242b48f5d1eee114c71e4015889600cc0ff87bd002a01a4116818d032716cc3a0418d8ad23ddc4e3815b8202389a00ac03303fe40040e481cf07fa0b4c15d87bd0e4618a400a802700d208b40c681a3030209d423d815b020e0df47868a690b5621c20adc47b020e056a0c6c007102604ce2d9813282b73c2c78a83f70849041e0a7823082030c4c2648878817f002427e403d87ee041a01bc18b052500ce22580ab01ae02fc01e8101031a00cc7818f090ce2056a019c18d020202fc01e8147058600cc2bb8abf133900ce080818d01d602fc01e81ff089600540c9857307fa1c8c16f833d067e081c18e831903820bf431080370066178c06941938586051c4ce827504621e3c7fd854105f21b720c6c03d0319040672480bf817e15e422580150952179c0ff8199068a128c111821d0c4204040e24173895211e20b8c00719e102fe22580ab02e6064c05f8f0109323c1a05fc44b032638cc0d4817301160b0c26384a502e238c441f8a3b0eaa0fcc05f41a9832605cc713419382e6064c0d4883903ae09ac25285b10ff23c3a0ebcf110b660fdc39584a51e2d06a60c981a9099608bc0c981a902e6087c2528e3c835305cc0c984211c7d064e0b9818d8116112a0b9c7fd007b112c370803c82e31d9471884cb0e3d05760048d34807b1ad401e415b82a23c220a3c5b30b623ce207cc0f91d71008e0118ec480cb108c0324145856e0ab43f64143801234ca09cc4d10b4904962ae869707561dca08fc7e7104d03d615781c1028a09cc1128784817302e40a180f4822b0b5c057828b0ed616140fe87ac81db0b6440040b9804e045405c40e7815a0a6a05cc0ed017203d40358011073e01741668447037205e41b440b988f203d408f80b901da039c09281390b6637d40fa815a827316cc6d38db1027218d46db413987d6325a092c5270da20e7403a889511a212cc47140e781ea047c07680b901ce35fc03a8dff1c02106c0e8411f81ea02ec2238dfa821f00742bc85db044a27ba073c01d0af2051c2d983b3073a25e44a780e708ee14bc2e483f3008209ec20b87170b421b4425f8691021d02e623c80ed01ea04942d980d7023e04e46fa8017017237fa0adc1931e9504e600b857101ce130c216412584b237ea08fc0f900763aaa076c02701da04562678df88103133c04040ed81ea049403580ed0272056c084811500d60b3436484470f322b9c0bc837f023d056e23e84050af20e7c45d899e82730174035412588f204e407a80ed02b620bc07c8075024a37ea0adc0f5088e02ea09cc47901ea03b408280f901da03d40828e07093237ea092c3811c010416206872913e6107413e88f106b63f5c1a140f9828e3b3a07ac0271bf1)))) (q (q (ReplayFast.packedGroup 6 0xb6433c40cf835e34c2057c1dd1a5d026e0028cac812700b416c87fb012604ac800832102ea1e245364093805a18743fd82d9028e026c049870913b60a5a049c02d01263f6204dc3292001024e16c861d0ff61124800814702b6217c2a9405d9ec6361a026c199196100b60a4802d00ba02ac08f82630c26218c42082cf058a01ec3dd869b0136013202ec02d0126098c30980dd109607b40b281df01b601ec02e82cf05121a7a049c02d04c6184c06e816702ca058c22182b701b500b60a49079012600b405740a38ff607240e681d9119500b63fd816706a6076401681b300f602ac0fc817e805b00b4245814f0b560772016c02d0236059c067833d0cb227141938443014619f407680ab0f19033e0f7835310be3e040b1402d86a607643fd802d039a0b3c03d825d02c61f1c15a8353023602ac7b2810d01a612ec29b83cc8127122c3fd8093154a2c4c0ec832700f6217c4278668815f033c245802d036e07cc0b286bd03b609840cb80af021d04360ec81df0156233c0018f670036050408680d2821f079c08a810e83e700b40db81db03be065c05781f30d7a079e00281e71a5107ce01681b703b6077c0cb80af021e04cc08ac16d195d043e6f38ccb198a027c63e410d9432125c1b040cf8916033c0168349079e0d4c0e781991a0233fc0bb8d0281db15ec2b6823d04fe0d0406984b906c1033e0f980ed091600b40f58f191e4a04546b2810d1f5a073c3a689bb0fc63f9c06740ed891600b407681f6821b3c647928f271aca1e8479540af85ae02ba076c02d02ce043c0b08a55042e1f8c0cc8cf5190e33fc68180ed198502be057810c821f00b408741f984c206cc0ec877b00f60b3c143824d047226e419b835e83ef043c0b241f3805a122c35e8f590f8a066467a8c87007a33fa087c1cf0332043a0f8ccad035b001469340a393860f5a02ec55509661bc4550401180220b341cf805d12d623441b584b5035a028a0f6c25d11dd06ce12e81b302c507ae2b88713073a22544ff88d111ee1e8c1c1405f80be34d20f3c16d1a3d07960e88d2883bb001465a41dba082139a0e8c005195d06de47b874306c5065e48d893d06c5017e0028cba805b187c11582e7005a23f4127887303b6133c0cb861f0166116422f81d0805b00b402f81978c3e02cc0cb845880bf187c059805f1bcd00b6173802c835f001465b402d8c3e02cc22c802d032f0cac01584f280a70f041b7856d036e164443f402d90e600b40ed80531cb238ec2da8d311ca60f4436d405383b623f4127802d035e38fc69a8e5707a2014c46c838d08ee0d7c398819683b723f4439861f03c615b42ce814d0bf606dc2c98562835f187c059845908be0edc71c84cd07ee0e540a884770f86065c7ae87310d01047e0ec81af100500b630f802d05ae1fec45e8663109a05d4190807a805b02cc47e826104ba047c0f081d300063fe4016822300f6100c16782011099047e285811e826337740988dda83af0ccc19c41d19c5e389c71688e9077e1fda0e2c493089907061b18361075a13520ddc4cb09b106a60da81bb11b9068e65284c3192506660028d2a832703bc83b41919a3a031468c418d8a9a12ac27688e683130f7c1a4418786ea08420bdc9b113720f220bac1d9205e05820b9c5fb0c12158c2ab885112f5034620981cd01a207220b8c1d900f505ae2d989c080ef0bd403b415b8c2a0b4c37f814785ca1b4a0a2c53b09dd04de2a68190825f16bc409412d85ea1ae426d812e824b18542a584db0dfa28b208ac1150b5e16d479741238a9a103c17440298052072208acf1d0b5a3c8a087ccff190e340468187a119e9041643b897081f306d424840ed87a2210a070c1f511ad037e0c580d782c6058412781cf0e5903460ec82d100f5033e0f78f9a819315bc09240bd899e041205bc4cf01f102962a680a48133216c06f4093815e048a047c3031bf102360aa816a810b05d400e403582aa00d2041c0d70039005600a801c80fb0e7404288d0801b0034258885c80670fbc50f81e906c6018c2ec851105ee1bba018c0310119007605c803301260072025c03107be0d8c287843707c5007600e804b20f200ca025c461093a00cc16e80830096001c0a2800700fa33ec22e8d0e80fb001c23d80c900f9012e041800700120d94025809903f6323a041c0ed006501f60fb8cfc803b007471485a70066266400787590082389c26485ff1b09007600e842b003a15e4019876b0156045414581f9019e1614254838a806700cc0138035806614cc01a83a30a3a361a01ac033006a01f404780bd076602dc0ad808314fd02f603e8516811f01f40048d250a3a386a03ec07d0a6600ca03ec03500fa04b421d800f0a82000a03ec137025a00d4019807d028e29fc71a407d816e02f403e815b01c101f605e80b702b602dc1b2808f001e089c0018e3f1c6e38e429284010bf203ac265807d15b102f606880bd02e2043c1524171817a038635e8a7e81a30344070814714fd0386068817101c20d2c1c68afa82e303440ae817b0285034605b800901c20f9c0688d691ade35b42d88812826f00d405b812d006604dc4f580e102b70f9c06840e181c205662d9844081c315a453f87b701c104de0968009006627ac05e8d2b0b36050a096c137025a00d401986e50012003c36483650132053c1fa83cf016e) (ReplayFast.packedGroup 6 0x1d9a027c011001a059c3b1804f1c5a392c65a823300163632027c011001a013c3b1864b06920d4c1e781cf014a001403640a594d232ca027c011001a1d8c0b3804e80ff27cc05e80ef00fd027e27d82cd013d017e1a981d9069240542bd8a49025a01d201ec35303be07641a483d9019e1ae417a86cd0a9e00f2005c35303be07641a483dd07b218343b0805f009e03bc06780a500f6002c26a409f83721134570409b805a00340088489012f0b344b5839f0389022641988950c66238a03ac3d9089a01d2043c35303be0764524807b06920f741ec841301ce0734053831d010e103c460844d0dbd01fe1a981df06920f6409180d1089a135413289c30c91017e306834907b20654071826502ad016626e813b05a2042a005c00b118204fc2098088809f0d241ec80ef014a0d4c0ef81d90236036c1d8826506c21ae403d863d0cb219f201ec44d038100c603f80308053033c30889e108de01fc06680ef09ae1904473848710b100460a48011121600a2008c02d0022386c7138029001a240471a80c501ba38f2014c48b002200b4694802900d60742014c0111c6e389c01680111c3634a471c800d088215a47ac805905c61edc3aa87cb195e361c04b80cf109629640148e351bce38fc16184cb009e03da008c48b005a0044035805f015e00f42d784cf001a0014026809f137632ec45080ec807b16bc00689bb0a761e946994011801a00446978e2d0e66390c2108ded14b20772008c00d01920044693803d01350046064801100be003401e80c10099032600885af019238a4693816d1bca001452c8cac8193017c00880c907a2095a064cd2d01aa032202fc48b005a039402f8e1881cb00b40728e231c420034399802d025e3872072c00d0c1a03940168e211a4a0f4412b8e1881db14ec241405b83c2199c0e9826714aa088c02d40db8c1a059406d844281cf23740da8a7b130e0ebc11080e681b71a5406d4097801a18444f0846f012e205a073c63d0b51038e01481d90f9a0582014c02900ef077c03b402980520592060c0c101bb0034524860d037a15bc3a28691074e0fe40c9826706c620ec22684770a62198413a870102e21cba06ac5af131208ec7ae87c9101209d47a783f70bf211dc08b85ef02d203fa067c1b1148d03262d780c9018a05b453f8d4109860642064ca811ae1030602680c5090500f642581b514f625144c383af0c7a0ffc2d4401192020036245800d007a133c1a48353002206241e7881b039e03240578a69025500f6245803c8127078410981d3073205943b78ab30192295201ec093001a00b40358167007a02ba049c00d005a01ac0f2800d012600b403585af0036000c0b6868f0152079a049c00d099e00b4035804c80bf01ac244403d83c601ac26781eb01ba024c0b0400d89160034060803d019e01240e7800d00be10ec1a480f9079e29a471540cf801a07c202fc00d00be03060a48e2c80bf00347148e2f007a0d241a9807f079e073c0bb8e32801b003401e4049909607240e5890710cd00361a4835303120f3c0e7800d1ca6012406780f914d23932024cd31120a06ba006c35303b2077c1a483dd031200b4024800d1c42031472a80af00be04940ad80e300f5017e52c8ded1cae0b0c26586e30c550036024843b03120d241a981cf07b20f3c0bb805f01f2030406280d501ce05e45348e4f001a04940e040e786a607640ef834907ba04dc071807681ab0d4c0e78349079e29a472840c1887603e401681151c3d017e1a483cf06a6073c02480ed018a05dc02f806d01821d1424140c194d20014659406d9a661d145348d2c80930d241ee8189005a03040248e431c4201fc0668e570a9a135c1e688c11b1a01b472a853d06a101260608353039e0d241e7802d02ee012406a811501f2390206ac353039e0d241e7807f164629a414e8e510b32396a066c3d90d760702060c189015e0d241a981cf079e05dc026807f00bd012670e807f1c4900f6024802d019a012471780c11c8a00f471d40c19c7600b406080cd819a394a060c5af14fe2ae46c740498092030406a8e27005a039c0788e2c81cf16bc0b68a591bc9035602480c101ce052471c802d1c36031471e8d29109616dc06a86150e8a11047ac8e370c0a08ec3e585f905c6361c261810d023a073c341804f02d2069c0e188cc81ab38fc28180d481cf00b401e80f10b6605b453f84c1029d00f62d7816d14fe15a47bb803d09fa0502024c0491a4e00b471380e7019a38b2073ce29005a38642d78fad097e039c5408e30809303040168147009203c471c4049805a012471b82e30a820172071c0e3023d051e060802d028e05d4078c1e301ba06fc0788919155505d62d98a7f0a7a053e7b28d8c828f16bc53f856902ea3ddc01e40c1818207c40f280ed018a051c0a7802d000a05fa0a3cc7b1a6616cc30b81470e8a34d20bfc0cd1969053e2d7816d14fe00140d140c1818200b408640c183c602bc0f8814f1a5232bc19780c10a823d946c384010f4d053e2d78f5914fe1f140a7800502eb344428d8f64829f00f463d4147913e34b20a0cf651a2104ae40e8cb28193133c06483a0823f06c41d4855a822b0d241298352821f0f3c1a4404991ba06d453d83af03be01242ad410d8c4a072a076c02d09110326064839d11a1024e52a834d1566110a016c02d0126)) (q (ReplayFast.packedGroup 6 0xd4c0e78349079e062465a8a69014a341436b8d08816b15cc08381a10b4616644e8813880db01c4706404b834a012a007c00f00d902ce0078152814f003c21340a5801e08d204fc00f1f2d02760078fcc8137003c7ce4099801e3d6204bc00f077101f600785c280f3003c2e2406f801e17ba034c00f0bbd01760078f4a80b3003c08c4053801e2622027c00f1025011600787f2805b061c02c401d801e00746c383f7065e24a43db8892803b00746c780eb00b202e403483a2803b011405c801d005a11946c1402d805a364a022c02d1b26003c00e87f30f82002c6c086d700a6013c1618bcb1b1612fc38e85c10089013e0278dc080a7068406b404f801e0612022c177079e0f2a00ec01d0eb6241402780451b01013e00e861f202101162678045001614ac05c4045801e011400580b902ce001c7ac8ca10f8a013c64e802d1946187c0a880d902dd013e01684e319450116007800b017202cc0038569099e326c037804f1939007600e8d81001641e424e401d816600b400e830f008a15dc146831e808b007447e824f0166187c22c845f00ba363c2678045001e075a022c00f003a23f4059861f08b2117c12784cf00ba363c0168131076e1fcc0298079071a37641af836f079e373c022892880a7003c00e88fd0166187c22c845f049e133c02e8d8f005a04c41db87f313123d7403c8dd900a601141b640798f8221ac6c8405d90e6007202cc00b1b02184401684cf0b9e0004246805908de27841b08431076215544e1818d0312064a02cc00b1b02208c2c140198d5a006403a403b82920072019c1a1029900b601684cf1b0900b629981111b0d003e2d9800f00ba025c019802d1d52122c02c40338066020c0f1848b0fc2025c007891900fa01e401d407d8fc201f40e34097831200ca016c00f000e00b2044c1ff039100ee002803a80bf080c09e403b8b6235ba019c05f0076020c45c815900ee0064019405f8076020c45c8077033a07fc14187ec8077126c00780070016056401d84a080bb001c0074059800a354a007c059001e0172017c48b0105003e007848b005d003e00780971952017c04b800f00b21402007c00f00b2005404c8089010b067c2c18163010a0a9c0ff87ec81331f840f181c90396275404c8721033a057c13281728133078c2b3897a801f026404b8059005e026c2808089033e003c430858320b202141fe820705bd026e0a4802e8133025c02c88ed05520b3c0178099029a140204bc00b005d02360a584d5128900be041808d00b216c42d580b902ba00bc72b408d80b201762d985b11c7d016602e808300ba01dc0ce814d00b2017445e807680b3017402c800f011316ac65a405980ba01d402c40778fc201fa03ac7e106a60d241ec800300c2075403a803305ea10fa019c9eb02360cf40ce882302fa058c15e82a70562034c4538301006501d63f0807703fe18840ce80c3030101860cf80750b06058c0ff82a70ee1017602c806100ba126a030c00b0075017602c805d00bf1b2412d86e080bb016439e814900be333202cc05900c2017203fc079087d018602c806100ea01fc0ce814d026501fe02c806100ea1f8403c807f038e04ca03fc7e100fb07f43df807a80f30b2c38d40758b06122c042406180b201843f081ff07fa07240f1807702661dc41c988ee80c3016402ec00b0292017202cc0590b66020c706405f801231fa02ec5ab0a25016603980b880ab044c016803d80e603d201ac1c30b1a0582019c54b09b628b2018c0310066129401a40339c1200f401880550f4a18d40194055807a0154035800719510156018803d0aea0554166812100aa09bc02e863500b101762ba8121099e01f202cc6ed02aa134c30180590816001c671849f19d101660038ce6807b00f470680518d5a235201ec5331c1500ce01988d4806305540418e09007a055404180311c1900f62d98031007a02340aa808300d61392027c7b7145e1f3a01ec1550106385c01881550106382c01e859b1c1900f67068e0f015a3d9453f8d80806305540418031088e2352018c03102aa020c70b803d000e32a44828e0e807b07ec705403182aa020c01e8031005e1404088804e805f177439f83e50b7a2bcc2848061005e027403c4031807a00c4088829e809f16ac77b403d82aa020c24d843b019500c60aa8083001216c46ac402d801602e2014c2c71b09004602e8cae801b02ec005c48b0292002c0068011012e002c0068011013e0034008800b00520b3404440298022002c45c800d0f4a01fc01480510cba393c65c80e11b2100a604d800b805200440068049039e002c016834900620f3c1ec80e70202013c01e8a691c5a051472a404f814a3882014c00b015e0044016800d02ce017c1a4835300620f3c09381cf03b2077c5348029007a021c03a8a4900f601640268483095e09e447580b51b0900f60808e2b095e393a014c00d002200b470c8e1f1c4a3874711808708f603ec6c1400b8022003401681670c1a013c0d480291c4238b4725806f001600f47218d8d1cae22e420081f514b237b403687b50eea20341b683970bd501b616181ba8053013c008800d0092077c067884b00f6196435c81cf03521834016811b069200f401481970cfa0f3c34984d500b222e4052810114d239440368dea814b29a470f406d9f3a08d426582c30206) (q (ReplayFast.packedGroup 6 0xe2678007004e000c4a280c7079e05ac0084003800a002c0014015800e133c00c89990d5a01c4657400f800a002c05c818f003200f444380038006004c24e4009800a002c05d80b9003a00241d18d2d03ea063c02e400580460014705801b000500160078d8100da0064002848b000a00a405c825f0061001600a800504e100a600a80051c1d00060008046804f0004014401180020042012c0011ee1008600080f2803b00047b14005810600ec04180330042020c01780850fc2009c0158025022205ec0508081005a1bb46c78045100a00d40028dc71a2e17a46e586d700f2119c03e4005803a327c0028d1a803b01143d8809b0faa007464a8da50bf20e4406f858a806b37146ec801d1b3900ae0528082804f020c017808500990096000844a802b0054011c00114d500860009008802b0224012800100420d4c0ec81df069210ec07c80230366028c03d80350cb208dc40d80150ef608e2011c0231c110086000802300423822011c00115da013c0114025800206241a981cf06920f3c2458039000a01145768ce50542338a011c0b9045200c200cc00115d900560008244801f00047b240038006000600780ad00020054005802300321ab4000851e8033005400080ad0032003c00580228033029c00080a9015a05540208e3500e6005400080ad0c6202c47244015801e0064000800b0156005200cc001015a003c0058447053e02e200ac0b7000202b4055806b08c1003e00080150a8d0006000890b002a02a4055800f088e01ac01280190171009602d8092801f003c0008015015600940358270804b006405c8025039e0d4a012c00f002a00044858e11001e005400081ab1c26043c5344019801e000400a80ab11aa001c223806b1951003e000800b001e111c05c801900d202ec13781428033002c000800f0172111c01b400f81560004035800b001e113c6fd400f81520df400580408003003c00a80011c1a0df40124001801e000400a805080030094007801500ce0064013800f0056016402481cf029200540008349079e015c030803f075e017a030c349079e01240e78149002a06d402fce1114d2384a02cc015001e013e24582708057122c0078015005609c201cc31b1aad00ae0a4800f002a384c02481cf015a05241a483cf005629a400780151c2100ae04380f8801f00640058027004a0df40158019004a01cc054803900c61ab471f8e3909960b0c2328fb1013638ec0078e3c807301cc25780091a6a0b0c04f8009013634cc0078d30805702ac0158e1b0d5a00de0048514805701cc24c866e804b009400580b9004a00ac35680be8057002c0454025802a13fa00cc765002a006403b86ad011d00660058e0a802b02b400a8001091a02a4055806100b2017c01280390af21b6401b804f005602d46c5801900ea00146b98d751aba14846b540758002123405586551a0e33bc2908cf68057013c056801500c205240574025815a00540a480251c5a0094318802500be016403a802b00ef0df471340759c66017e0568015029200044f5848b00fe01dc03a833d033a208c14181b70e1205f40c08035142d01660128765015202b400a8001091a1b64134838d0292062c242404f815a122c00a4037815a005403081ff133a21d4061819b012a199c179884c804b02b400a80a906ca030401b80cb009e016400c802500560ff46cf4059806e03041b2804f00b200ae0568015015200641a98349039e0f3c012843f07fa208c0bb8d8e804b02b400a802b06a6077c03086ad06921f844be811b015202ac16f831d067a196402f80d308b6009202cc0370d5a013c05680cb002a02a400c8e43015601646af8d1b094a087c6bc4059815a005403081dc809f02b4060803701960054000848d06a60d240e783cf1ca229a472b4037818202b404b809d006e10847244037815a0054000848d1e7a3ce40a480611e8233f42fc8391009e016401b8f42813b02b400a8061015a02f471a80ad002a0004246809709960d9404e845f06c60d8421883b10aaa0312007c60d001d03160568015029200bc1f840bd812e02f40a88f7708ba02b400a8149015a03241978cfe812f02b400a80a91bce018405480ad002a030406280970932330a04bc0ad002a000424684a7015202b400a80c1018a0e441fb80c906da131c3d987b50f8a3ee40828096818b00042468e9f00c2227c66540c1815a005403089eb018a030471e804f018a02b402686ad0a8101fe0b28163043a067403f40c5815a005406283f70192122c64382ef029233fa064c89f015a0054000848d0a8903160568015000212340628751094e03143a8889f0d1d03164f58421015a0054000848d01521c1444f8cc8818302b400a800101961ab403a40bd815a018400a40b584d2083c36c40a7815600c2044c0510171018e32783ef143e07a41ab806280cf0df4706403b83c6022401d40338fc200cc0bd80a71041006603381890031019e1a981890fc205ec03380a78ae606842d1818313a210fa033c48b010a0d241a980a50056046c07e8067004a15340538823087e1f840ef807b063a03a432c80d2814f00ac1a4811b01fa122c0428067014a00942a683b111a100964058024814b0d2408d80fd0312122c04287e1022224040bd80b5014e122c20081ad0149029e24580a5000a06b40538d2c814b) (ReplayFast.packedGroup 4 0x50002000c00580b9000e00646574003800a002c356801901750006001800f000a002c05c8073076600040068e411c92391c0088e2907ee026402986af0f8a3d740f781f502a20db46c48de90012295c09a8e1d00ca04a2006c013000a003c000800b0172003422e80071c5610446564013800a002c05c800f0002003426380990f8a1c641b28025082a362a006c00500e6394472d80550b3638ca000c00d000211740018005001602e4006800f1c8215bc00280530166362400e8460801b0014001800f001602e40068e411c520046003811319610036002800b0172000404c87c5001e131c38c800d002210444cc4011800a002c05c800101363ee4361856f073a0e2400b838e801b02643e284c70e3238ac0128d8a8003003c002800b017201cc728800100aa38ca000c005001602e4039800f1ca215bc0018e4907660d94123807106fa07bc6c98041106a295c009801d00022532004c38d00a63d4404d882501322e4c37b82790cae17942fb836700dd000e0018005099e002c05c80730012003400f801d128a0f3c00a859900210056002800b02ce0204084804b011a135c1958042802301cc04c87c5172600441f6816b1b0d00461bd8e3f1c7a0244713400d800600340024003800a003c00580b9000e005400180211b15)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35376 : (runProg 6 (evenMask 217) (s35376,get4 s35376 0) p35376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h55 h57 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35376 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1188 85),Z5569,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 Z1996 55),Z6428,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2866,(R (R Z7210 u10 10) u74 74),Z2866,Z2866⟩⟩,⟨⟨(R Z347 u69 69),Z4900,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1390,Z5730,Z1390,Z1390⟩,⟨(R u75 Z2219 75),Z6720,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3050,Z7442,Z3050,Z3050⟩⟩,⟨⟨Z656,Z5185,Z656,Z656⟩,⟨(R u96 Z1559 96),Z5859,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),Z6866,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3256,Z7697,Z3256,Z3256⟩⟩,⟨⟨(R Z983 u81 81),Z5363,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1811,Z6136,Z1811,Z1811⟩,⟨Z2646,(R (R Z7040 u10 10) u74 74),Z2646,Z2646⟩,Z3514⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3852,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1242 96),Z5594,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z6524,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2942,(R (R Z7243 u10 10) u74 74),Z2942,Z2942⟩⟩,⟨⟨Z400,Z5058,Z400,Z400⟩,⟨(R u32 Z1430 32),Z5752,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z6746,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3104,Z7480,Z3104,Z3104⟩⟩,⟨⟨Z721,Z5247,Z721,Z721⟩,⟨(R u96 Z1603 96),(R (R Z5887 u10 10) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),(R (R Z6903 u10 10) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3322,Z7774,Z3322,Z3322⟩⟩,⟨⟨Z1019,Z5395,Z1019,Z1019⟩,⟨Z1852,(R (R Z6182 u10 10) u74 74),Z1852,Z1852⟩,⟨(R Z2675 u114 114),Z7079,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3614⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3873,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1293,Z5658,Z1293,Z1293⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6612,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2993 u114 114),(R (R Z7272 u10 10) u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u75 Z548 75),Z5083,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1478,Z5801,Z1478,Z1478⟩,⟨Z2305,Z6784,Z2305,Z2305⟩,⟨Z3132,Z7521,Z3132,Z3132⟩⟩,⟨⟨Z774,Z5272,Z774,Z774⟩,⟨(R u96 Z1646 96),Z6006,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),Z6944,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,Z7811,Z3395,Z3395⟩⟩,⟨⟨Z1041,Z5482,Z1041,Z1041⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6228 u10 10) u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2754,Z7122,Z2754,Z2754⟩,Z3660⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4778,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1338,Z5699,Z1338,Z1338⟩,⟨Z2139,Z6670,Z2139,Z2139⟩,⟨Z3029,Z7402,Z3029,Z3029⟩⟩,⟨⟨(R Z591 u10 10),Z5139,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1520 32),Z5832,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2339,Z6810,Z2339,Z2339⟩,⟨Z3179,Z7552,Z3179,Z3179⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5310,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6071,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2483 112),Z6991,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3460⟩,⟨⟨(R u85 Z1127 85),Z5531,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u98 Z1957 98),Z6348,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u55 Z2791 55),(R (R Z7189 u10 10) u74 74),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3820,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1209 32),Z5574,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2010,Z6440,Z2010,Z2010⟩,⟨(R Z2891 u119 119),(R (R Z7216 u10 10) u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z352 u69 69),Z4904,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1399,Z5740,Z1399,Z1399⟩,⟨(R u75 Z2228 75),Z6725,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3074,Z7456,Z3074,Z3074⟩⟩,⟨⟨(R Z666 u69 69),Z5192,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1575 32),Z5863,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),Z6873,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3262 u119 119),Z7705,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z988 u81 81),Z5370,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1815 u97 97),Z6144,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7046 u10 10) u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3531⟩⟩,⟨⟨⟨Z160,Z3859,Z160,Z160⟩,⟨Z1254,Z5603,Z1254,Z1254⟩,⟨(R u112 Z2058 112),Z6572,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,(R (R Z7258 u10 10) u74 74),Z2962,Z2962⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5062,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1444 96),Z5766,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R (R Z6751 u10 10) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,Z7493,Z3109,Z3109⟩⟩,⟨⟨Z739,Z5257,Z739,Z739⟩,⟨(R u96 Z1607 96),Z5951,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R (R Z6909 u10 10) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3331,Z7780,Z3331,Z3331⟩⟩,⟨⟨Z1024,Z5407,Z1024,Z1024⟩,⟨(R u98 Z1857 98),(R (R Z6198 u10 10) u74 74),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2680 u114 114),Z7084,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3618⟩⟩,⟨⟨⟨Z261,Z3877,Z261,Z261⟩,⟨(R Z1304 u81 81),Z5669,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2112,Z6624,Z2112,Z2112⟩,⟨(R Z2998 u114 114),(R (R Z7277 u10 10) u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u75 Z556 75),Z5104,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u85 Z1500 85),Z5814,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2313,Z6791,Z2313,Z2313⟩,⟨Z3150,Z7534,Z3150,Z3150⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5287,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z6020,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),Z6952,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3433⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5508,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6300,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z2759 u50 50),Z7143,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3668⟩⟩,⟨⟨⟨Z308,Z4822,Z308,Z308⟩,⟨(R Z1354 u74 74),Z5703,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u98 Z2164 98),Z6684,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3033,Z7409,Z3033,Z3033⟩⟩,⟨⟨(R Z617 u74 74),Z5144,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1531 32),Z5836,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2343,Z6817,Z2343,Z2343⟩,⟨Z3184,Z7559,Z3184,Z3184⟩⟩,⟨⟨Z941,Z5335,Z941,Z941⟩,⟨(R (R Z1786 u33 33) u51 51),Z6084,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7009,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3488⟩,⟨⟨(R u85 Z1131 85),Z5541,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u98 Z1963 98),Z6376,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u55 Z2801 55),(R (R Z7195 u10 10) u74 74),(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3827,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1219 32),Z5580,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2024 u119 119),Z6448,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u113 Z2927 113),(R (R Z7221 u10 10) u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z359,Z4932,Z359,Z359⟩,⟨(R u75 Z1403 75),Z5744,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2232,Z6730,Z2232,Z2232⟩,⟨Z3080,Z7467,Z3080,Z3080⟩⟩,⟨⟨Z671,Z5217,Z671,Z671⟩,⟨(R u32 Z1579 32),Z5867,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R (R Z6884 u10 10) u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7711,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z999,Z5376,Z999,Z999⟩,⟨Z1828,Z6152,Z1828,Z1828⟩,⟨Z2660,(R (R Z7051 u10 10) u74 74),Z2660,Z2660⟩,Z3559⟩⟩,⟨⟨⟨Z177,Z3863,Z177,Z177⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5629,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z6592,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7263 u10 10) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z450 65),Z5066,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1451 96),Z5778,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R (R Z6757 u10 10) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3119,Z7499,Z3119,Z3119⟩⟩,⟨⟨Z748,Z5261,Z748,Z748⟩,⟨(R u32 Z1632 32),(R (R Z5964 u10 10) u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),(R (R Z6914 u10 10) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3339,Z7794,Z3339,Z3339⟩⟩,⟨⟨Z1029,Z5413,Z1029,Z1029⟩,⟨Z1869,(R (R Z6206 u10 10) u74 74),Z1869,Z1869⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7089,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3644⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3881,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1311,Z5682,Z1311,Z1311⟩,⟨Z2121,Z6636,Z2121,Z2121⟩,⟨Z3009,(R (R Z7282 u10 10) u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z560 75),Z5122,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u85 Z1506 85),Z5824,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2326,Z6797,Z2326,Z2326⟩,⟨(R Z3156 u117 117),Z7540,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5293,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z6028,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),Z6958,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3439⟩,⟨⟨Z1114,Z5519,Z1114,Z1114⟩,⟨Z1934,Z6322,Z1934,Z1934⟩,⟨Z2780,Z7150,Z2780,Z2780⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4860,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1358 u74 74),Z5707,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u98 Z2176 98),Z6704,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3041,Z7416,Z3041,Z3041⟩⟩,⟨⟨Z628,Z5152,Z628,Z628⟩,⟨(R u32 Z1535 32),Z5851,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2347,Z6838,Z2347,Z2347⟩,⟨Z3208,Z7605,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5339,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6102 u10 10) u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2604 113),Z7020,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3500⟩,⟨⟨(R u55 Z1155 55),Z5550,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1974,Z6398,Z1974,Z1974⟩,⟨(R u55 (R Z2809 u51 51) 55),(R (R Z7200 u10 10) u74 74),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3831,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1235 96),Z5584,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2028 u119 119),Z6510,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2934 113),(R (R Z7239 u10 10) u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z378,Z5028,Z378,Z378⟩,⟨(R u32 Z1419 32),Z5748,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),Z6737,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3092,Z7474,Z3092,Z3092⟩⟩,⟨⟨Z695,Z5231,Z695,Z695⟩,⟨(R u96 Z1599 96),Z5871,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z6894,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7769,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1015,Z5391,Z1015,Z1015⟩,⟨(R u98 Z1845 98),Z6168,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2671,Z7073,Z2671,Z2671⟩,Z3566⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨Z1286,Z5648,Z1286,Z1286⟩,⟨(R u112 Z2074 112),Z6602,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,(R (R Z7267 u10 10) u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u75 Z542 75),Z5070,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1458 96),Z5785,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R (R Z6762 u10 10) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3126 u57 57),Z7515,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u75 Z763 75),Z5265,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1642 32),Z5998,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),Z6937,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3388,Z7802,Z3388,Z3388⟩⟩,⟨⟨Z1037,Z5417,Z1037,Z1037⟩,⟨(R Z1892 u33 33),(R (R Z6214 u10 10) u74 74),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2736,Z7094,Z2736,Z2736⟩,Z3651⟩⟩,⟨⟨⟨Z293,Z4757,Z293,Z293⟩,⟨(R Z1330 u10 10),Z5692,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2133 u97 97),Z6652,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7291 u10 10) u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z564 75),Z5133,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u85 Z1510 85),Z5828,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2333,Z6801,Z2333,Z2333⟩,⟨Z3166,Z7546,Z3166,Z3166⟩⟩,⟨⟨(R u2 Z900 2),Z5305,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u96 Z1658 96),(R (R Z6036 u10 10) u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),Z6970,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3452⟩,⟨⟨(R u85 Z1122 85),Z5526,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z1951 98),Z6338,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7158,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3706⟩⟩,⟨⟨⟨Z336,Z4879,Z336,Z336⟩,⟨Z1375,Z5724,Z1375,Z1375⟩,⟨Z2201,Z6713,Z2201,Z2201⟩,⟨Z3046,Z7437,Z3046,Z3046⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5173,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5855,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),Z6858,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u55 Z3228 55),Z7615,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z971,Z5358,Z971,Z971⟩,⟨Z1799,Z6118,Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z7029,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3506⟩,⟨⟨(R u85 Z1175 85),Z5562,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1990,Z6420,Z1990,Z1990⟩,⟨(R u55 Z2841 55),(R (R Z7206 u10 10) u74 74),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3800,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1191,Z5570,Z1191,Z1191⟩,⟨(R u55 Z1997 55),Z6430,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R Z2887 u119 119),(R (R Z7212 u10 10) u74 74),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R Z348 u69 69),Z4901,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u75 Z1394 75),Z5731,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2223,Z6722,Z2223,Z2223⟩,⟨Z3051,Z7443,Z3051,Z3051⟩⟩,⟨⟨Z660,Z5186,Z660,Z660⟩,⟨(R u96 Z1560 96),Z5860,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z6868,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3258 u119 119),Z7698,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z984 u81 81),Z5365,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1812 u97 97),Z6138,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2647,(R (R Z7042 u10 10) u74 74),Z2647,Z2647⟩,Z3515⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3854,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u96 Z1244 96),Z5595,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z6528,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,(R (R Z7246 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z403,Z5059,Z403,Z403⟩,⟨(R u32 Z1431 32),Z5760,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z6747,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3105,Z7488,Z3105,Z3105⟩⟩,⟨⟨(R Z723 u74 74),Z5253,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1604 96),Z5934,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R (R Z6904 u10 10) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3324,Z7775,Z3324,Z3324⟩⟩,⟨⟨Z1021,Z5396,Z1021,Z1021⟩,⟨Z1853,(R (R Z6184 u10 10) u74 74),Z1853,Z1853⟩,⟨(R Z2676 u114 114),Z7080,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3615⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3874,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1299,Z5661,Z1299,Z1299⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6618,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u114 114),(R (R Z7273 u10 10) u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u75 Z550 75),Z5091,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1485,Z5806,Z1485,Z1485⟩,⟨Z2308,Z6786,Z2308,Z2308⟩,⟨Z3138,Z7531,Z3138,Z3138⟩⟩,⟨⟨Z777,Z5280,Z777,Z777⟩,⟨(R u96 Z1647 96),Z6008,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),Z6946,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,Z7817,Z3397,Z3397⟩⟩,⟨⟨(R u85 Z1070 85),Z5505,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1899,(R (R Z6230 u10 10) u74 74),Z1899,Z1899⟩,⟨(R Z2755 u50 50),Z7123,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4779,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1342,Z5700,Z1342,Z1342⟩,⟨Z2142,Z6672,Z2142,Z2142⟩,⟨Z3030,Z7403,Z3030,Z3030⟩⟩,⟨⟨(R u75 Z599 75),Z5140,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1521 32),Z5833,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2340,Z6812,Z2340,Z2340⟩,⟨Z3180,Z7554,Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5330,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6072,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2484 112),Z7001,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3462⟩,⟨⟨(R u85 Z1128 85),Z5534,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1958,Z6352,Z1958,Z1958⟩,⟨(R u55 Z2795 55),(R (R Z7191 u10 10) u74 74),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3821,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1215 32),Z5576,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z6442,Z2014,Z2014⟩,⟨Z2892,(R (R Z7218 u10 10) u74 74),Z2892,Z2892⟩⟩,⟨⟨Z353,Z4910,Z353,Z353⟩,⟨(R u75 Z1400 75),Z5741,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2229,Z6726,Z2229,Z2229⟩,⟨Z3075,Z7458,Z3075,Z3075⟩⟩,⟨⟨(R Z668 u69 69),Z5197,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1576 32),Z5864,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),Z6876,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3264,Z7706,Z3264,Z3264⟩⟩,⟨⟨Z989,Z5371,Z989,Z989⟩,⟨(R Z1817 u97 97),Z6146,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7047 u10 10) u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3553⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨Z1255,Z5614,Z1255,Z1255⟩,⟨(R u112 Z2061 112),Z6576,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R (R Z7259 u10 10) u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5063,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u96 Z1445 96),Z5767,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R (R Z6753 u10 10) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3113,Z7494,Z3113,Z3113⟩⟩,⟨⟨Z740,Z5258,Z740,Z740⟩,⟨(R u96 Z1608 96),Z5956,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),(R (R Z6910 u10 10) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,Z7781,Z3333,Z3333⟩⟩,⟨⟨Z1025,Z5408,Z1025,Z1025⟩,⟨(R u98 Z1858 98),(R (R Z6200 u10 10) u74 74),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u55 (R u49 Z2682 49) 55),Z7086,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3619⟩⟩,⟨⟨⟨Z262,Z3878,Z262,Z262⟩,⟨(R Z1305 u81 81),Z5671,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2113,Z6628,Z2113,Z2113⟩,⟨Z2999,(R (R Z7278 u10 10) u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z557 75),Z5110,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u85 Z1501 85),Z5815,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2314,Z6792,Z2314,Z2314⟩,⟨(R Z3152 u117 117),Z7537,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5288,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z6022,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),Z6954,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3434⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5513,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6308,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2774,Z7144,Z2774,Z2774⟩,Z3670⟩⟩,⟨⟨⟨Z309,Z4825,Z309,Z309⟩,⟨Z1355,Z5704,Z1355,Z1355⟩,⟨Z2165,Z6686,Z2165,Z2165⟩,⟨Z3034,Z7410,Z3034,Z3034⟩⟩,⟨⟨Z618,Z5145,Z618,Z618⟩,⟨(R u32 Z1532 32),Z5837,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,Z6831,Z2344,Z2344⟩,⟨Z3189,Z7560,Z3189,Z3189⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5336,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6092,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2512 113),Z7010,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨Z1134,Z5543,Z1134,Z1134⟩,⟨(R u98 Z1967 98),Z6384,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u55 Z2802 55),(R (R Z7196 u10 10) u74 74),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3828,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1221 32),Z5581,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,Z6500,Z2025,Z2025⟩,⟨(R u113 Z2928 113),(R (R Z7222 u10 10) u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z366,Z4971,Z366,Z366⟩,⟨Z1404,Z5745,Z1404,Z1404⟩,⟨(R u75 Z2233 75),(R (R Z6731 u10 10) u74 74),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3081,Z7469,Z3081,Z3081⟩⟩,⟨⟨Z679,Z5224,Z679,Z679⟩,⟨(R u32 Z1580 32),Z5868,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z6886,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7717,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1005,Z5378,Z1005,Z1005⟩,⟨Z1837,Z6160,Z1837,Z1837⟩,⟨Z2661,(R (R Z7052 u10 10) u74 74),Z2661,Z2661⟩,Z3560⟩⟩,⟨⟨⟨Z184,Z3864,Z184,Z184⟩,⟨Z1281,Z5641,Z1281,Z1281⟩,⟨(R u112 Z2070 112),Z6596,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2975,(R (R Z7264 u10 10) u74 74),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z452 65),Z5067,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1452 96),Z5779,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R (R Z6758 u10 10) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3120,Z7500,Z3120,Z3120⟩⟩,⟨⟨(R Z749 u11 11),Z5262,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1633 32),Z5978,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),(R (R Z6915 u10 10) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3341,Z7798,Z3341,Z3341⟩⟩,⟨⟨Z1030,Z5414,Z1030,Z1030⟩,⟨Z1871,(R (R Z6208 u10 10) u74 74),Z1871,Z1871⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7090,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3645⟩⟩,⟨⟨⟨Z267,Z3885,Z267,Z267⟩,⟨Z1312,Z5683,Z1312,Z1312⟩,⟨Z2128,Z6644,Z2128,Z2128⟩,⟨Z3018,(R (R Z7284 u10 10) u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z561 75),Z5123,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u85 Z1507 85),Z5825,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2327,Z6798,Z2327,Z2327⟩,⟨(R Z3157 u117 117),Z7541,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5298,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z6032,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),Z6963,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3446⟩,⟨⟨(R Z1116 u21 21),Z5520,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1946 u34 34),Z6324,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2781 u114 114) u117 117),Z7151,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4863,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1359 u74 74),Z5712,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u98 Z2179 98),Z6708,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3042,Z7421,Z3042,Z3042⟩⟩,⟨⟨Z634,Z5160,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5852,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),Z6848,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3210,Z7607,Z3210,Z3210⟩⟩,⟨⟨Z967,Z5344,Z967,Z967⟩,⟨Z1796,(R (R Z6104 u10 10) u74 74),Z1796,Z1796⟩,⟨(R u113 Z2605 113),Z7025,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3501⟩,⟨⟨(R u55 Z1166 55),Z5558,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z1977,Z6400,Z1977,Z1977⟩,⟨(R u55 (R Z2810 u51 51) 55),(R (R Z7201 u10 10) u74 74),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3832,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1236 96),Z5585,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2029 u119 119),Z6512,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2936 113),(R (R Z7240 u10 10) u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z379,Z5053,Z379,Z379⟩,⟨(R u32 Z1420 32),Z5749,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),Z6739,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3093,Z7476,Z3093,Z3093⟩⟩,⟨⟨(R Z697 u10 10),Z5234,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1600 96),Z5872,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),Z6896,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7770,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1016,Z5392,Z1016,Z1016⟩,⟨(R u98 Z1846 98),(R (R Z6174 u10 10) u74 74),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2672,Z7075,Z2672,Z2672⟩,Z3572⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3869,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1287,Z5649,Z1287,Z1287⟩,⟨Z2083,Z6604,Z2083,Z2083⟩,⟨Z2985,(R (R Z7269 u10 10) u74 74),Z2985,Z2985⟩⟩,⟨⟨(R u75 Z545 75),Z5071,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1466,Z5787,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R (R Z6763 u10 10) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3127 u57 57),Z7516,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z766,Z5266,Z766,Z766⟩,⟨(R u96 Z1643 96),Z6000,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),Z6939,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3392,Z7806,Z3392,Z3392⟩⟩,⟨⟨Z1038,Z5453,Z1038,Z1038⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6216 u10 10) u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2748,Z7099,Z2748,Z2748⟩,Z3654⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4763,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1333 u10 10),Z5694,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2134 u97 97),Z6656,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7292 u10 10) u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z5135,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨Z1511,Z5829,Z1511,Z1511⟩,⟨Z2335,Z6803,Z2335,Z2335⟩,⟨Z3167,Z7547,Z3167,Z3167⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5306,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u98 Z1749 98),Z6044,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2480 112),Z6985,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3454⟩,⟨⟨(R u85 Z1124 85),Z5528,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1953,Z6340,Z1953,Z1953⟩,⟨(R Z2786 u114 114),Z7162,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3708⟩⟩,⟨⟨⟨Z343,Z4880,Z343,Z343⟩,⟨(R Z1385 u11 11),Z5726,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2203,(R (R Z6714 u10 10) u74 74),Z2203,Z2203⟩,⟨Z3047,Z7438,Z3047,Z3047⟩⟩,⟨⟨Z650,Z5174,Z650,Z650⟩,⟨(R u96 Z1556 96),Z5856,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),Z6861,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3234,Z7616,Z3234,Z3234⟩⟩,⟨⟨Z972,Z5359,Z972,Z972⟩,⟨Z1801,Z6120,Z1801,Z1801⟩,⟨(R Z2626 u119 119),Z7030,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3509⟩,⟨⟨(R u85 Z1177 85),Z5563,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u55 Z1993 55),Z6422,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2843 55),(R (R Z7207 u10 10) u74 74),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3810,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1199 u119 119),Z5571,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2004,Z6432,Z2004,Z2004⟩,⟨(R Z2888 u119 119),(R (R Z7213 u10 10) u74 74),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R Z349 u69 69),Z4902,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1395,Z5733,Z1395,Z1395⟩,⟨(R u75 Z2224 75),Z6723,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3052,Z7453,Z3052,Z3052⟩⟩,⟨⟨Z663,Z5187,Z663,Z663⟩,⟨(R u96 Z1561 96),Z5861,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z6871,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,Z7703,Z3260,Z3260⟩⟩,⟨⟨(R Z985 u81 81),Z5368,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1813 u97 97),Z6140,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2648,(R (R Z7044 u10 10) u74 74),Z2648,Z2648⟩,Z3527⟩⟩,⟨⟨⟨Z158,Z3855,Z158,Z158⟩,⟨(R u96 Z1245 96),Z5596,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z6532,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R (R Z7247 u10 10) u74 74),Z2958,Z2958⟩⟩,⟨⟨Z404,Z5060,Z404,Z404⟩,⟨(R u32 Z1432 32),Z5764,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R (R Z6749 u10 10) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3107,Z7490,Z3107,Z3107⟩⟩,⟨⟨Z724,Z5254,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5943,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R (R Z6906 u10 10) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3326,Z7777,Z3326,Z3326⟩⟩,⟨⟨Z1022,Z5404,Z1022,Z1022⟩,⟨Z1854,(R (R Z6190 u10 10) u74 74),Z1854,Z1854⟩,⟨(R Z2677 u114 114),Z7081,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3616⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R Z1301 u81 81),Z5667,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6620,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u114 114),(R (R Z7275 u10 10) u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u75 Z551 75),Z5097,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u85 Z1497 85),Z5811,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2311,Z6788,Z2311,Z2311⟩,⟨Z3141,Z7532,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5284,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z6012,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),Z6950,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3399,Z7822,Z3399,Z3399⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5506,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6232 u10 10) u74 74),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2756 u50 50),Z7139,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3665⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4816,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1348,Z5701,Z1348,Z1348⟩,⟨(R Z2159 u10 10),Z6680,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3031,Z7404,Z3031,Z3031⟩⟩,⟨⟨(R u75 Z600 75),Z5141,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1522 32),Z5834,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2341,Z6813,Z2341,Z2341⟩,⟨Z3181,Z7555,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5332,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1765,Z6076,Z1765,Z1765⟩,⟨(R u112 Z2485 112),Z7002,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3465⟩,⟨⟨(R u85 Z1129 85),Z5537,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1960,Z6366,Z1960,Z1960⟩,⟨(R u55 Z2796 55),(R (R Z7193 u10 10) u74 74),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3822,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u32 Z1216 32),Z5577,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z6444,Z2016,Z2016⟩,⟨(R u113 Z2921 113),(R (R Z7219 u10 10) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,Z4916,Z354,Z354⟩,⟨Z1401,Z5742,Z1401,Z1401⟩,⟨(R u75 Z2230 75),Z6728,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3077,Z7459,Z3077,Z3077⟩⟩,⟨⟨(R Z669 u69 69),Z5203,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1577 32),Z5865,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),Z6877,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7707,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z992,Z5372,Z992,Z992⟩,⟨Z1818,Z6148,Z1818,Z1818⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7048 u10 10) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3555⟩⟩,⟨⟨⟨Z173,Z3861,Z173,Z173⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5624,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6580,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7260 u10 10) u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5064,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1446 96),Z5775,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R (R Z6755 u10 10) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3114,Z7495,Z3114,Z3114⟩⟩,⟨⟨(R Z746 u11 11),Z5259,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1628 32),Z5958,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R (R Z6911 u10 10) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,Z7789,Z3335,Z3335⟩⟩,⟨⟨Z1027,Z5410,Z1027,Z1027⟩,⟨(R u98 Z1859 98),(R (R Z6202 u10 10) u74 74),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2686 49),Z7087,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3620⟩⟩,⟨⟨⟨Z263,Z3879,Z263,Z263⟩,⟨(R Z1306 u81 81),Z5679,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2115,Z6630,Z2115,Z2115⟩,⟨Z3005,(R (R Z7280 u10 10) u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z558 75),Z5111,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨Z1502,Z5816,Z1502,Z1502⟩,⟨Z2315,Z6793,Z2315,Z2315⟩,⟨(R Z3153 u117 117),Z7538,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5289,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z6024,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),Z6956,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3436⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5514,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6316,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2775,Z7145,Z2775,Z2775⟩,Z3672⟩⟩,⟨⟨⟨Z310,Z4848,Z310,Z310⟩,⟨(R Z1356 u74 74),Z5705,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u98 Z2167 98),Z6688,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3035,Z7412,Z3035,Z3035⟩⟩,⟨⟨Z621,Z5146,Z621,Z621⟩,⟨(R u32 Z1533 32),Z5848,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2345,Z6832,Z2345,Z2345⟩,⟨Z3206,Z7566,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5337,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6098,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z7014,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3493⟩,⟨⟨Z1147,Z5547,Z1147,Z1147⟩,⟨(R u98 Z1968 98),Z6392,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u55 Z2807 55),(R (R Z7197 u10 10) u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1229 96),Z5582,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2026 u119 119),Z6504,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2930 113),(R (R Z7224 u10 10) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z374,Z5001,Z374,Z374⟩,⟨(R u75 Z1406 75),Z5746,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2235 75),Z6733,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3082,Z7471,Z3082,Z3082⟩⟩,⟨⟨Z680,Z5225,Z680,Z680⟩,⟨(R u32 Z1581 32),Z5869,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z6887,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7718,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1008,Z5381,Z1008,Z1008⟩,⟨Z1843,Z6162,Z1843,Z1843⟩,⟨Z2662,Z7068,Z2662,Z2662⟩,Z3561⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,⟨Z1283,Z5643,Z1283,Z1283⟩,⟨(R u112 Z2071 112),Z6598,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2976,(R (R Z7265 u10 10) u74 74),Z2976,Z2976⟩⟩,⟨⟨(R u75 Z539 75),Z5068,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1456 96),Z5782,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R (R Z6759 u10 10) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,Z7513,Z3121,Z3121⟩⟩,⟨⟨(R u75 Z761 75),Z5263,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1636 32),Z5980,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),(R (R Z6916 u10 10) u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3384,Z7800,Z3384,Z3384⟩⟩,⟨⟨Z1031,Z5415,Z1031,Z1031⟩,⟨Z1873,(R (R Z6210 u10 10) u74 74),Z1873,Z1873⟩,⟨(R u49 Z2698 49),Z7092,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3647⟩⟩,⟨⟨⟨Z287,Z3886,Z287,Z287⟩,⟨Z1316,Z5684,Z1316,Z1316⟩,⟨(R Z2130 u97 97),Z6648,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7285 u10 10) u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z562 75),Z5127,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨Z1508,Z5826,Z1508,Z1508⟩,⟨Z2329,Z6799,Z2329,Z2329⟩,⟨Z3158,Z7544,Z3158,Z3158⟩⟩,⟨⟨Z883,Z5303,Z883,Z883⟩,⟨(R u96 Z1656 96),(R (R Z6033 u10 10) u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),Z6965,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3447⟩,⟨⟨(R Z1119 u21 21),Z5522,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1948,Z6328,Z1948,Z1948⟩,⟨(R (R Z2782 u114 114) u117 117),Z7156,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3703⟩⟩,⟨⟨⟨Z333,Z4875,Z333,Z333⟩,⟨Z1360,Z5713,Z1360,Z1360⟩,⟨(R Z2185 u74 74),Z6710,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3043,Z7435,Z3043,Z3043⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5164,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5853,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),Z6856,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3211,Z7612,Z3211,Z3211⟩⟩,⟨⟨Z968,Z5349,Z968,Z968⟩,⟨Z1797,Z6112,Z1797,Z1797⟩,⟨(R u113 Z2615 113),Z7026,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3503⟩,⟨⟨(R u55 Z1167 55),Z5560,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1984,Z6408,Z1984,Z1984⟩,⟨(R u55 (R Z2813 u51 51) 55),(R (R Z7202 u10 10) u74 74),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1238 96),Z5586,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6514,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2937 113),(R (R Z7241 u10 10) u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z380,Z5056,Z380,Z380⟩,⟨(R u32 Z1425 32),Z5750,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),Z6740,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3101,Z7477,Z3101,Z3101⟩⟩,⟨⟨(R Z718 u74 74),Z5236,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1601 96),Z5879,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),Z6899,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,Z7771,Z3318,Z3318⟩⟩,⟨⟨Z1017,Z5393,Z1017,Z1017⟩,⟨(R u98 Z1847 98),(R (R Z6178 u10 10) u74 74),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2673,Z7076,Z2673,Z2673⟩,Z3579⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3870,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1290,Z5651,Z1290,Z1290⟩,⟨Z2084,Z6606,Z2084,Z2084⟩,⟨Z2988,(R (R Z7270 u10 10) u74 74),Z2988,Z2988⟩⟩,⟨⟨(R u75 Z546 75),Z5072,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1472,Z5788,Z1472,Z1472⟩,⟨Z2292,Z6779,Z2292,Z2292⟩,⟨(R Z3130 u57 57),Z7517,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u75 Z767 75),Z5267,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1644 96),Z6002,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),Z6940,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,Z7807,Z3393,Z3393⟩⟩,⟨⟨Z1039,Z5459,Z1039,Z1039⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6224 u10 10) u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2749,Z7100,Z2749,Z2749⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4773,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1335,Z5697,Z1335,Z1335⟩,⟨(R Z2135 u97 97),Z6664,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3026,Z7398,Z3026,Z3026⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5137,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u85 Z1512 85),Z5830,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2336,Z6804,Z2336,Z2336⟩,⟨Z3175,Z7550,Z3175,Z3175⟩⟩,⟨⟨Z920,Z5307,Z920,Z920⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6060,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2481 112),Z6986,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3455⟩,⟨⟨(R u85 Z1125 85),Z5529,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z1955 98),Z6342,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u55 Z2789 55),Z7172,(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3715⟩⟩,⟨⟨⟨Z345,Z4882,Z345,Z345⟩,⟨Z1388,Z5727,Z1388,Z1388⟩,⟨(R Z2212 u11 11),Z6716,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3048,Z7439,Z3048,Z3048⟩⟩,⟨⟨Z651,Z5183,Z651,Z651⟩,⟨(R u96 Z1557 96),Z5857,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),Z6862,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3249,Z7617,Z3249,Z3249⟩⟩,⟨⟨Z979,Z5360,Z979,Z979⟩,⟨Z1808,Z6128,Z1808,Z1808⟩,⟨Z2628,(R (R Z7038 u10 10) u74 74),Z2628,Z2628⟩,Z3510⟩,⟨⟨(R u85 Z1185 85),Z5564,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 Z1994 55),Z6424,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2844 55),(R (R Z7208 u10 10) u74 74),(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3813,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u32 Z1203 32),Z5573,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z6438,Z2007,Z2007⟩,⟨(R Z2890 u119 119),(R (R Z7214 u10 10) u74 74),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z350 u69 69),Z4903,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u75 Z1398 75),Z5738,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2227,Z6724,Z2227,Z2227⟩,⟨Z3054,Z7454,Z3054,Z3054⟩⟩,⟨⟨(R Z665 u69 69),Z5189,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1573 32),Z5862,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),Z6872,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3261 u119 119),Z7704,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z986 u81 81),Z5369,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1814 u97 97),Z6142,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7045 u10 10) u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3528⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨(R u96 Z1247 96),Z5597,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z6570,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R (R Z7257 u10 10) u74 74),Z2959,Z2959⟩⟩,⟨⟨Z405,Z5061,Z405,Z405⟩,⟨(R u96 Z1440 96),Z5765,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),(R (R Z6750 u10 10) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3108,Z7492,Z3108,Z3108⟩⟩,⟨⟨Z738,Z5255,Z738,Z738⟩,⟨(R u96 Z1606 96),Z5950,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R (R Z6908 u10 10) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3328,Z7779,Z3328,Z3328⟩⟩,⟨⟨Z1023,Z5405,Z1023,Z1023⟩,⟨(R u98 Z1856 98),(R (R Z6192 u10 10) u74 74),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2678 u114 114),Z7082,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3617⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3876,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R Z1302 u81 81),Z5668,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2110,Z6622,Z2110,Z2110⟩,⟨(R Z2997 u114 114),(R (R Z7276 u10 10) u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u75 Z554 75),Z5100,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨Z1499,Z5813,Z1499,Z1499⟩,⟨Z2312,Z6790,Z2312,Z2312⟩,⟨Z3147,Z7533,Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5286,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z6018,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2468 48),Z6951,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3432,Z7832,Z3432,Z3432⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5507,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6296,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2757 u50 50),Z7140,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3666⟩⟩,⟨⟨⟨Z300,Z4818,Z300,Z300⟩,⟨Z1351,Z5702,Z1351,Z1351⟩,⟨(R (R Z2162 u10 10) u34 34),Z6682,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3032,Z7405,Z3032,Z3032⟩⟩,⟨⟨Z611,Z5143,Z611,Z611⟩,⟨(R u32 Z1523 32),Z5835,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2342,Z6815,Z2342,Z2342⟩,⟨Z3182,Z7556,Z3182,Z3182⟩⟩,⟨⟨Z936,Z5334,Z936,Z936⟩,⟨Z1770,Z6080,Z1770,Z1770⟩,⟨(R u112 Z2487 112),Z7007,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3467⟩,⟨⟨(R u85 Z1130 85),Z5540,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u98 Z1962 98),Z6372,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u55 Z2797 55),(R (R Z7194 u10 10) u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1218 32),Z5579,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z6446,Z2018,Z2018⟩,⟨(R u113 Z2924 113),(R (R Z7220 u10 10) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z356,Z4926,Z356,Z356⟩,⟨(R u75 Z1402 75),Z5743,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u75 Z2231 75),Z6729,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3078,Z7460,Z3078,Z3078⟩⟩,⟨⟨(R Z670 u69 69),Z5211,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1578 32),Z5866,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),Z6883,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7710,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z993,Z5374,Z993,Z993⟩,⟨Z1826,Z6150,Z1826,Z1826⟩,⟨Z2659,(R (R Z7050 u10 10) u74 74),Z2659,Z2659⟩,Z3557⟩⟩,⟨⟨⟨Z174,Z3862,Z174,Z174⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5628,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6584,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7262 u10 10) u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z449 65),Z5065,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1450 96),Z5776,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R (R Z6756 u10 10) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3115,Z7496,Z3115,Z3115⟩⟩,⟨⟨(R Z747 u11 11),Z5260,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1629 32),(R (R Z5962 u10 10) u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R (R Z6912 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3337,Z7790,Z3337,Z3337⟩⟩,⟨⟨Z1028,Z5411,Z1028,Z1028⟩,⟨(R u98 Z1860 98),(R (R Z6204 u10 10) u74 74),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2687 49),Z7088,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u2 Z264 2),Z3880,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨Z1307,Z5681,Z1307,Z1307⟩,⟨Z2116,Z6632,Z2116,Z2116⟩,⟨Z3006,(R (R Z7281 u10 10) u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z559 75),Z5116,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u85 Z1503 85),Z5823,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2319,Z6795,Z2319,Z2319⟩,⟨(R Z3155 u117 117),Z7539,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5291,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z6026,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),Z6957,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3437⟩,⟨⟨Z1095,Z5518,Z1095,Z1095⟩,⟨Z1924,Z6320,Z1924,Z1924⟩,⟨Z2776,Z7146,Z2776,Z2776⟩,Z3675⟩⟩,⟨⟨⟨Z320,Z4854,Z320,Z320⟩,⟨(R Z1357 u74 74),Z5706,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u98 Z2170 98),Z6702,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3037,Z7414,Z3037,Z3037⟩⟩,⟨⟨Z622,Z5147,Z622,Z622⟩,⟨(R u32 Z1534 32),Z5849,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2346,Z6833,Z2346,Z2346⟩,⟨Z3207,Z7581,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5338,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6100,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2603 113),Z7015,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩,⟨⟨Z1148,Z5548,Z1148,Z1148⟩,⟨(R u98 Z1969 98),Z6396,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R (R Z7199 u10 10) u74 74),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1232 96),Z5583,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2027 u119 119),Z6508,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2933 113),(R (R Z7225 u10 10) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z377,Z5007,Z377,Z377⟩,⟨Z1408,Z5747,Z1408,Z1408⟩,⟨Z2236,Z6734,Z2236,Z2236⟩,⟨Z3086,Z7473,Z3086,Z3086⟩⟩,⟨⟨(R Z694 u10 10),Z5227,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1582 32),Z5870,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z6892,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7732,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1014,Z5389,Z1014,Z1014⟩,⟨(R Z1844 u34 34),Z6164,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2664,Z7071,Z2664,Z2664⟩,Z3564⟩⟩,⟨⟨⟨Z186,Z3867,Z186,Z186⟩,⟨Z1284,Z5647,Z1284,Z1284⟩,⟨(R u112 Z2073 112),Z6600,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2978,(R (R Z7266 u10 10) u74 74),Z2978,Z2978⟩⟩,⟨⟨(R u75 Z541 75),Z5069,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1457 96),Z5784,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R (R Z6761 u10 10) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3125,Z7514,Z3125,Z3125⟩⟩,⟨⟨(R u75 Z762 75),Z5264,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1638 32),Z5994,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),Z6935,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3385,Z7801,Z3385,Z3385⟩⟩,⟨⟨Z1036,Z5416,Z1036,Z1036⟩,⟨Z1879,(R (R Z6212 u10 10) u74 74),Z1879,Z1879⟩,⟨Z2734,Z7093,Z2734,Z2734⟩,Z3649⟩⟩,⟨⟨⟨Z289,Z4751,Z289,Z289⟩,⟨Z1329,Z5686,Z1329,Z1329⟩,⟨(R Z2131 u97 97),Z6650,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7286 u10 10) u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z563 75),Z5132,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u85 Z1509 85),Z5827,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2332,Z6800,Z2332,Z2332⟩,⟨Z3163,Z7545,Z3163,Z3163⟩⟩,⟨⟨(R u2 Z897 2),Z5304,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u96 Z1657 96),(R (R Z6034 u10 10) u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),Z6966,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3451⟩,⟨⟨Z1121,Z5524,Z1121,Z1121⟩,⟨(R Z1950 u34 34),Z6332,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7157,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3704⟩⟩,⟨⟨⟨Z334,Z4877,Z334,Z334⟩,⟨Z1362,Z5720,Z1362,Z1362⟩,⟨Z2189,Z6712,Z2189,Z2189⟩,⟨Z3045,Z7436,Z3045,Z3045⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5167,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5854,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),Z6857,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u55 Z3222 55),Z7613,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z969,Z5353,Z969,Z969⟩,⟨Z1798,Z6116,Z1798,Z1798⟩,⟨(R u113 Z2616 113),Z7028,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3505⟩,⟨⟨(R u55 Z1168 55),Z5561,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u55 Z1989 55),Z6416,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2840,(R (R Z7204 u10 10) u74 74),Z2840,Z2840⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨(R u96 Z1241 96),Z5589,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z6516,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2939 113),(R (R Z7242 u10 10) u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z386,Z5057,Z386,Z386⟩,⟨(R u32 Z1426 32),Z5751,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z6743,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3103,Z7478,Z3103,Z3103⟩⟩,⟨⟨(R Z720 u74 74),Z5242,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1602 96),Z5882,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),(R (R Z6902 u10 10) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,Z7773,Z3320,Z3320⟩⟩,⟨⟨Z1018,Z5394,Z1018,Z1018⟩,⟨(R u98 Z1848 98),(R (R Z6180 u10 10) u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2674,Z7077,Z2674,Z2674⟩,Z3613⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3871,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1292,Z5652,Z1292,Z1292⟩,⟨(R (R Z2105 u9 9) u33 33),Z6608,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2991,(R (R Z7271 u10 10) u74 74),Z2991,Z2991⟩⟩,⟨⟨(R u75 Z547 75),Z5077,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1476,Z5795,Z1476,Z1476⟩,⟨Z2295,Z6782,Z2295,Z2295⟩,⟨(R Z3131 u57 57),Z7520,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z770,Z5269,Z770,Z770⟩,⟨(R u96 Z1645 96),Z6004,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),Z6943,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,Z7810,Z3394,Z3394⟩⟩,⟨⟨Z1040,Z5480,Z1040,Z1040⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6226 u10 10) u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2750,Z7121,Z2750,Z2750⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4774,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1337,Z5698,Z1337,Z1337⟩,⟨Z2136,Z6668,Z2136,Z2136⟩,⟨Z3028,Z7400,Z3028,Z3028⟩⟩,⟨⟨(R Z590 u11 11),Z5138,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1515,Z5831,Z1515,Z1515⟩,⟨Z2338,Z6805,Z2338,Z2338⟩,⟨Z3176,Z7551,Z3176,Z3176⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5309,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6069,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2482 112),Z6987,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3456⟩,⟨⟨(R u85 Z1126 85),Z5530,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u98 Z1956 98),Z6344,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u55 Z2790 55),(R (R Z7188 u10 10) u74 74),(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3724⟩⟩,⟨⟨⟨Z346,Z4899,Z346,Z346⟩,⟨(R u75 Z1389 75),Z5729,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2218,Z6718,Z2218,Z2218⟩,⟨Z3049,Z7441,Z3049,Z3049⟩⟩,⟨⟨Z654,Z5184,Z654,Z654⟩,⟨(R u96 Z1558 96),Z5858,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),Z6864,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3250,Z7626,Z3250,Z3250⟩⟩,⟨⟨Z980,Z5362,Z980,Z980⟩,⟨Z1810,Z6134,Z1810,Z1810⟩,⟨Z2645,(R (R Z7039 u10 10) u74 74),Z2645,Z2645⟩,Z3512⟩,⟨⟨(R u85 Z1186 85),Z5565,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1995,Z6426,Z1995,Z1995⟩,⟨Z2853,(R (R Z7209 u10 10) u74 74),Z2853,Z2853⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35376 ok35376)
