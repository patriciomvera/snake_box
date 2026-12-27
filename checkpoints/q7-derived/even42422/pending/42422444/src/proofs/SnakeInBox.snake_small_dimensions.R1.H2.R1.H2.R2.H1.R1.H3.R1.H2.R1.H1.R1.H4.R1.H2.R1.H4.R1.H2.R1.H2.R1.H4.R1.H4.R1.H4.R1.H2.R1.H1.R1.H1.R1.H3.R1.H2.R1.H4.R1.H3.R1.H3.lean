import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s20596 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 88520081457164) (lf 1138821) (lf 1138821)) (node (lf 3288702993) (lf 738668412133474318) (lf 3288702993) (lf 3288702993)) (node (lf 14832853205) (lf 909820591002435626) (lf 14832853205) (lf 14832853205)) (lf 3285391)) (node (node (lf 3154255887) (lf 747686059164614682) (lf 3154255887) (lf 3154255887)) (node (lf 8389107765) (lf 738671710668357652) (lf 8389107765) (lf 8389107765)) (lf 8255299691) (lf 8043699234030272217112)) (node (node (lf 981886983818403978) (lf 141300398506052) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1753294) (lf 107760327360534) (lf 1753294) (lf 1753294)) (lf 13946297033705294348346) (lf 7379535385880762466334)) (node (node (lf 97318121824421) (lf 738667312890281996) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174948553) (lf 7453232293481722200100) (lf 16174948553) (lf 16174948553)) (lf 3522857) (lf 9372080995515052818484))) (node (node (node (lf 13490069637) (lf 738678859104550926) (lf 13490069637) (lf 13490069637)) (node (lf 1532085) (lf 7453367389375915655182) (lf 1532085) (lf 1532085)) (node (lf 14967070935) (lf 909834884653596740) (lf 14967070935) (lf 14967070935)) (lf 3506553)) (node (node (lf 10035389090458612408334) (lf 1157532867380150308) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4228309023) (lf 909808494092828692) (lf 4228309023) (lf 4228309023)) (lf 69826572574827) (lf 8855148809891132719132)) (node (node (lf 17044242358287) (lf 141302814392424) (lf 17044242358287) (lf 17044242358287)) (node (lf 1486246157188956235) (lf 8188231702) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 2105473) (lf 9371927861033094037534)) (node (node (lf 102816082665643) (lf 909804096046317580) (lf 102816082665643) (lf 102816082665643)) (node (lf 120960776315076) (lf 882795694703280164) (lf 120960776315076) (lf 120960776315076)) (lf 3473729) (lf 9371846811632964010042))) (node (node (node (lf 10403045515) (lf 88520216494094) (lf 10403045515) (lf 10403045515)) (node (lf 12819292327) (lf 78073513525262) (lf 12819292327) (lf 12819292327)) (node (lf 1827037) (lf 1044946172412493898) (lf 1827037) (lf 1827037)) (lf 3506559)) (node (node (lf 954848893111279748) (lf 91270270304294) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 466993) (lf 909811792090447894) (lf 466993) (lf 466993)) (lf 13577380161131920359472) (lf 8043600157037493141532)) (node (node (lf 1318945) (lf 666609712141336588) (lf 1318945) (lf 1318945)) (node (lf 13758980293) (lf 7231889373497756303386) (lf 13758980293) (lf 13758980293)) (lf 3547567) (lf 8855419032465845207080)) (node (node (lf 11611234469) (lf 7231790287708884205582) (lf 11611234469) (lf 11611234469)) (node (lf 14564384981) (lf 7453250308979743342630) (lf 14564384981) (lf 14564384981)) (lf 3244363) (lf 8855419050058031251528))) (node (node (node (lf 95118293049483) (lf 90170758299670) (lf 95118293049483) (lf 95118293049483)) (node (lf 1531963) (lf 81371645263892) (lf 1531963) (lf 1531963)) (lf 66528037642313) (lf 9298140877041540218896)) (node (node (lf 972878685320454292) (lf 93469293559850) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9445588753034933305504) (lf 909818389160312854) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2039929) (lf 9298140883638609985564)) (node (node (lf 94569275629700) (lf 76973598752780) (lf 94569275629700) (lf 94569275629700)) (node (lf 8781650092566125297806) (lf 909811795312066586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3277083) (lf 9371783754641110941742)) (node (node (lf 105015105904807) (lf 6125012664882062114830) (lf 105015105904807) (lf 105015105904807)) (node (lf 67626072629275) (lf 1071947978161930278) (lf 67626072629275) (lf 67626072629275)) (lf 3440993) (lf 9372081014206750490710)))) (node (node (node (node (lf 1351813) (lf 882794047046451212) (lf 1351813) (lf 1351813)) (node (lf 11879702701) (lf 7453232281387094294542) (lf 11879702701) (lf 11879702701)) (node (lf 14832804045) (lf 1071950177185185834) (lf 14832804045) (lf 14832804045)) (lf 3482023)) (node (node (lf 3154370575) (lf 909815645750247450) (lf 3154370575) (lf 3154370575)) (node (lf 12685107381) (lf 747678907507195924) (lf 12685107381) (lf 12685107381)) (lf 8255266859) (lf 9372026936926361485336)) (node (node (lf 33537051025429) (lf 141300801110090) (lf 33537051025429) (lf 33537051025429)) (node (lf 1477237858288402505) (lf 111058459639830) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 68727732084797) (lf 8043618172535514284062)) (node (node (lf 15637749927) (lf 8781397853597086302220) (lf 15637749927) (lf 15637749927)) (node (lf 185823237144659) (lf 747687706016137252) (lf 185823237144659) (lf 185823237144659)) (lf 3309867) (lf 9150485880549023481910))) (node (node (node (lf 13490135185) (lf 1157518572252381198) (lf 13490135185) (lf 13490135185)) (node (lf 33538661720085) (lf 882783600075374606) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038159) (lf 107759924822084) (lf 14967038159) (lf 14967038159)) (lf 3244411)) (node (node (lf 1220629) (lf 1157552658589745188) (lf 1220629) (lf 1220629)) (node (lf 12819325111) (lf 909808496508747796) (lf 12819325111) (lf 12819325111)) (lf 69826438094895) (lf 6862945485923151052828)) (node (node (lf 52228882915343) (lf 141303217078382) (lf 52228882915343) (lf 52228882915343)) (node (lf 119860593524939) (lf 7231862351899992031258) (lf 119860593524939) (lf 119860593524939)) (lf 1056881) (lf 8043564134837543878696)) (node (node (lf 102266259734699) (lf 1044912086343893004) (lf 102266259734699) (lf 102266259734699)) (node (lf 990910679573102740) (lf 8781559996377811468324) (lf 990910679573102740) (lf 990910679573102740)) (lf 3178821) (lf 8043735281518988918842))) (node (node (node (lf 13624369291) (lf 1157509776561881108) (lf 13624369291) (lf 13624369291)) (node (lf 3825541145) (lf 78073245368334) (lf 3825541145) (lf 3825541145)) (node (lf 1810649) (lf 111058862653514) (lf 1810649) (lf 1810649)) (lf 6862891436130552741904)) (node (node (lf 2080579607) (lf 1071947978161569825) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 84670582833174) (lf 1564857) (lf 1564857)) (lf 68727597867093) (lf 7600896313666168111132)) (node (node (lf 270353) (lf 666609716167868428) (lf 270353) (lf 270353)) (node (lf 13758931085) (lf 765696606833295386) (lf 13758931085) (lf 13758931085)) (lf 3408145) (lf 9372062974519473537064)) (node (node (lf 12684992677) (lf 666610818095415310) (lf 12684992677) (lf 12684992677)) (node (lf 14564368585) (lf 765703204305715238) (lf 14564368585) (lf 14564368585)) (lf 3457357) (lf 9298239987019668127816))) (node (node (node (lf 112710479126669) (lf 141298653020182) (lf 112710479126669) (lf 112710479126669)) (node (lf 67624193450011) (lf 6272586620770541846548) (lf 67624193450011) (lf 67624193450011)) (lf 1621361844068098120) (lf 5829873772398985314328)) (node (node (lf 50031738724379) (lf 141298653626410) (lf 50031738724379) (lf 50031738724379)) (node (lf 178126521434181) (lf 91267652698134) (lf 178126521434181) (lf 178126521434181)) (lf 113643749955257345633878072) (lf 9372080982320913285148)) (node (node (lf 30239724216359) (lf 7453178237092054122508) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965261) (lf 84670314856474) (lf 7583965261) (lf 7583965261)) (lf 3440925) (lf 9371900848231422787630)) (node (node (lf 131403384971407) (lf 693632413443768334) (lf 131403384971407) (lf 131403384971407)) (node (lf 999920078253801626) (lf 1071947978564812838) (lf 999920078253801626) (lf 999920078253801626)) (lf 3539297) (lf 9298276025712291807322)))) (node (node (node (node (lf 13221601413) (lf 88520082227212) (lf 13221601413) (lf 13221601413)) (node (lf 11879686313) (lf 747675611656667150) (lf 11879686313) (lf 11879686313)) (node (lf 14832738461) (lf 1044928580226449450) (lf 14832738461) (lf 14832738461)) (lf 3277173)) (node (node (lf 113811198828687) (lf 1157552657918656538) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058221) (lf 765693306016710676) (lf 12685058221) (lf 12685058221)) (lf 16174915757) (lf 6420178592157042720796)) (node (node (lf 85837127663781805736280084) (lf 141300801159242) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646789) (lf 130849266352150) (lf 1646789) (lf 1646789)) (lf 2089087) (lf 9371783745845017919518)) (node (node (lf 15637881001) (lf 7453250294686092181516) (lf 15637881001) (lf 15637881001)) (node (lf 64327135158341) (lf 765702102109732900) (lf 64327135158341) (lf 64327135158341)) (lf 3506477) (lf 9150666024534118629430))) (node (node (node (lf 109961364504708) (lf 88520216166414) (lf 109961364504708) (lf 109961364504708)) (node (lf 12416622757) (lf 8781559984283183562766) (lf 12416622757) (lf 12416622757)) (node (lf 14966972575) (lf 1071964471373447236) (lf 14966972575) (lf 14966972575)) (lf 3391869)) (node (node (lf 46732801187861) (lf 141298251022372) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 8781695095570539806740) (lf 17114325175) (lf 17114325175)) (lf 140203907735727) (lf 8043555121041219354652)) (node (node (lf 86441664369572614550798350) (lf 639588114377064460) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1679437) (lf 738675009203240986) (lf 1679437) (lf 1679437)) (lf 2105585) (lf 8855256902879259574312)) (node (node (lf 1417261) (lf 76974001897484) (lf 1417261) (lf 1417261)) (node (lf 14899937495) (lf 1071946878650302500) (lf 14899937495) (lf 14899937495)) (lf 3342661) (lf 9371927876426256826426))) (node (node (node (lf 24740957921293) (lf 1157518572655034388) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 738671705165316116) (lf 12416639145) (lf 12416639145)) (node (lf 1777873) (lf 1071984262851182696) (lf 1777873) (lf 1777873)) (lf 6862900443329807499280)) (node (node (lf 47832447000599) (lf 91270270582822) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548465) (lf 909817289648668694) (lf 1548465) (lf 1548465)) (lf 1675407239156768852) (lf 9150422815860589019164)) (node (node (lf 1319057) (lf 666609718852222988) (lf 1319057) (lf 1319057)) (node (lf 61028197556239) (lf 882790194863439898) (lf 61028197556239) (lf 61028197556239)) (lf 3522833) (lf 9371864818334892130348)) (node (node (lf 26941189349415) (lf 765690004797308942) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 882796794214907942) (lf 1794139) (lf 1794139)) (lf 3227987) (lf 9372081006510169096264))) (node (node (node (lf 6346382602072256233604) (lf 141302814277654) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819325099) (lf 693635714663006228) (lf 12819325099) (lf 12819325099)) (lf 136905372803241) (lf 8043483061248158040088)) (node (node (lf 1270064576834289691) (lf 141298653675562) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 116561924391109) (lf 1071950177184858134) (lf 116561924391109) (lf 116561924391109)) (lf 69827377979499) (lf 8043555122140730982430)) (node (node (lf 11678318759) (lf 693631316348059660) (lf 11678318759) (lf 11678318759)) (node (lf 7583965201) (lf 1071941381495046170) (lf 7583965201) (lf 7583965201)) (lf 3359007) (lf 9372026949020989390894)) (node (node (lf 8781505959783715651750) (lf 693632416128122894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6241869901) (lf 7453367404769078444074) (lf 6241869901) (lf 6241869901)) (lf 3260771) (lf 9372063014101892137072)))) (node (node (node (node (lf 188431) (lf 725160913396727822) (lf 188431) (lf 188431)) (node (lf 16174686377) (lf 8781415869095107444750) (lf 16174686377) (lf 16174686377)) (node (lf 6376087583) (lf 93466676609066) (lf 6376087583) (lf 6376087583)) (lf 3277175)) (node (node (lf 927837191354318991) (lf 88521021767706) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341815) (lf 7453367392674450538516) (lf 4228341815) (lf 4228341815)) (lf 16107798700) (lf 7526983236581629083676)) (node (node (lf 121506572230797) (lf 17247944786) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564270277) (lf 130849669234710) (lf 14564270277) (lf 14564270277)) (lf 115457138711701987074490430) (lf 8043744273325080887326)) (node (node (lf 10994736881380318609451) (lf 882782498282045452) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 51132995510293) (lf 765702104794087460) (lf 51132995510293) (lf 51132995510293)) (lf 3350935) (lf 8043681238323460374586))) (node (node (node (lf 9597722763) (lf 1157555955648282638) (lf 9597722763) (lf 9597722763)) (node (lf 846777897163456660) (lf 1044913185855520782) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 761937) (lf 1071967769371230282) (lf 761937) (lf 761937)) (lf 3506557)) (node (node (lf 117110136316053) (lf 1157532867514368038) (lf 117110136316053) (lf 117110136316053)) (node (lf 516153) (lf 81371780251668) (lf 516153) (lf 516153)) (lf 139654084812974) (lf 6862999529118679597084)) (node (node (lf 999887088878043278) (lf 8781289767206029213708) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12249052440094493458444) (lf 7453232287984164061210) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3416479) (lf 8043618178033072422952)) (node (node (lf 97318390292645) (lf 666610811652964366) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973385241) (lf 1071946879187402788) (lf 5973385241) (lf 5973385241)) (lf 3490121) (lf 9298276008120105762874))) (node (node (node (lf 1207006484530069517) (lf 141297177231380) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16711622837) (lf 909808493555531796) (lf 16711622837) (lf 16711622837)) (lf 1712289) (lf 8043618164838932889616)) (node (node (lf 10330573028833030774806) (lf 141298385240102) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105529) (lf 90167872618518) (lf 2105529) (lf 2105529)) (lf 1684415537923154006) (lf 8043699236229295472668)) (node (node (lf 160532187643941) (lf 765688905285681164) (lf 160532187643941) (lf 160532187643941)) (node (lf 16040714443) (lf 8560199061995336056858) (lf 16040714443) (lf 16040714443)) (lf 3473689) (lf 7822230230848925761582)) (node (node (lf 61026049777679) (lf 1071934784021905422) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626341195803) (lf 8781559997477323096102) (lf 67626341195803) (lf 67626341195803)) (lf 3359063) (lf 9372081009808703979598))) (node (node (node (lf 7527046286980775231620) (lf 17247928342) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094124077) (lf 7453223277486374420500) (lf 4094124077) (lf 4094124077)) (lf 136355549880488) (lf 8043618169236979400728)) (node (node (lf 120409073868939) (lf 1157552660737228868) (lf 120409073868939) (lf 120409073868939)) (node (lf 116561924366468) (lf 107757643005974) (lf 116561924366468) (lf 116561924366468)) (lf 68727731871803) (lf 7822230222052832739358)) (node (node (lf 57727112241189) (lf 738667310205927436) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448465) (lf 84670583570458) (lf 14027448465) (lf 14027448465)) (lf 3309861) (lf 8043618184630142189620)) (node (node (lf 8781505959233624260750) (lf 7453223274187839537166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820701) (lf 882798993640816682) (lf 6241820701) (lf 6241820701)) (lf 3211625) (lf 88521021857818))))) (node (node (node (node (node (lf 1130628) (lf 725164211797442572) (lf 1130628) (lf 1130628)) (node (lf 3288670225) (lf 738668412401909774) (lf 3288670225) (lf 3288670225)) (node (lf 14832853197) (lf 909820591136653354) (lf 14832853197) (lf 14832853197)) (lf 3408241)) (node (node (lf 25840603766799) (lf 1157516374034399258) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009373) (lf 738671710936793108) (lf 4094009373) (lf 4094009373)) (lf 7449960523) (lf 9371909843336049639448)) (node (node (lf 981886983952621706) (lf 141300800831562) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1646665) (lf 111056177938454) (lf 1646665) (lf 1646665)) (lf 13946306040904549089338) (lf 7527109338470707314718)) (node (node (lf 101716168335525) (lf 6272640659568023879692) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399313) (lf 747687703600218148) (lf 14027399313) (lf 14027399313)) (lf 3195179) (lf 8043618185729653817398))) (node (node (node (lf 11342651525) (lf 1157515273717448718) (lf 11342651525) (lf 11342651525)) (node (lf 1532087) (lf 882783597793673230) (lf 1532087) (lf 1532087)) (node (lf 14967070927) (lf 909834885056249924) (lf 14967070927) (lf 14967070927)) (lf 3539321)) (node (node (lf 10035389090458612408332) (lf 909817295487451172) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4228243487) (lf 8560199058696801173524) (lf 4228243487) (lf 4228243487)) (lf 69826572574799) (lf 9150296715071022415900)) (node (node (lf 34636696870935) (lf 141302814425192) (lf 34636696870935) (lf 34636696870935)) (node (lf 1486246157188972619) (lf 8188248086) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1056895) (lf 9298239963929923944478)) (node (node (lf 96218878664843) (lf 8781559983183671934988) (lf 96218878664843) (lf 96218878664843)) (node (lf 120960776315028) (lf 882795694837497892) (lf 120960776315028) (lf 120960776315028)) (lf 3506497) (lf 8043699252721969889338))) (node (node (node (lf 11476787339) (lf 141296774627342) (lf 11476787339) (lf 11476787339)) (node (lf 3825655833) (lf 1071934784425279502) (lf 3825655833) (lf 3825655833)) (node (lf 1827025) (lf 1071967769908330570) (lf 1827025) (lf 1827025)) (lf 3539327)) (node (node (lf 954862087519273109) (lf 91268122820646) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1056817) (lf 84667898478614) (lf 1056817) (lf 1056817)) (lf 16175194345) (lf 9371765730346996776988)) (node (node (lf 270367) (lf 6051198665889813790732) (lf 270367) (lf 270367)) (node (lf 112713566560397) (lf 7453250302382673575962) (lf 112713566560397) (lf 112713566560397)) (lf 3178765) (lf 9298239969427482083368)) (node (node (lf 12684992683) (lf 666610815679496206) (lf 12684992683) (lf 12684992683)) (node (lf 14564384969) (lf 765703201621360678) (lf 14564384969) (lf 14564384969)) (lf 3260747) (lf 9150566955237920948296))) (node (node (node (lf 112710479093899) (lf 91270269943830) (lf 112710479093899) (lf 112710479093899)) (node (lf 67624059232299) (lf 81371779481620) (lf 67624059232299) (lf 67624059232299)) (lf 66528037642281) (lf 9371927853336512643088)) (node (node (lf 1269787) (lf 1157552658992398378) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 91264968343574) (lf 1613893) (lf 1613893)) (lf 66528440393833) (lf 9371927859933582409756)) (node (node (lf 98967322140804) (lf 76974001405964) (lf 98967322140804) (lf 98967322140804)) (node (lf 5436465229) (lf 1044919782925287450) (lf 5436465229) (lf 5436465229)) (lf 3293467) (lf 9371846805035894243374)) (node (node (lf 96218744414351) (lf 6272586617472006963214) (lf 96218744414351) (lf 96218744414351)) (node (lf 122060556427466) (lf 91267250405414) (lf 122060556427466) (lf 122060556427466)) (lf 3473761) (lf 9150666044325327929434)))) (node (node (node (node (lf 1613957) (lf 909815644810723340) (lf 1613957) (lf 1613957)) (node (lf 11879702697) (lf 747675608972312590) (lf 11879702697) (lf 11879702697)) (node (lf 16980353237) (lf 93466273660970) (lf 16980353237) (lf 16980353237)) (lf 3506545)) (node (node (lf 5301985295) (lf 88521021472794) (lf 5301985295) (lf 5301985295)) (node (lf 12685107373) (lf 747678909788897300) (lf 12685107373) (lf 12685107373)) (lf 7181262891) (lf 9372080980121890029592)) (node (node (lf 51129237069845) (lf 141300801126474) (lf 51129237069845) (lf 51129237069845)) (node (lf 14027399365) (lf 111058593857558) (lf 14027399365) (lf 14027399365)) (lf 14020102025499227422780) (lf 8855274911780210950174)) (node (node (lf 11879653541) (lf 747674511742386188) (lf 11879653541) (lf 11879653541)) (node (lf 185823505580115) (lf 747687706284572708) (lf 185823505580115) (lf 185823505580115)) (lf 3326251) (lf 9371846809433940754486))) (node (node (node (lf 13490266257) (lf 882794047180668942) (lf 13490266257) (lf 13490266257)) (node (lf 64325524299813) (lf 882783600209592334) (lf 64325524299813) (lf 64325524299813)) (node (lf 17114587351) (lf 107760059039812) (lf 17114587351) (lf 17114587351)) (lf 3277179)) (node (node (lf 29139004497941) (lf 1157555957124677668) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325103) (lf 909808496777183252) (lf 12819325103) (lf 12819325103)) (lf 13503584177088541573166) (lf 8043537106642709839900)) (node (node (lf 52231030431771) (lf 17247944820) (lf 52231030431771) (lf 52231030431771)) (node (lf 113263389532298) (lf 7453223280784909303834) (lf 113263389532298) (lf 113263389532298)) (lf 2105599) (lf 9297942731852075089960)) (node (node (lf 95669055742090) (lf 1071933684510769164) (lf 95669055742090) (lf 95669055742090)) (node (lf 1761367) (lf 909817292467552292) (lf 1761367) (lf 1761367)) (lf 3227973) (lf 8855419042361449857082))) (node (node (node (lf 13624500363) (lf 747686058761961492) (lf 13624500363) (lf 13624500363)) (node (lf 8120639529) (lf 78073513803790) (lf 8120639529) (lf 8120639529)) (node (lf 1810641) (lf 127551134302290) (lf 1810641) (lf 1810641)) (lf 7822122127965194256400)) (node (node (lf 30238650343447) (lf 1071947981584711718) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564849) (lf 747687700647411734) (lf 1564849) (lf 1564849)) (lf 68727597867061) (lf 7822257242551085383708)) (node (node (lf 1319071) (lf 8559955859918876213260) (lf 1319071) (lf 1319071)) (node (lf 8117504253868195217548) (lf 765696606967513114) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3440913) (lf 9372080988917983051816)) (node (node (lf 11611185293) (lf 666610818363850766) (lf 11611185293) (lf 11611185293)) (node (lf 14564368537) (lf 7453367402570055188518) (lf 14564368537) (lf 14564368537)) (lf 3490125) (lf 9372026963314640552008))) (node (node (node (lf 112711552868493) (lf 107762944606230) (lf 112711552868493) (lf 112711552868493)) (node (lf 67623924883483) (lf 7231817312605183361044) (lf 67623924883483) (lf 67623924883483)) (lf 1621361844068098088) (lf 6862891440528599253016)) (node (node (lf 50031738740763) (lf 93469293854762) (lf 50031738740763) (lf 50031738740763)) (node (lf 178126521466949) (lf 882798990016725014) (lf 178126521466949) (lf 178126521466949)) (lf 140754200232120) (lf 6862945487022662680606)) (node (node (lf 3154452519) (lf 693631313932140556) (lf 3154452519) (lf 3154452519)) (node (lf 5436448785) (lf 84670583291930) (lf 5436448785) (lf 5436448785)) (lf 3473693) (lf 8855419035764380090414)) (node (node (lf 131403384938639) (lf 8781343811501069385742) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960977551514) (lf 1071947978967466022) (lf 120960977551514) (lf 120960977551514)) (lf 3162467) (lf 9372063002007264231514)))) (node (node (node (node (lf 11074183301) (lf 141296640360460) (lf 11074183301) (lf 11074183301)) (node (lf 11879686289) (lf 7231889366900686536718) (lf 11879686289) (lf 11879686289)) (node (lf 6376087639) (lf 1071950177588068394) (lf 6376087639) (lf 6376087639)) (lf 3309941)) (node (node (lf 783713206245908618) (lf 1071945232335880218) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091061) (lf 765693308298412052) (lf 16980091061) (lf 16980091061)) (lf 16980222125) (lf 6715326497336932417564)) (node (node (lf 85837127663781805736280076) (lf 141303216980050) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1777865) (lf 7785299990) (lf 1777865) (lf 1777865)) (lf 69827243729007) (lf 8043681222930297585694)) (node (node (lf 8560118009301034123428) (lf 765688907970199564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734814781461) (lf 8781415881189735350308) (lf 46734814781461) (lf 46734814781461)) (lf 3522861) (lf 9372026953419035902006))) (node (node (node (lf 109962438246532) (lf 141296774299662) (lf 109962438246532) (lf 109962438246532)) (node (lf 12685058213) (lf 909805197839646734) (lf 12685058213) (lf 12685058213)) (node (lf 17114587295) (lf 1071964471641882692) (lf 17114587295) (lf 17114587295)) (lf 3416479)) (node (node (lf 1243039680132513813) (lf 765703206922960934) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819226783) (lf 1044916485330108436) (lf 12819226783) (lf 12819226783)) (lf 132507191861423) (lf 9297933718055750565916)) (node (node (lf 86441664369572614550765582) (lf 6051171644292049518604) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 51132458688581) (lf 738675009471676442) (lf 51132458688581) (lf 51132458688581)) (lf 3187075) (lf 9150404808059149271080)) (node (node (lf 24741897609229) (lf 1044912087552032780) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973401673) (lf 90167738777636) (lf 5973401673) (lf 5973401673)) (lf 3408201) (lf 9150666026733141884986))) (node (node (node (lf 42333143965709) (lf 1157532866306408468) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 747678904554274836) (lf 12416639129) (lf 12416639129)) (lf 2105561) (lf 8043492064049366286352)) (node (node (lf 5838725143) (lf 141298385190950) (lf 5838725143) (lf 5838725143)) (node (lf 1548449) (lf 90165456699414) (lf 1548449) (lf 1548449)) (lf 1675405039931916340) (lf 9297996768450533867548)) (node (node (lf 1351717) (lf 693631310174011404) (lf 1351717) (lf 1351717)) (node (lf 61029271330831) (lf 882790197145141274) (lf 61029271330831) (lf 61029271330831)) (lf 3326229) (lf 8043735273822407524396)) (node (node (lf 25841409253391) (lf 882783596853772302) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626206978123) (lf 882796794349125670) (lf 67626206978123) (lf 67626206978123)) (lf 3277139) (lf 9298140910026889052236))) (node (node (node (lf 7526974222789667537028) (lf 130852689133590) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550758555) (lf 6125057704176870785044) (lf 12550758555) (lf 12550758555)) (lf 132506789159081) (lf 6862900447727854010392)) (node (node (lf 102814874558603) (lf 909834887673495620) (lf 102814874558603) (lf 102814874558603)) (node (lf 954875284611965060) (lf 93466273333270) (lf 954875284611965060) (lf 954875284611965060)) (lf 69827377979483) (lf 6862972508620426952734)) (node (node (lf 12215189671) (lf 693631316616495116) (lf 12215189671) (lf 12215189671)) (node (lf 14027448525) (lf 1071941381629263898) (lf 14027448525) (lf 14027448525)) (lf 3490079) (lf 9372062977818008420398)) (node (node (lf 8781442908838841073806) (lf 6125057700878335901710) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8389369947) (lf 882798990956462122) (lf 8389369947) (lf 8389369947)) (lf 3309923) (lf 9372081028500401651824)))) (node (node (node (node (lf 319503) (lf 1157506477624295438) (lf 319503) (lf 319503)) (node (lf 16174686353) (lf 765690009763528718) (lf 16174686353) (lf 16174686353)) (node (lf 8523604055) (lf 909834882371895364) (lf 8523604055) (lf 8523604055)) (lf 3309943)) (node (node (lf 1187857) (lf 88521021800474) (lf 1187857) (lf 1187857)) (node (lf 4228341807) (lf 882786896328556564) (lf 4228341807) (lf 4228341807)) (lf 16913105068) (lf 7600770212876601507868)) (node (node (lf 8117414157133615939732) (lf 17247977554) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15638012101) (lf 130849803452438) (lf 15638012101) (lf 15638012101)) (lf 140754603065566) (lf 8855419026968287068190)) (node (node (lf 1342130966160048171) (lf 882782500563746828) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 64327135043605) (lf 7453367401470543560740) (lf 64327135043605) (lf 64327135043605)) (lf 3375425) (lf 8855337977568157040698))) (node (node (node (lf 10403029131) (lf 88520216444942) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 1071934784022396942) (lf 1499191) (lf 1499191)) (node (lf 729169) (lf 111058459705418) (lf 729169) (lf 729169)) (lf 3539325)) (node (node (lf 117110136348821) (lf 909818394999078950) (lf 117110136348821) (lf 117110136348821)) (node (lf 516145) (lf 738675003700232214) (lf 516145) (lf 516145)) (lf 139654017433774) (lf 7822230220953321111580)) (node (node (lf 999903581619609754) (lf 639588120685297676) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12249052440094493409292) (lf 747682206042079258) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 3449251) (lf 8855274917277769089064)) (node (node (lf 11879686315) (lf 5682263785514463297550) (lf 11879686315) (lf 11879686315)) (node (lf 8120901705) (lf 1071946879455838244) (lf 8120901705) (lf 8120901705)) (lf 3539273) (lf 9372062984415078187066))) (node (node (node (lf 1207006484530167821) (lf 141297177247764) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416524441) (lf 81369363562516) (lf 12416524441) (lf 12416524441)) (lf 9445732885817342951584) (lf 9297996761853464100880)) (node (node (lf 10330573028833030774804) (lf 882798996258062378) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1450145) (lf 90168141053974) (lf 1450145) (lf 1450145)) (lf 1684415537923153974) (lf 8043708243428550230044)) (node (node (lf 160532187676709) (lf 882782497342144524) (lf 160532187676709) (lf 160532187676709)) (node (lf 13893197967) (lf 8781559990880253329434) (lf 13893197967) (lf 13893197967)) (lf 3490073) (lf 9371756733043346669614)) (node (node (lf 91277957943850287122137102) (lf 78073110380558) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 67626072694859) (lf 909818391979180070) (lf 67626072694859) (lf 67626072694859)) (lf 3318163) (lf 9372026969911710318676))) (node (node (node (lf 7527046286980976582788) (lf 17247944726) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4094124061) (lf 738671708252438548) (lf 4094124061) (lf 4094124061)) (lf 131957033337000) (lf 9297996766251510611992)) (node (node (lf 837756402579759242) (lf 1157555959272161348) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 14430101705) (lf 1071964470836232214) (lf 14430101705) (lf 14430101705)) (lf 69827243499579) (lf 8043591150937750011934)) (node (node (lf 10920724719606218145828) (lf 8781388846397831544844) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027432137) (lf 84670583586842) (lf 14027432137) (lf 14027432137)) (lf 3326245) (lf 8043681235024925491252)) (node (node (lf 3288719401) (lf 738668409717555214) (lf 3288719401) (lf 3288719401)) (node (lf 8389369933) (lf 909820588720734250) (lf 8389369933) (lf 8389369933)) (lf 3309929) (lf 141302814277665))))) (node (node (node (node (node (lf 1155205) (lf 747686058225090572) (lf 1155205) (lf 1155205)) (node (lf 7583703081) (lf 6272640660667535507470) (lf 7583703081) (lf 7583703081)) (node (lf 16980353243) (lf 909820591405088810) (lf 16980353243) (lf 16980353243)) (lf 3441009)) (node (node (lf 43432789811215) (lf 765700457674129434) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107757) (lf 6272640663966070390804) (lf 8389107757) (lf 8389107757)) (lf 7449960491) (lf 9298140881439586730008)) (node (node (lf 1286173) (lf 1157552661139882058) (lf 1286173) (lf 1286173)) (node (lf 57730333745221) (lf 1044946171204288534) (lf 57730333745221) (lf 57730333745221)) (lf 2072701) (lf 7600896314765679738910)) (node (node (lf 11342766245) (lf 7231871351402665394188) (lf 11342766245) (lf 11342766245)) (node (lf 16174948497) (lf 8781397866791225835556) (lf 16174948497) (lf 16174948497)) (lf 3244331) (lf 9371783759039157452854))) (node (node (node (lf 13490266245) (lf 747686058359308302) (lf 13490266245) (lf 13490266245)) (node (lf 12483739828) (lf 8560172033800502018062) (lf 12483739828) (lf 12483739828)) (node (lf 17114587355) (lf 1044942872669470788) (lf 17114587355) (lf 17114587355)) (lf 3187075)) (node (node (lf 9731956877) (lf 1157536165915082788) (lf 9731956877) (lf 9731956877)) (node (lf 8523341871) (lf 8781559987581718446100) (lf 8523341871) (lf 8523341871)) (lf 69826572574767) (lf 9297870667660967264284)) (node (node (lf 52228882915351) (lf 141303217029230) (lf 52228882915351) (lf 52228882915351)) (node (lf 120410416455883) (lf 6125057707475405668378) (lf 120410416455883) (lf 120410416455883)) (lf 1056893) (lf 9372026940224896368670)) (node (node (lf 102815948431499) (lf 909804098462236684) (lf 102815948431499) (lf 102815948431499)) (node (lf 118761551593620) (lf 882795695105933348) (lf 118761551593620) (lf 118761551593620)) (lf 3522881) (lf 9371864826031473524794))) (node (node (node (lf 13624270987) (lf 88520618328084) (lf 13624270987) (lf 13624270987)) (node (lf 3825639465) (lf 1071934784559497230) (lf 3825639465) (lf 3825639465)) (node (lf 2105567) (lf 1071967770176766026) (lf 2105567) (lf 2105567)) (lf 7822104113566684741648)) (node (node (lf 954862087250813060) (lf 141298384912422) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 96718788214909369626001440) (lf 1071941381091704854) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16175194289) (lf 7379535384781250838556)) (node (node (lf 270365) (lf 6124985642184786214924) (lf 270365) (lf 270365)) (node (lf 14832738507) (lf 765696604551594010) (lf 14832738507) (lf 14832738507)) (lf 3244301) (lf 9372026945722454507560)) (node (node (lf 11611234445) (lf 8781316789903305113614) (lf 11611234445) (lf 11611234445)) (node (lf 16711885015) (lf 8781415882289246978086) (lf 16711885015) (lf 16711885015)) (lf 3293515) (lf 9298140907827865796680))) (node (node (node (lf 112711552835723) (lf 141298384551958) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638576050203) (lf 81372047917076) (lf 34638576050203) (lf 34638576050203)) (lf 62129453998121) (lf 9372026932528314974224)) (node (node (lf 32437673631771) (lf 1071950180607967274) (lf 32437673631771) (lf 32437673631771)) (node (lf 1459212463857270853) (lf 1071947978161569814) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 66528306077785) (lf 9298239962830412316700)) (node (node (lf 98967590576260) (lf 6125012663782550487052) (lf 98967590576260) (lf 98967590576260)) (node (lf 5436465225) (lf 1071941381092163610) (lf 5436465225) (lf 5436465225)) (lf 3326235) (lf 9150539919346505515054)) (node (node (lf 131403384971431) (lf 7231817309306648477710) (lf 131403384971431) (lf 131403384971431)) (node (lf 999920078253801626) (lf 91267384623142) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490145) (lf 9298239996915272777818)))) (node (node (node (node (lf 10000375941) (lf 1157552656979132428) (lf 10000375941) (lf 10000375941)) (node (lf 11879702673) (lf 8781397854696597929998) (lf 11879702673) (lf 11879702673)) (node (lf 14832803997) (lf 93466407878698) (lf 14832803997) (lf 14832803997)) (lf 3539313)) (node (node (lf 43433863667727) (lf 141297579606042) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107357) (lf 7231889370199221420052) (lf 12685107357) (lf 12685107357)) (lf 16980517069) (lf 6198817663272125448220)) (node (node (lf 33537051025421) (lf 111058862293025) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564270277) (lf 111058862293014) (lf 14564270277) (lf 14564270277)) (lf 14020102025498824769596) (lf 9150422816960100646942)) (node (node (lf 12416524453) (lf 747674511876603916) (lf 12416524453) (lf 12416524453)) (node (lf 185823505596499) (lf 7231889378995314442276) (lf 185823505596499) (lf 185823505596499)) (lf 3391789) (lf 9371900852629469298742))) (node (node (node (lf 13490266265) (lf 1157532865903755278) (lf 13490266265) (lf 13490266265)) (node (lf 64324987297813) (lf 882783600478027790) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038111) (lf 107760327475268) (lf 14967038111) (lf 14967038111)) (lf 3309947)) (node (node (lf 46731190542357) (lf 141298250973220) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292335) (lf 1044916484390404116) (lf 12819292335) (lf 12819292335)) (lf 13503584176538449985582) (lf 6862963500321660567580)) (node (node (lf 34636696838159) (lf 17247977588) (lf 34636696838159) (lf 34636696838159)) (node (lf 119860459298954) (lf 738675006787321882) (lf 119860459298954) (lf 119860459298954)) (lf 2105597) (lf 9371729708147047514152)) (node (node (lf 102266125508746) (lf 76973599244300) (lf 102266125508746) (lf 102266125508746)) (node (lf 65426781003799) (lf 909817292601770020) (lf 65426781003799) (lf 65426781003799)) (lf 3260741) (lf 9150566947541339553850))) (node (node (node (lf 7453250302387237781643) (lf 1157516373631746068) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120639513) (lf 78073513820174) (lf 8120639513) (lf 8120639513)) (node (lf 2105565) (lf 130850071887954) (lf 2105565) (lf 2105565)) (lf 8043483056850111528976)) (node (node (lf 3691192343) (lf 1071947979437228070) (lf 3691192343) (lf 3691192343)) (node (lf 1564833) (lf 765702099425329174) (lf 1564833) (lf 1564833)) (lf 66528305913909) (lf 8043618171436002656284)) (node (node (lf 1319069) (lf 666609718449569804) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 765696607235948570) (lf 1695823) (lf 1695823)) (lf 3457297) (lf 8043618180232095678508)) (node (node (lf 6936768500368374268044) (lf 693632409685639182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711885001) (lf 882796791933206566) (lf 16711885001) (lf 16711885001)) (lf 3162451) (lf 9298276015816687157320))) (node (node (node (lf 112711552835717) (lf 111061479538710) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685107371) (lf 693635711978651668) (lf 12685107371) (lf 12685107371)) (lf 1621361843598065704) (lf 7379400274593406222360)) (node (node (lf 1270046982769180699) (lf 141298653642794) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 117111747322053) (lf 909820588183601174) (lf 117111747322053) (lf 117111747322053)) (lf 1153058409375531192) (lf 8043537107742221467678)) (node (node (lf 3691323431) (lf 8781343810401557757964) (lf 3691323431) (lf 3691323431)) (node (lf 7583965257) (lf 8781695098869074690074) (lf 7583965257) (lf 7583965257)) (lf 3490077) (lf 9371927869829187059758)) (node (node (lf 131404458745999) (lf 693632415725469710) (lf 131404458745999) (lf 131404458745999)) (node (lf 122060489179290) (lf 91267384901670) (lf 122060489179290) (lf 122060489179290)) (lf 3195235) (lf 9372081016405773746266)))) (node (node (node (node (lf 13221666949) (lf 141296640376844) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 7453250295785603809294) (lf 16174686381) (lf 16174686381)) (node (lf 6376087631) (lf 1071950177990721578) (lf 6376087631) (lf 6376087631)) (lf 3211639)) (node (node (lf 927828394321764490) (lf 88521021751322) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12684992669) (lf 765693308432629780) (lf 12684992669) (lf 12684992669)) (lf 16913400012) (lf 6862900449926877265948)) (node (node (lf 85837127663781805736230924) (lf 8657993810) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1908937) (lf 7919517718) (lf 1908937) (lf 1908937)) (lf 115457138711704186634616894) (lf 8043699237328807100446)) (node (node (lf 1400875) (lf 765688910251900940) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 765702104391434276) (lf 64327135158293) (lf 64327135158293)) (lf 3359023) (lf 9372062982216054931510))) (node (node (node (lf 109962438312068) (lf 1157552657113350158) (lf 109962438312068) (lf 109962438312068)) (node (lf 12148056213) (lf 909805197973864462) (lf 12148056213) (lf 12148056213)) (node (lf 778333) (lf 107760327753796) (lf 778333) (lf 778333)) (lf 3441021)) (node (node (lf 99516339658901) (lf 1157518573862993958) (lf 99516339658901) (lf 99516339658901)) (node (lf 17114325151) (lf 1044916485598543892) (lf 17114325151) (lf 17114325151)) (lf 140203773255855) (lf 9371720694350722990108)) (node (node (lf 105014032031887) (lf 7453124193896525578252) (lf 105014032031887) (lf 105014032031887)) (node (lf 42336231399437) (lf 6272640667264605274138) (lf 42336231399437) (lf 42336231399437)) (lf 3252619) (lf 9371765736944066543656)) (node (node (lf 11068316686594672508940) (lf 76974002176012) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5973385289) (lf 90167872995364) (lf 5973385289) (lf 5973385289)) (lf 3424585) (lf 9298239979323086733370))) (node (node (node (lf 42334217707533) (lf 1157536164841340948) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 765693303332192276) (lf 16711622839) (lf 16711622839)) (lf 1777825) (lf 9371720687753653223440)) (node (node (lf 10330428900450345598996) (lf 141298385207334) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2105533) (lf 1071946878649925654) (lf 2105533) (lf 2105533)) (lf 69827109511255) (lf 9371783744745506291740)) (node (node (lf 29140078370853) (lf 738667307118805004) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448523) (lf 882790197547794458) (lf 14027448523) (lf 14027448523)) (lf 3408153) (lf 9372026947921477763116)) (node (node (lf 61026049810471) (lf 909805195020648462) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626341195851) (lf 882796794617561126) (lf 67626341195851) (lf 67626341195851)) (lf 3293523) (lf 9371927886321861476428))) (node (node (node (lf 7527046280383705464964) (lf 141303216979990) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855787295844155546) (lf 6272631656766815633428) (lf 855787295844155546) (lf 855787295844155546)) (lf 136904835670185) (lf 8043492068447412797464)) (node (node (lf 120407060603019) (lf 1157536168062566468) (lf 120407060603019) (lf 120407060603019)) (node (lf 112163609419908) (lf 93466675986454) (lf 112163609419908) (lf 112163609419908)) (lf 69827377979451) (lf 7822203200455068467230)) (node (node (lf 12215238823) (lf 6125057699778824273932) (lf 12215238823) (lf 12215238823)) (node (lf 14027448521) (lf 1071941381897699354) (lf 14027448521) (lf 14027448521)) (lf 3178789) (lf 9372080992216517935150)) (node (node (lf 8781505959783715651726) (lf 6272631653468280750094) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6241869853) (lf 882798993238163498) (lf 6241869853) (lf 6241869853)) (lf 3342691) (lf 9372081032898448162936)))) (node (node (node (node (lf 319511) (lf 88520215674894) (lf 319511) (lf 319511)) (node (lf 12550856885) (lf 765690009897746446) (lf 12550856885) (lf 12550856885)) (node (lf 6375989279) (lf 8560199085085080240196) (lf 6375989279) (lf 6375989279)) (lf 3408249)) (node (node (lf 10035244966473436872716) (lf 141297579933722) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4228341791) (lf 882786898744475668) (lf 4228341791) (lf 4228341791)) (lf 138554572898476) (lf 7895918118056491204636)) (node (node (lf 8117414157133615939724) (lf 1157555961688080488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 130850071887894) (lf 1663051) (lf 1663051)) (lf 140754602934462) (lf 9150566932148176764958)) (node (node (lf 1342130966965354539) (lf 882782500697964556) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 119311307415701) (lf 882795692421578788) (lf 119311307415701) (lf 119311307415701)) (lf 3408193) (lf 9150485882748046737466))) (node (node (node (lf 11476770955) (lf 141296774578190) (lf 11476770955) (lf 11476770955)) (node (lf 65424633159703) (lf 78073110872078) (lf 65424633159703) (lf 65424633159703)) (node (lf 1056849) (lf 111058593923146) (lf 1056849) (lf 1056849)) (lf 3359103)) (node (node (lf 117110136283269) (lf 1157536166049300518) (lf 117110136283269) (lf 117110136283269)) (node (lf 499769) (lf 765696601867108374) (lf 499769) (lf 499769)) (lf 13577380161132323012656) (lf 8043591149838238384156)) (node (node (lf 8191210140627843104910) (lf 639588120819515404) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027432139) (lf 747682208323780634) (lf 14027432139) (lf 14027432139)) (lf 3482023) (lf 9150422822457658785832)) (node (node (lf 103915460059301) (lf 6051198666989325418510) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973286937) (lf 90168141725732) (lf 5973286937) (lf 5973286937)) (lf 3162443) (lf 9372080998813587701818))) (node (node (node (lf 95117487743115) (lf 141297177280532) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622825) (lf 1044916484389912596) (lf 16711622825) (lf 16711622825)) (lf 2900074) (lf 9371783738148436525072)) (node (node (lf 14563877013) (lf 1157532867782803498) (lf 14563877013) (lf 14563877013)) (node (lf 2105521) (lf 765703198936973334) (lf 2105521) (lf 2105521)) (lf 1684412239320891446) (lf 8855419025868775440412)) (node (node (lf 99517413531813) (lf 909804095509020684) (lf 99517413531813) (lf 99517413531813)) (node (lf 131405532717199) (lf 909811794909413402) (lf 131405532717199) (lf 131405532717199)) (lf 3522841) (lf 8043618181331607306286)) (node (node (lf 97318524510375) (lf 78073513033742) (lf 97318524510375) (lf 97318524510375)) (node (lf 50033349713947) (lf 909818392381833254) (lf 50033349713947) (lf 50033349713947)) (lf 3375457) (lf 9372081013107238862932))) (node (node (node (lf 1171471) (lf 17247977494) (lf 1171471) (lf 1171471)) (node (lf 8389107771) (lf 8781388850795878055956) (lf 8389107771) (lf 8389107771)) (lf 136355079848104) (lf 9371783742546483036184)) (node (node (lf 981871590655615114) (lf 141300398456900) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1687752) (lf 107759924707350) (lf 1687752) (lf 1687752)) (lf 13946306041455445885018) (lf 6863008537417445982238)) (node (node (lf 10920940896786848227366) (lf 738667312487628812) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 16174948557) (lf 6272640672762163413028) (lf 16174948557) (lf 16174948557)) (lf 3408169) (lf 7822338320538517733428)) (node (node (lf 3288719377) (lf 8781388847497343172622) (lf 3288719377) (lf 3288719377)) (node (lf 6241755165) (lf 8560199070791429079082) (lf 6241755165) (lf 6241755165)) (lf 3211631) (lf 10805583988))))) (node (node (node (node (node (lf 1220741) (lf 765700456734605324) (lf 1220741) (lf 1220741)) (node (lf 7583703057) (lf 7231871352502177021966) (lf 7583703057) (lf 7583703057)) (node (lf 14832853149) (lf 1044928579018309674) (lf 14832853149) (lf 14832853149)) (lf 3457393)) (node (node (lf 43433863553039) (lf 882794047985975322) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107741) (lf 7231871355800711905300) (lf 8389107741) (lf 8389107741)) (lf 8255266891) (lf 9371927857734559154200)) (node (node (lf 15944730714125) (lf 1157555959674814538) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101532535098593321028) (lf 1071967769371164694) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 68727732084829) (lf 7822257243650597011486)) (node (node (lf 128104447402149) (lf 747674509460684812) (lf 128104447402149) (lf 128104447402149)) (node (lf 1522266157846528083) (lf 747687705881919524) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3260715) (lf 8855337975369133785142))) (node (node (node (lf 11342651537) (lf 765700456868823054) (lf 11342651537) (lf 11342651537)) (node (lf 1482805) (lf 8781532962685419290638) (lf 1482805) (lf 1482805)) (node (lf 14967070879) (lf 1071964470836346948) (lf 14967070879) (lf 14967070879)) (lf 3219847)) (node (node (lf 7674638256168252850316) (lf 141298250694692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341855) (lf 909808496374530068) (lf 8523341855) (lf 8523341855)) (lf 62129856700463) (lf 9371657643955939688476)) (node (node (lf 34636696870927) (lf 141303217045614) (lf 34636696870927) (lf 34636696870927)) (node (lf 113813212455051) (lf 6272631660065350516762) (lf 113813212455051) (lf 113813212455051)) (lf 1056889) (lf 9372080983420424912926)) (node (node (lf 837765199746654346) (lf 909804098730672140) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120960574849172) (lf 909817290185850916) (lf 120960574849172) (lf 120960574849172)) (lf 3547567) (lf 8043708259921224646714))) (node (node (node (lf 11476885643) (lf 141297176461332) (lf 11476885643) (lf 11476885643)) (node (lf 8120639541) (lf 1071934784827932686) (lf 8120639541) (lf 8120639541)) (node (lf 1826977) (lf 111058862637130) (lf 1826977) (lf 1826977)) (lf 5829873768000938803216)) (node (node (lf 954862087519248516) (lf 1157552658723962918) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564861) (lf 84670180179990) (lf 1564861) (lf 1564861)) (lf 9445818464106941382832) (lf 7527109337371195686940)) (node (node (lf 270361) (lf 6272559594774731063308) (lf 270361) (lf 270361)) (node (lf 13758980237) (lf 8781415875692177211418) (lf 13758980237) (lf 13758980237)) (lf 3293453) (lf 9298275998224501112872)) (node (node (lf 11879686309) (lf 666610817961197582) (lf 11879686309) (lf 11879686309)) (node (lf 14564384921) (lf 765703203903062054) (lf 14564384921) (lf 14564384921)) (lf 3342667) (lf 9371927884122838220872))) (node (node (node (lf 86321394720901) (lf 93469293232150) (lf 86321394720901) (lf 86321394720901)) (node (lf 67624193450027) (lf 6051225691885624573972) (lf 67624193450027) (lf 67624193450027)) (lf 66527500509225) (lf 9372080975723843518480)) (node (node (lf 50029859676187) (lf 1157555957527330858) (lf 50029859676187) (lf 50029859676187)) (node (lf 178125984563269) (lf 91267250044950) (lf 178125984563269) (lf 178125984563269)) (lf 66528306077753) (lf 9372026939125384740892)) (node (node (lf 1368103) (lf 6272586616372495335436) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 84670180638746) (lf 5436465169) (lf 5436465169)) (lf 3391773) (lf 9298113871936450363438)) (node (node (lf 131404458746027) (lf 7453178238191565750286) (lf 131404458746027) (lf 131404458746027)) (node (lf 122060556427418) (lf 91267653058598) (lf 122060556427418) (lf 122060556427418)) (lf 3514795) (lf 9372026973210245202010)))) (node (node (node (node (lf 11074117765) (lf 1157555955514064908) (lf 11074117765) (lf 11074117765)) (node (lf 16174686383) (lf 747675611254013966) (lf 16174686383) (lf 16174686383)) (node (lf 16980353229) (lf 93466676314154) (lf 16980353229) (lf 16980353229)) (lf 3178869)) (node (node (lf 113809185431691) (lf 1044923634571608090) (lf 113809185431691) (lf 113809185431691)) (node (lf 16980091067) (lf 7453250299084138692628) (lf 16980091067) (lf 16980091067)) (lf 16980517037) (lf 6346391615862070296604)) (node (node (lf 51129237069837) (lf 111059332448330) (lf 51129237069837) (lf 51129237069837)) (node (lf 15638012101) (lf 127550328815638) (lf 15638012101) (lf 15638012101)) (lf 140754468700348) (lf 9297996769550045495326)) (node (node (lf 15637749925) (lf 747674512145039372) (lf 15637749925) (lf 15637749925)) (node (lf 1744981) (lf 7453250307880231714852) (lf 1744981) (lf 1744981)) (lf 3457325) (lf 9371927874227233570870))) (node (node (node (lf 92369178460292) (lf 909815644944941070) (lf 92369178460292) (lf 92369178460292)) (node (lf 93091568025198314593222676) (lf 909805195557945358) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 17114587343) (lf 1044942873877610564) (lf 17114587343) (lf 17114587343)) (lf 3342715)) (node (node (lf 46732801155093) (lf 90170759004196) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292319) (lf 81372048408596) (lf 12819292319) (lf 12819292319)) (lf 140203907735759) (lf 7822194192156302082076)) (node (node (lf 52228882882575) (lf 17247977590) (lf 52228882882575) (lf 52228882882575)) (node (lf 119860593516682) (lf 738675009069023258) (lf 119860593516682) (lf 119860593516682)) (lf 2105593) (lf 7379517376979811090472)) (node (node (lf 102266259726474) (lf 76973733462028) (lf 102266259726474) (lf 102266259726474)) (node (lf 12618104422856315822102) (lf 909817292870205476) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3293509) (lf 9298140900131284402234))) (node (node (node (lf 1155085) (lf 765700457271476244) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 693635708220522516) (lf 12416639157) (lf 12416639157)) (node (lf 1810593) (lf 8188231762) (lf 1810593) (lf 1810593)) (lf 9371648630159615164432)) (node (node (lf 5838675991) (lf 1157555957258895398) (lf 5838675991) (lf 5838675991)) (node (lf 2105535) (lf 882795691481792534) (lf 2105535) (lf 2105535)) (lf 68727329169461) (lf 8855274910680699322396)) (node (node (lf 1319065) (lf 666609718583787532) (lf 1319065) (lf 1319065)) (node (lf 52232104534031) (lf 7453367395972985421850) (lf 52232104534031) (lf 52232104534031)) (lf 3490065) (lf 7822338316140471222316)) (node (node (lf 1433647) (lf 738668406630432782) (lf 1433647) (lf 1433647)) (node (lf 16711884953) (lf 8781532975879558823974) (lf 16711884953) (lf 16711884953)) (lf 3195219) (lf 9372062992111659581512))) (node (node (node (lf 112711552966797) (lf 10805198870) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916399583387) (lf 693635714394570772) (lf 103916399583387) (lf 103916399583387)) (lf 136905372803273) (lf 7895909108658213191704)) (node (node (lf 1270064576834273307) (lf 93469293887530) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 112713432342661) (lf 93463991631894) (lf 112713432342661) (lf 112713432342661)) (lf 1153058409375531192) (lf 6862963501421172195358)) (node (node (lf 100617059377319) (lf 693631316213841932) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416017) (lf 1044919784133427226) (lf 5436416017) (lf 5436416017)) (lf 3522845) (lf 9150666020136072118318)) (node (node (lf 7010555477762724118670) (lf 693632415859687438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6241869909) (lf 91267653337126) (lf 6241869909) (lf 6241869909)) (lf 3228003) (lf 9298276037806919712880)))) (node (node (node (node (lf 13221798021) (lf 88520082276364) (lf 13221798021) (lf 13221798021)) (node (lf 11879653521) (lf 765690007481827342) (lf 11879653521) (lf 11879653521)) (node (lf 8523604059) (lf 93466676592682) (lf 8523604059) (lf 8523604059)) (lf 3252619)) (node (node (lf 927837190414786698) (lf 141297579884570) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091053) (lf 765693308701065236) (lf 16980091053) (lf 16980091053)) (lf 16913399980) (lf 7379409283991684235292)) (node (node (lf 86322065875085) (lf 17247928402) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107132035269) (lf 8187953174) (lf 128107132035269) (lf 128107132035269)) (lf 115457138711704186097745982) (lf 8043708244528061857822)) (node (node (lf 32438747504683) (lf 765688910654554124) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 765702104525652004) (lf 48933972254741) (lf 48933972254741)) (lf 3391797) (lf 9372080996614564446262))) (node (node (node (lf 109962438312080) (lf 1071945231530573838) (lf 109962438312080) (lf 109962438312080)) (node (lf 103915996881045) (lf 909805198242299918) (lf 103915996881045) (lf 103915996881045)) (node (lf 778321) (lf 107760327770180) (lf 778321) (lf 778321)) (lf 3473789)) (node (node (lf 117108525703317) (lf 882796797234806822) (lf 117108525703317) (lf 117108525703317)) (node (lf 516157) (lf 1071938083362816020) (lf 516157) (lf 516157)) (lf 139654084813006) (lf 6862972507520915324956)) (node (node (lf 122606218076303) (lf 639588118403596300) (lf 122606218076303) (lf 122606218076303)) (node (lf 44535388872717) (lf 7231871359099246788634) (lf 44535388872717) (lf 44535388872717)) (lf 3350935) (lf 7379535391378320605224)) (node (node (lf 11068316686594672459788) (lf 76974002192396) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8120901717) (lf 90168141430820) (lf 8120901717) (lf 8120901717)) (lf 3457353) (lf 9372026955618059157562))) (node (node (node (lf 42334217805837) (lf 1157552657516003348) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 882786895388655636) (lf 12416622761) (lf 12416622761)) (lf 2105553) (lf 7822230214356251344912)) (node (node (lf 84628054252200188107210772) (lf 91270270631974) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515681) (lf 90167738400790) (lf 1515681) (lf 1515681)) (lf 66528440148023) (lf 7822338307344378200092)) (node (node (lf 160531650773029) (lf 747674506507763724) (lf 160531650773029) (lf 160531650773029)) (node (lf 14966972619) (lf 909811792627712026) (lf 14966972619) (lf 14966972619)) (lf 3424537) (lf 9372080991117006307372)) (node (node (lf 61026049810447) (lf 78070828679182) (lf 61026049810447) (lf 61026049810447)) (node (lf 52232909840411) (lf 909818389697478694) (lf 52232909840411) (lf 52232909840411)) (lf 3342675) (lf 9372081008709192351820))) (node (node (node (lf 7527046286980976582794) (lf 10805477398) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4094124085) (lf 7231862348601457147924) (lf 4094124085) (lf 4094124085)) (lf 136355549880520) (lf 9371765728147973521432)) (node (node (lf 120409073885339) (lf 141300398178372) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561655931012) (lf 909834881834975254) (lf 116561655931012) (lf 116561655931012)) (lf 68727732002875) (lf 8043564129339985739806)) (node (node (lf 1384489) (lf 6272631652368769122316) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 84670315135002) (lf 16174948559) (lf 16174948559)) (lf 3227941) (lf 9371765743541136310324)) (node (node (lf 8781505959783715618958) (lf 7231862345302922264590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8389369941) (lf 882798993372381226) (lf 8389369941) (lf 8389369941)) (lf 3178857) (lf 88520082333708)))) (node (node (node (node (lf 11342585989) (lf 725164211931660302) (lf 11342585989) (lf 11342585989)) (node (lf 1499317) (lf 765690010166181902) (lf 1499317) (lf 1499317)) (node (lf 8523603999) (lf 8781560013969997512772) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 82209907429036952849072140) (lf 1157518573728776228) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341883) (lf 882786899012911124) (lf 8523341883) (lf 8523341883)) (lf 1957999) (lf 8043492070646436053020)) (node (node (lf 8117414157133615890572) (lf 141302814376040) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1486246156383649867) (lf 7919796246) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1153061708313116862) (lf 9298140884738121613342)) (node (node (lf 1342130966965370923) (lf 882782500966400012) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 121510330671253) (lf 8781532974780047196196) (lf 121510330671253) (lf 121510330671253)) (lf 3440961) (lf 9298059835337991585850))) (node (node (node (lf 13624254603) (lf 88520216461326) (lf 13624254603) (lf 13624254603)) (node (lf 12416639143) (lf 78073245089806) (lf 12416639143) (lf 12416639143)) (node (lf 106390194915959185433296928) (lf 111058862358602) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3383707)) (node (node (lf 810733705035423876) (lf 91264968343585) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 499761) (lf 882790193923571734) (lf 499761) (lf 499761)) (lf 111225898279995991730552880) (lf 6863008536317934354460)) (node (node (lf 999903581619609742) (lf 639588121087950860) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 121509793849541) (lf 747682208726433818) (lf 121509793849541) (lf 121509793849541)) (lf 3514795) (lf 9371846801737359360040)) (node (node (lf 95119232770189) (lf 6124985643284297842702) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120901657) (lf 7231889380094826070054) (lf 8120901657) (lf 8120901657)) (lf 3195211) (lf 9150539933640156676168))) (node (node (node (lf 112709673787531) (lf 88521021014038) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622809) (lf 1071938082556788756) (lf 16711622809) (lf 16711622809)) (lf 1908841) (lf 7822338300747308433424)) (node (node (lf 14564139161) (lf 1157536166317735978) (lf 14564139161) (lf 14564139161)) (node (lf 2105505) (lf 882796790993436694) (lf 2105505) (lf 2105505)) (lf 1684415537855774774) (lf 9150566931048665137180)) (node (node (lf 98967590600869) (lf 76971317051404) (lf 98967590600869) (lf 98967590600869)) (node (lf 16040714383) (lf 909811795043631130) (lf 16040714383) (lf 16040714383)) (lf 3244315) (lf 9297996778346138517550)) (node (node (lf 131403519221931) (lf 6051225688587089690638) (lf 131403519221931) (lf 131403519221931)) (node (lf 67626072694811) (lf 1044926379995054118) (lf 67626072694811) (lf 67626072694811)) (lf 3408225) (lf 9371927891819419615318))) (node (node (node (lf 2080514063) (lf 738678859909857306) (lf 2080514063) (lf 2080514063)) (node (lf 4094074909) (lf 738671710534139924) (lf 4094074909) (lf 4094074909)) (lf 1117024664621220008) (lf 7822338305145354944536)) (node (node (lf 981886983952629915) (lf 141300398473284) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1753288) (lf 107760058925078) (lf 1753288) (lf 1753288)) (lf 13946306041455445884986) (lf 8043600158137004769310)) (node (node (lf 10920940896786848227364) (lf 738667312621846540) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027432081) (lf 7231871364596804927524) (lf 14027432081) (lf 14027432081)) (lf 3457321) (lf 9372026952319524274228)) (node (node (lf 3288703017) (lf 738668411999256590) (lf 3288703017) (lf 3288703017)) (node (lf 8389369885) (lf 8781559999676346351658) (lf 8389369885) (lf 8389369885)) (lf 3244399) (lf 725157614727577612))))))
set_option maxRecDepth 524288 in
private def p20596 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ec3ed47cb8c3e155a3b8c6650f151d1637383ff0156340431980d68b3f167c162466585be00e4668459d89f21f9a2bec35f096d15260a380db014607fe2ab861f0a9505ee3ed80bb0efd0556296852b0a621fcc29787f10992132c3ed80b90efd009e002800305be0b6422980e1015214b42958531088a0b3c01c813f0e4a009c030c6e700c6018424e4027828600e401e804f0a5a14ac29887f30a5e1fc429082dd059e0ffc1438d010ace14e42be859d1a2a1d540138745049607fc16282a305420a743b880b70f6e07bc0b3821d02f605543bf40278a5614c401680270f96199410085489a2b0194669454986de05142a480a29a27179c2ad4d1191ba23ec0ea88b89a1f01140014d01850e045267ac4cb19e91cfe298852b0e7e1184680473f8a6214ac39f87ca9a1b14c429784769a1710fc09885718ae21772684c43f1a0f155c30f85e08a7b14f42a645718c7e15c2682c0db0c66045230ac6270c2914ce299857502ad340e1b0830099a300ec6684d0188ce1d1239fc4630e7d135e297852d0a561fd426b87e099ff24241ed892c99fb0bac662ccc502b115062a0855099f7048441a4cf3877e036a678c5310a5e061c23c4c878b520baa2f5c5eb08b9240e22e8c87063d1f561738cc502ad18ce2b386330aa91e9629e860680bb017400147958f4a13e43ea4793801e08e23c7c5310a5e247c4568605831e11fa29dc6050a7616d4184478d801e000a3c5c00500051dde0208caa8e6b002400146c3807a000a33bc0a9075118862a085808c3b114c16f82d901c116ce00680028a7f00fc00140f58092000a05bc52b0a5e1e54298852d08a6113424a80b7076e0eec3c6878b05da0e8205bc5310a5a125407a852b0a5e1e543cb852108a611342228cf1015202dc26484cb0f1a1ddc1d080b901760b8c1a082ed0cee1b0c3c5814707fe0a1c29f85390ace18c4088850b01c60f943c783df07c2240a29fc52b0a621e4c1b685b3060d02de07a852b0a5e1e5429887930a5a1e5c29080b70e6a1b0a05bccf1015203d4295852f0f2a148467984e90c3a188429c853f0c62156c05b867719f3051c06d4cf7840e0dc426040b78a5a14ac3cb8521016e02d43c6877707ee33d6140850c99e709341238677016a1dda678c5310a5a125424b852b089a0b7c16a8cf119e61b0c037811e99e703d4295852f0f2a14c43c9852d0f2e148439ac3ff050e143467786310582092c12685390e6a19dc30184c1005a0db43c54cf18a5614bc3ca852d0f2e114c22684c907461e32677c28707fe13a4286861d19db18cc3184ca588ba32942f542e585ca16c42bd815a998b15e42d7c5db0b5d03d6298852d092e125407a852b0a5e1e54298879308c20c443c540f58a5614c43c9852f0f2a11843c584630e6a14b43cb8453089a0b6416a83a119da1e34012802d02ba132411c80c101ea33122aec5410ab933b6295852f0f2a14b43cb87770996245c298879308c21e2c231873508a611341d088fd0f1a0e4c012802d018a216242dc85b09c6215a675c1110ace14e42aa80da99d308d40b24ce785ce16a622e85a919cb18942f54ce38a6214b424b4ce1800e000a66fc2730449337608887858ada14fc31c850c81eb001c296852b0f2e000c07980f50f0a1e3c66dc4f9125931c619a8c7099b301040014cd7845a056a66ac1b118bd334e298852d09291ace20380f5023913be23884ee850b0a1413e82790d650a1635682850da5331e663811499a30b3c222813c81e703cc0014ccf8076000a666c59d0589332e2428c5f88ba317c0cd4cc98a8217a2663c43f0ace18cc2ef458d8c661632662c14d082201bc08e45e58a7e179421f4cc3850a0fec0db833b0b22172e2f385ca8c7b18fc31e4cc1976e0f745d748af8ba2157e30b855e88eb11d4277484d915e22c4170484b909621341704cbf916622d41704cbd8ac218042c34851846a02fa427c84f10a20b8265dc5850ba132e62ed862c996f0a1c65b45198a46146265bc52507fe0b1408a859d196b18cc2b34cb38a5212fc658c2c50c0e18242d04caf8ba21cee30b86288bb318fc2ec45ed8bda117239bc5310a5e1cf439b84610e751efe2978453089a0ea41cd87be995b0d3463a45378a6e162a640c48b064632040cf4cab8016000a654c01300051e46298852f08ca119c3c845c18a6214ac25b45858c2e170229ac58502ae14d42bb4ca7872232522bdc5370af506666308198991f14c42968c8e994b14cc2ba815a99470e44650c38b193f0bac64ecc6f0b99326e00a8002992714c42968c929933041c0774c9787560e322eac5db0ba917c62f8845c992b11741c585f18be2174e30085d29927070424b4c91861e11da647c3410929323608380b2991717c422e4c898c4a15d22a1c6250a85321e62e85c0990b31840ce4c83866231ea63acc75064531c61908c7105cd32062c48c7f8bb6171263ec8a502f2241247cc8a102f223e263dcc75064131e60088c6898ab121462a4c77915a05e448f4c7598c61702639c32105d631c62de8c6f8c4a16a2636c039014a025a3b5c5310a561dac3b684a3064531ae0028c698072000a633c45d18be067a632c6170b09318e29a85ef8bde117262acc5518c3117462fc58518bb185c2f74c5b8a6214ac0f284b898b3075462bc485033d31560ea819e98a70b7416c816f0325) (ReplayFast.packedGroup 6 0x814034802b00521d2c3458463049615440a383bf0afe036a034c21d062201a410280b1015214b4295852f0fea009c29082dd059e199c0a4839908c61d2c01681850d1612fc469824d077e036c41e855b0bce182c2a684bc897f14ac296821d0a5e1fd4013839908c61d2c016868b030a199c0a4831100d2081405880a90a420b7416784e709ca036c2ad85570bce187c305854b014212f424f81f70eea07640eb8c9311690e66295852d0cce052410e831100d2081405880a902a614bc3fa80270a420e6424f84bf0c0e183430485a70ab216042a8874b005a1a2c1268cf28aa3092c0bf4399843a0c5441a80b10a5a14ac16f844505ba0b3c1cc818502e207d409f88710e4e048444883b7808e32a21ccc91d106a14b429582dd059e0edc463421d8162004c296852b0a5e1fd4013852105ba0b3c3e8836d08c20eec18485b90bce182c10e88350732199c0198207030a12fc463854d893e0ede0ec859687330b7c22b82dd014e0874013852d0a5614bc3fa87d108c202c400980030a7221c210ec5310a5e1812058c1530a5a14ac29787f5004e14c416f845705ba02c433380a7001208743e884610f1e0e64302859c87330bd402f8002843b14b4295852f0fea009c1888315005616743a58463123d02c6296852b0a5e1fd401382df08a6113416a8399023e1ba410e8311062a0ea42ce87dd123e216440980b108c601443c0874b02ba1d5a10ec2df0012026c229821c8733009c1b88207029214b4295852f0fea013c05185510a9a169c30485e90b7615641cc87d108c20eec18443998a5a14ac29787f5004e148416f8453089a11141678311062a0ea43ee83b710b6167441e891f11fa118c1cc874b087e00b4345824d0ace03622cec52d0a5614bc3fa8453089a0ea43ee885b072a167447b46318346125a1a1c343007e01ca21dc52d0a5614bc42d87f486d314c4297847880d702b41fc83f680d314b4295852f0fea009c16f845708a6113416e843b08720dc41b486670fae029c015802900d601a4027874b0d161d5c374824b05060fdc05686308cab215c11c822d0f010816013852d0a560814103874b0056199a2cec52d0a56114c22682e307361672327c52d0a5614bc3fa8453089a0b6416a823907521e0426687dc8c6302a42cec3a90fb9165e0fb87748a9f179c2a7456d840e0dc404f4567827e04bc39345398a5a14ac332803b00721c9c67d889081a303443cb44d7828a0a1c1ff87851a01038e00580e281a314b429584d701a21f8223fc5e70ad90346068887a82ab055437186d501d61a9a0aac1550e22039c3d8421d85b2038401841a5996213020bdc3110065055607480e50e4103ce135819c817b02f432780570ca902f602980550d69018e1b082fc80c30c44018402785aa009c22682df0a5614c403086e7023e001c031811d0a5a1fcc00180f30d661edc66d87e680c70b54013844d05be14ac29880610dce047c29687f30a5e1fc426484cb02f50186295853100c61f6c05e86890a5a1fcc1ff828700c214bc3f883bf049a06940548453089a0e8a071c31105e902f6030852d0a5614c43f9828707fe0514290845305be02f2030c0610a6214ac226844505be0b3c071406380c214ac298844d088a0b7c167806301c7038c09d872501ce0fa43f340638a5614bc29887f10a5a1fcc264828707fe0514290845305be0b6410e868901c202a466e40618a5a14ac29887f3050e0ffc29787f108a60b7c16c806101c6018c3ed821d0d120554070421d876e051412680ad19d5055603080b780923382031c0610092114c2268cab0741018603085310a56111416f82cf02761c9403187e701ce055434480cb016e11fc055877f113a14b429585310fe613e410e87b688ff14ac29785310fe209341df852d0fe60a1c1ff81a5828a33aa0aac52b0a620b3c22282df02761c94073852d0fe60a1c1ff81450a42114c05ec2d901c202a40aa8cdc80c7111422683e680c314b429585310fe60a1c1ff8145004e14bc3f8852105ba0b6416a80610a72159c318806319ea1434285877f099208e43ed80a9017a044407185970eaa0734001852d0a5614c43f9844d088a012c0d2847e8b2f06c4671406380c214e4318852d0a5614c43f9828707fe14bc3f8852108a611340318cf50a1a1dfc26487db046a0c441d4447f8f6e0fa42ce422f8096000a05dc0430005018e295853100c608bc05d877f01561a2416f82d90152114c070422f8a6214ac29787f10e7e11fc43840bb82ba338a031c15300c214e42cb852d0a5614c43f982870a5e1fc4031877f046a211a031c4cb048e08ba030c52b0a62051429787f10aaa018434483bf049a0362030c45305be0b64070815510f1009e296852b0a621fcc29787f1009e009c3448147077e093405d877f00c21d140028063000521260028cce8ee3051c1ff80ab1a010186298852b004e1a243b887250a5a02ec3bf8005000600e401d8061020a02ac05f88490242206a05dc0050176000c29585310ee21c9401c803b107a225c0908878817702ec29585310a5a1fcc29787f108a6113426483a30fb5216e42d885881770014295852f0a621fc40138689049a0efc0a3804f0a5a1fcc05480bb0006036c2aa85390ace3404373806380c6334a2bfc5590c1215fa1fbc1471a0902ee296852b0a621fcc1ff83f70dce)) (q (ReplayFast.packedGroup 6 0xd7c17e453582ea05cc0e781770a691c8e18186e7869a0bf229ac53503351b960ab86e383361b560bb81cf02e1189e01d8011000518960d8816489bb138c2f6861509b9185e1c88388811b0a8c046461186060bf2307c34d060118261a6831e8c0317541c445f9993e0e22273c3d109cd17de1ee838c8bcf12f42edc7a50bb905160a28cc6828f120c3b5412f828e04ba2d3c52519dd0ee605487be80d70ee40354599828a32da0bdc00b02f504ce29281328a47149c67a4517807616ca277c52f09dd11d6297847489d3149c2744113828a044a08ac1450229145629185148293148c28b409d82920272051c1490145027e0a4809e898314a426040d7828e035a06ac14701a903660a380d88a1b1494286450b8a4a142a25ec5290979164e2d385928adf169c2b745738bce15ca2b2c5990ac9154e2cc85528ac7176c2b145478bb6151a2e4c6090b91163e304858e8be7180430845618c0215822a2c6170a8917a631385f88bc7189430745df8c4a17da22ec5f308b910fe2f4843e8bbb178c21f45a38bbe10fa2d0c5dd087d0b162d182c4828716841624131828604c2050c149014108ae296822a848f0544123434380220d0a034c14f00d11b0e00b82f68adb05242b6411187ea044235ac52919ed046e0a6811a814f0544053411d829a047209fc14b027d04ee0a5813a898f14c426346b389160c82070c14f01c113b629784ec89d714bc2754139829604e209ec14b0279147e295851e8a3b14ac28e451b8a56146a287c52d0a1d18ae01e862a8d4f012c19745a5858a10fc66485a48b37166c1624689858a169c2d246658072029403a465586be0c0231fc19b02d6055a2ffc3db06460b2e65d838c83f3117462e85fe83e707cc16581f88a73120429c45958c7e16522bac57502ad036e02180da8c9f011c317c273035d17162818cb90b8918ae0e281ac803f007c001462983c605d230fc22302e9187623287368c33120424389068c0f14bc29687cd09e61f0a302c4e309b917f626487688beb180430c45e18c0218aa2ddc52f0a56231c46a88d90a26009c3b984630e59162e00d88c68aeb117467285748aa3111422983b10a56236444188cf11aa21942dd88c4894b153425285e10b1505a62a68551094a05a42c588c507be220a2f0c5310a5a129427984bf0e461b9407388908b9f185c2ff45bb8a260f7c1d687de8b3b1204289859c8b73144c28145b784e60fa22dac48707c20c8a2cec50318c618a22cbc5210b9d162e298852f0f821f8c23387408b03073c633457f8a9a14c429784bf09ea1cdc3d984670f3512fe298852f0a5a12fa0b4c5310a5a05a4252874309e61d022a6c52f0a56009c39f854d08ca1f3a2b8c503195e0e322b3c52d0a561cb439584f30e51156e2c585030b3218ba2acc5f107191546298852f0aa21e443c384630f11155e2448c668aa314c429787310e661184397454d8a5e14ac39f87488a73144c25645218c4e17f2273c34d064513962fa845c897f1fbc3a184670f9112ae27d84f9005111de1358c668877335424b440b8916240a1fcc52b00521db427c876087af074c62f43bb8662240a1ccc4a9094e009a1b6c085010e1bda184c3e1060f121c63d42df8956118c26d424b86f6100c22d42478706029a115c40b0a1d047e0a6811e82670a1c285408d82860d8c046843f0ae204ca088c14504f603a4088421d8292014c1fe8114840b05141418051022904be12683bf087e341c06b4069878e0382014c52b0a5a01a4345861d005204bc096c04319c101a6014812f008601a46708029025e010c0968859000600243274069825a14b429582df08a6113416a80a90752081408f8068825f04bc102c00518d200a2097c12d0a5a14ac16e82d5025e002400381cd0c9e1d5c4568813036623a2097c44d08ae04b4669834b1a1e00a2096c12d06363434096c2e3005214b4295852f0fea009c29082df089a111416a83110fa20db423083bb060e1fec2da861f0bc2002c63c8003101a01040228891023a2414374810f087e0f5c1f287ec81b7078c0d740698fba02b437440298a5a14ac29787f5004e00a403480d1106a118418887d081a314c42978c9080d300a4416883d0a5a14ac229844d00d220ca05ac5310a5e02c618a8476805302d418a8028815f00343614029816a00a4296852b0a5e1fd40138453089a0b6416a80d1047202c43c084630e960c44016843b07521a2c05787dc81a302d4014852d0a5614bc3fa802705be111416780db08c61d2c015802d0cce1a2c09f8727010602143ba87d918a60bec06840db816a00a4296852b0a620b7c22b844d088a0b7416a82cf0622001c09f88710e4e048444880030a72011c02480b9839a0d2c24e40b5805214b4295852f0fea009c3e8836d08c20eec18485b70c12156468687fb016202a405a868b049a036a05ac52b0a5a04b43c08029004e14bc3fa87d108c2343405887fb06da0eec18485b50c3e178429082df088a0b3c05c80b5027e21c43ee86e90e4e04bc1fc843e825b009c296852b0a5e1fd43e884611a1a00a405880070ff6247c454836d07760c242dc85e70b46148416f8457088a0b7416782470456000c09f88710a721c9c09680a7058a081c33340b1923e22a4296852b05b20b5432a406987420e443ee4029816202a40a9852d0a5614bc3fa8027043a) (ReplayFast.packedGroup 6 0x14ac1dd45338a5a14ac3cc87c709ea1f121ddc7a109e61e7a1d0cc8f004e073c298852d07420eec47d85331926125c46e81b1199514ce64783bb074223ec48084810a662284298852d05ba0b54272857b092a125c1a381b1039a335c0258ce110a5159e27184d8899b120422e43bb804e0e84229844505ba0b3c1dd8c9303ea0d6c45543bb8a660eec298852d092e06c424a8331099a159c17583911235159e2b385330a5a14c424a8331092e06c41dd82d5068e0b740e684cd009616c42bd8cd719c221722b3c5330a5a14c424a8331092e06c41dd82d505ba133416c82cf1099133624084cd114e0e4464344cd8a5e14b4295845d0bd616bc64482eb02b60e4426684cf0ed21fd21ddc3a10a5a14c424a83310a66244c1c882eb0b5a174c1d0891307120eac180835b07750e86298852b074114ce49680270a660d644928481069a073c2f785cf0a7224aa2a8ccd5093914ce49685c1124a120464788fd004e1544299888a8ab706c40ab4551925a17044928481191e23f4022832b0a670cc417e84a58606339a1fcc55b033d0eee41c801910e90e861ac84b687330cc4173436987221802172c391070d088e0e2803d035508860cd81b1115905a600280090171051e67685a280cf010407d8067012504f62d482e881a30f6c1c640b187b6156204dc45d18fe139429b85310a5a240c191833109561f6c24e40298bea322a013c027062205a2013c5310a5a125c24a8457089a0194014817102ea009c058809b08ae114c2268445027a20b40eb88dd00963172014c0270162026c298852d092e1254448845708a6113422280291a2222e40e281d9069620b41ad8546805300a404d852d0a621254448852f0a561134222834101a20f8c0bd814711aa231c45e88d9118a138c28983db0fd505ee24186191221051e068809b004e07542968531092a0d040a385310a5a125c0d888df038217ac63e85331149051e2968531092a026c0138399077500a62968531092a02c447e83411212026c013839906621cda013c52f0a56051c3b98027016200a447f80d104422482014c147016214b4298849502f60d040688028844311841888762805314ac226844507c61db40148cff122d00a6297852b0ee600a426584e30eb6248c11083f882f714bc29587730052114c22688fd074217f20a3c0b1013614b429884950662051c480892f125a0d0406889111246120c271876f1205051e04d8769016214b42988495089a1114240851311fe0d0448583e307b6117463f814682d305ec17f413d808a0d6c04b802b80560bf2058c52d0a62125444e83470136125c0d883311122113416a8547064a0c9c1ad88d3038206bc3178223044204740ba800301620da42b3813d000e0b9209ec2cf088a04f40b481d9118e129446c4169908605a441a42e5860615440ec8833104620f440d8391045a0b92058c1750a6214bc16e82d90162064a2b3c44d05c6114c1d0852f0a5a0da42dd872d0ace1da41c887650ece132c3ac47699232144c48d4567925a31dc2b3472d8a5600a43ad872d0ed2133c63b48d3913a151c2968531092a0c9c1a3849705ba0b5439a81cc91570ec4180489d85c614c42968497092a115c2268065869601b40328002901f0ec468147378906240a04dc8910a5a14c424a809b120e323c47d8331124e2494489839105d616b42e9885910e9026e18e889108ae111404d83610a8f0c040bdc453088a0ec204dc891063a14b429884950662125c469834d0e6e026c0e2817a8137224418e85310a5a125c0d884950662115c226880f0696026c649817b8816239a04dc0d1123a0b7416c88ab032622740ab85790a8e016404d817a8e6f2244298852d092e0b7416a8175102622ac39b81cd0086317611181ae8e6f14c4296849703620714473848b0e6d314e2f685e908d9234e17e852d0a62125418888d291ef010409d48d388ae1134636834a919f075462f48b583661cda456c33109391dbe1cc85310a5e14ac3b784a30ee502e6298852d08ae113416e82d5017122760bc817702e2233a44bc03f068e0caa2bac1b30ae92246298852b097122361988494911714c4296849d05ba0b3c2e0832b034607d2441c25509d921ee00080a7042e00d243cc01705e921c60f981f5041605ca416c82b105a116a235c4e308d5219618182fe90b733b46664859875a0e22423c18702e5204e0c28170901b0a4410482e08ff70c043f8c2fd07860ec23f7c949073626b23f1c88d11160b823f0c4e308d91f7e18882fc8fbb0e4454540e1879603823edc1b103391f660d88ce88fa30ddc17e47c9830e05c23e0c3dd0bde11742c285d50e611efe1d583008f6f003c634447b831e0c5423d47b387121d5e18183ab05fd0c6e18d87568dcf1b9c19147b186620c8203dc07b000201da3cdc25509d51e5e18882fe8f2300744aa4609860618223c7c3230f1332ec1c5411981fa053408c845a8f0f0e541c4472b87ba1caa3c2c00b06220bda3c0c30b05f91dfe18782fc8ed7075c0cd475780160bda3aac57305891d2e18782fe8e930cc41c782f88e8b138c26946018c0211723a1c34d12051d060e78c5e846f08dc0b2473f86e232ca0c0c18102e1182630482fc8e6f17bc632819b039e1cce2f58c8902e205dc0ab47318bee0c8c397c3ab0c1d1cae1918cbb0bed1ca60f581708e4b))) (q (q (ReplayFast.packedGroup 6 0x1e3a39ec04703591cde1ed838a8e5b0a2410582e08de3104408f418d831a0582295c52b0e891bbe004818d02c51b860df800f0172095c0b243818702131a148c009030a0a42347c1eb02e91996204845a8523058414881628c67012c195428b835e0a2c0d5439983ba08640b8428d83ca06aa125c3c3049508461a8832281ef05c410881ae80ef0714315807707320a3407b800d02350cfe19f830d08b518c602580f902e208460d582a904a2084414582e08c5f0f84281461d87360ba230cc38b0aa6175a303c8610bf305440a780090bf117f60a5814d04e603ea2fcc185005d17060a8814b0b7516f6009814d029e21422ddc1e3012516de64e838a818305340a780c08b53125c24c8293081f103c287458d86ee12cc10784c68b17125c1bec37d098d15fe0f2817488eb10b409c425d84ba11d2089c3ff19da32d42c6850b022609ac0da457d88560ac22acc099012e10b415788f685630ac428e455186820caa2a6c63301ad151e0f282228a6b00f40d582ab0359009e013880c8233009c08c424b804e092a22dc02708b50b8601382e08a67131c1078531837606aa1ddc3bb0e3d14be07386d28a5b1d7c3b084f30eb914ae2ea861289e3331417444d986b60cba25fc395192912ae1c885f888db1b6438a80e50f45119634786f101d21bba22bc3ad0c01114e0bb846c889b1754191834d192e0c02222c3ab195a0c0221dc26b033d0eee3d780e50dc10e860238102873300f403a431f800a1992177cc8902b1045e1ee838a81370e4417440298052026a03cc03b022e01e216ec5130ae10b661d68558844331bc175419389e61c420bdc04b035903e602581ae817306fc0078160816b002407c409b8a261362031c5e30bd5009e298852d08ae113401383a101360c0c05a80b9120a05ec4888495092e07140d0834b00c61534110857f09ea18720bdc0b9074224441d080b911be1224298852d092e06c41d080b911be1d0401340b98172151c177835f02f60e6205cc54705de064c198834d1206121c05c419381360c7c64980b505ba0b641778c5b03260884181854d004e14c4297852d093a068405c857f09ea1194230873c863f151c177835f016a20d40bd88e318b6162a0bdc547069a05ea177c54719a60cc43a18483090e24a2110c3030a5e14b425f846508c21d1a07cc18502c1026e298852f01f2324404d4169845a056204dc09b004e14c4296891f044218c40b4422181f2088417e82ef0005088604d8169192622a407c8cd30a6214b424b81b106620d3411085bd1912335c64d885684430e844828221063d05a60b4834d013610ea167c1b319ad05a63ef80f98136009c16e82cf077605a44718445069a17040fa80f918d20e84482848b004e073c298852d08ae11341a58550888b026c0b483bb0877238c1d0817b120905a66698331077605a467885310a5e11e40bb83a10a5a111424b81b108a610ec3ea848b1149114e47a848b11b9111666983310a5e14c423c8027077605a40b78cf10a5a339c46e88a10a6a06c424b443b8faa227a1ddc3a10a6214b422b844d092e12541dcc1c506950886243892280c7324c1d0802708ae111416e82d90326316c18881e300c506661c8813c81730884013409b817217041a6809b0332009c0bd88f10443316c0f488d90036210a0bdc027039e14c4296848b09ca240c29b822081730ee404d892f0742009c494817b125a138c1dd85ed0bd218542368177017208ec43e83ad0c090eee04d892f125a138c1d0892902f6009c22b8453088a324c45885ed0bd211b40bc88d903c6203a1dcc09b12350e66414801910d1066604d83a11221026e04d8489004e073c298852d087505a601385310a560b7416781f10afa07ba07cc3a102d1026e04d83a1004e14c42968457089a06641cc862b19c6068c00180f905df0bbc6694399804e14c429681a1092d0b563f484f50f590666476819911d107e60fc853883330e8446f84870a6214ac0cc851311ce12dc1a683a111be121c298852d111a240a0ccc4e305ba0b6416a82cf191617b42fa85e909b611b411d817702e605b465f40b985ba0b3c0b981f0813706642d483a1004e14c4297852d0a56026c05c88f51216237c27187cd0f9e13d4278879d08ba06842d78399093902e604d81990b52117c297852b090e02e446e88ff1926138c3e785ed0a2617a447d846d18b623e445c40b9813606642d483a10a5e14ac226844505ba0b6416a82cf017223b41dd84e30f9e0ee4303884f0a2e0fa205cc4870b520e84297852d0a56113422280b909c61f343e784f50c0e16dc3ce40b98a6214b422e85af05ce0cc419a849d038a205204dc19509120bf41a6809b01710eee1d085310a5a115c22680f98696125205cc1990b520e84297852d0a56113422288f51216138c3e687cf077213d430388550f3a0fa407c8517195202e20ccc5a90742009c0e785310a5a0eec2998489092e06c42dd84ab033116ee2dd8349074214bc2968453089a111416e82d5039a1b0c1d183e30f861f1411a84cb0ef516ee298852d05ba0b5424e887905ea00440e645338a5e14ac226844511da138c3e783e30c0d0eee01385310a5a14cc24b81a1077514ce1d080270a6214b42268445092e06841f185328b530e8448484870bde16142d487b119a516a61d0890907b6245a1ddc4ab0a5a) (ReplayFast.packedGroup 6 0xdc40a7867908aa028c2a4854f077e182c13184c108be09620d2c20706e2069228cc14d02a2193436680870402081c358848f0a0d14261b885db0d69141e0a5814d0dba039438d44f988de00da131c08704c61eb21ddc087029605341dd42d585b60b340d681a9008607da133c1c10351098e0a5814d0dbd07e6043814b029a1e0c37e80e70d7d07d61a480e281ff06cc65240db890a233a043c14b029a03fc04381f51101021e0a5814d01fe226c043888501b6073c07c81a9111206c40e084870e6621fa06dc14b029a03fc043888501b6111c166851d0c56200c44d8151029e07e40f280f9035206bc25c88890002123c248852d0f2a0cd4030888683f3052c0a680ff103e021c442889303f2052c0a680ff113204c444d41f9869a0d44353888883eb052c0a680ff010e22140a8801b103e010c3ce814b029a03fc04388850086226c44c880d112606bc0e78131890207e2043c14b029a03fc0fa8131010e226c22a844705ae0b4c22782cd0a1e225444c851d09d6098c44784e305aa1faa098c2d3089e143c22382cd0262147432d4131810e07d40a5814d01fe226c22382cd0a3a127c283814b029a03fc44a87f908aa0b5c2ab813109da098e26184b8826307f40a58141029e1424133826309f21a2c39387f50832020c28c81308a1307f40a58141029e1c4433e87bd0f76106404182a30262142428cc24d0ea9141e0a5814d01fe225422a82d70a2213ec20b84f30a5a1c3c1528083026215cc320851909d6199a043c1f50296053407f889b088e0b4c22782cd0a3e196c28780870296053407f88931132144c28385578a5a13e43ba45078296053407f889305ae0b4c16d82cd03ae207c3eb888907b61f8a043c14b029a03fc44984891132144c3b6808703ae31d440f87d7111107d60a5814d01fe226c169844f0cc6196c287855703ea141c44985131131141e169844f0cc6143c2ab814b029a03fc44d865b03ea13ec27a845505ae141c27587e88a0f127c169844f0cc6143c2ab814b029a03fc44d865b03ea13ec0a784f50d0a098c13387f902820934283871d0fc9141e0a5814d01fe2254261888f09c622620fac26304ce052c0a680ff112a065422a82d70282053c44c84eb0cf613e428381930d0e1fac27183bf049a223c0fa849f09861f9c103873e83eb073c24481950ff2050416d82cd112607d40fc807d083a0d9c685467b8296053407f88990ff20b5c0a8814105a60b6c166814f0fda1a2c37487270fea0fd420c84e3077e223c3f183db111219ec0fa80450f6119ee24f84c30bce1fca2abc14b029a03fc2ab889a8ccf052c0a680ff11261fe40a0814f0f5e1b4c33d87b907ea138c1df888f0bce130c3da4557839e155a331c447059a1472330c2070979179e10383710bcd137e28984de8cbb00fc1a3832c8cb7052c0a680ff11360544169844f0cba143c32d465d8296053407f889b02a20b4c22786590cc613d428786608cb7196c27c84f30cb9196e32d84fb0ccd1f5e0228151029621323e9c18f02c11e563ca87d309f61f5a3cac79509e613d43d1485783ca05c2165c2cb064121561ed8c7a8327064c27c84f50e41064e0c98708810f073c0a8814b069a0264043484d839e024a043c087103d20d62ae8541109915b641a8371040e1694162810b021e153c689856d0242035a41ac207106904be10383bf049a0a1c0978835825604a409282c50a9e344c41a412f850e0ffc1b88207077e09342d2843f024e048c2a0856d020e04ba150c14b0e120a844288782909f344c2a783bd109d214e22a82d709d5211e0a5829910a21bfa2cfc24904060b142cf854f108d214622a879a909f0dbc426ccf9108f041c051459f8406167c67c48438296053407580e909f21a9241ec15102961944103870a9073052c0a6870d01ce1b42297c14b029a14ba339c151029619441b883670e1612bc382466b829605340a7866b01ce19ca41ac56d020e035a38ec20706e21a2430684bc8dbf1b7c072871c906703941ff871e8ceb052c0a6814f0cea0394338482d82960534279852f8a5e1c3a0e4c1c908b520a617e830106060eac1c44823904629fc1c98ba090470e441ca8a76903706cc0ab481583c605c2378c42d027501be03786f084b30964276480f86820cb2406c1e9035d1f6e00582f286ef0ddc26340c7871e031a3e8c27302f510ce219851c8f9f121422e47cd801202ea3e4c3930715108e2a8842306591f1e1d682dc8ecf0e443b382e485bb120416e47c582a2052c04a47c382a2052c3d8c35b0129167e3e5859e8a9b0adc15c854d02291e860a8814f0f3f05dc01b479d869a025212bc0ad015613c2127c257049e05ca3bdc00f039605923b9c3df07191dbe07d8407023d1da618a82fc870700d401783c30706116a0ffc24d077e03640ff80a087930f7c1c541c987920f0417f41c78392071c170438987121d9e64e82e88ecb16bc2fd4763808a0d6c195476187021f44263475f841e16341c082fc8e870d7419542538aa616c20d1c25302e5061e0c381dd03421d0a0c3c187000205840d187c88e87061c0d581ad108e057c0f0824f0e8502e60df81ab035a14d405c475b855a0aa407c42b1885e0ac23acc6330d4e1d1e17e830104971084125472d866a0b9a370c1c1093502e600781bf01721b8439681648e870a24170474187b6)) (q (ReplayFast.packedGroup 6 0x13b422f808702a2052c0a6814f01d61a3406b84f90d41035e0a5814f029a021c04180eb0cd20544323820304920dc435a860b0c1a153c31080a1003605f204fc0870106032c16b845509da117c04f825d01ae05440a5814d0c921a54367820706e21ad4305854f00fe028206bc2d708aa020c276845f010e05440a5814d029e03ac32386690d421a5c1b886b5077a14ea065c14b029a20e407586a2813f115416b814d013e13bc368409f8106021c22a82d70296053407584ef0d45020e043845505ae05440a680830d9a193404f8203040e1aac28380cb09de098a065c083013e021c0a686cd02a2193410385070a320eec10086b109221b641fd836b05820b0c0a5869f029e19c40a083bf01ae036406581250d82179431c852301c9035e041809f0a320eec0a681510c9a080435880870d9a081c28384910db20fec15f855519da035c28540ad824204a468480d8813f05340a880830c9a052c34f807f08aa0b5c056814d02a2020c326809f0142153c366814b0d3e0a740a786710282149c12681ff058a032c13b86c101cb087c35e40d7888e0b340a5814d010e0eec04186cd09ea14740aa40ad89d6098a04fc14d01061b340a5869f053a053c33881510c9a021c22a8141087a10e41b5837106ce11b428386db092212341dd8285013e142c31d86890492090c12686ab0d82098c2388882813f021c223814b029a0b3427a809d82aa12bc28f4083810e05440a580830cea039432980d7021602b415c8269108e098c1df809f077620cc09986350c6e1f2c29e8cf901b2041c00c809c813f021c041867501ca035c08580ad108e098c1df814b029a0a7c0aa829b0dee09940a8865304f6111c0a08459021e141c1b8811308ca124c38a805307fa0454305854f0b96179404f8339069e01f418e8717096a0d8208ac1510296194c1b88447059a0424330411386e201440da85910a9e028a087c447059a0212085c1510296021c04180e50ca6053429485250a0e1c7c246848f0e2a01ec02987f681af05440a58087010603943298447059a07f410386f70a0e02140a8814b010e020c0728653040e141c0a6820108ca124438a8053091e20cc1dd827b0cea0b5c16981930266205c31c81cb08fe08743b880a904721bea056c087010619d405683bf10a6098a056c14b010e020c0728675015a090c12686ff10a2098a056c1510296021c04180e50ca609ec33a814102861a2466682c50b1e17243d2863b196a344c42780d70b3e02b408785a5021633e2087c087010603940a586ed0e260544329827b08b20b6c21a810f097a141c23984c702260eec2858193095e12c41b68716822705440a5808701060394329827b0cea0534247848d08ca1c5402881b7040a095c19d410f8296021c04180e5088e0534166849f06a61c5c17d87190836147c0aa40ad8282020c13d8ccd01ae1a2431d81430f4a14f40a8814b010e03943298447029a0b34056809f086a0144029846508da124c24883bb0a0e142c33081930213127c28f40d782a2052c043808301ca194c13d814d06d60dc42368507091a12441dd846500a2044a056c1430b4a14f4087809e8107053c33c80d704c60efc29380ad0212054432c814b0e12021c0a080830f56081c1b8856d024e048c0ff408382961c240438447029a0b3404182a7054605543ae80858962147a041c14f0cf2035c13183bf0a4e02b4042810902a219640a0814d08b20b6c08a845f098e04ac34480830c761d34028881100f612341dd83ff0a1904ae0a7867901ae098c1df8527010a04240a8865902961c240438141029a08040fe874d0eba043424884b107761e8c0aa83ff0a1a0dac20f8146822b149c2d384e90f5e188c247868904021d3206bc0ad010a04240a88659029e115416b814105421ff4276845f034a1eac27784f8815b053c33c824d04c6092439c82c108aa0b5c169844f09de1eac287812f07750216169844f010a143c3d7408582a21964042874d00a208040a7867902961c2404383ff01ae098c1df824d015a02a42cc81230a9902b606b826309921ea42658779029e19e412680ad02a21964042874d00a20804084808708aa0b5c169844f04720ea40a982ed036e1e64427859081af054432c80850e9a080409787ab0a4a04240a78679010e115416b814109da0a84277846f0e721e64124884f058902b60a88659010a1d34100812f0f56115416b87a3015a098c27684ef08de1e8439c40ad82a219641b580850e9a01441008109029e19e40a58709010e115416b82d3089e132c26483bf049a1de43d480ad015208e41d4815305c6330a056c3ff0a4a16640958144810b04240a88659029e19e40a58709010e115416b82d3021a0eec29283ff01060b0410182070e721eac277849104c61e8c26583bf06d6014c3bc815d047202a408a81450ad204943e580d6810704341dd83ff02a219640a58709088e116409787ab09221e8c1b58053015a14f42e4809f067201f40418085063a1d743d384b306c102b60a88659021a0eec09787ab09221e8c084814f0cf21154227856b043a02a405683a30f5104be292810902a219640a7867902961c24043845505ae0504097826309da0a8422f86b50c1a1a24121885103f10436169844f0a1d042604382bd057e0a0c086827f02120a1c3a687790f5e123c3d581510cb2) (q (ReplayFast.packedGroup 6 0x11041f5409d880a143a043c20903dd0216147850e8107082c156816f03dd01ae223814b029a0b34043808300d603a407580a102aa02740428435086e105434d810d0d4a09f428586370f4a147c0a681510296191c24f84af0cc21a8204ec2d3089e143c42140858296053404380a102aa027c041806b01d2053c0758669077e05443238527088e050416680a3056e0a6c34880d7013a1a9428586390bca0dc404286a0813b027c2938087010601ac07480eb0296053c0a68669077e028c15b80a102aa0a64349829b0d22035c06a859304ca0aec0a88647088e0504166809d0bba1e94056869901b2032c23240d980aa06d2056c09d029605342468493015a1a8206bc14b029a0b4c22783f30a1e1a92056c14d02a2052c32382db059a035c25e868d093e05bc16a81f08147052c0a680870142055404f808300d603a40a780eb0cd20efc0a886470a4e111c16680a30c1a02b423282790402035421c83f307e21a9434c848d0d42042425e40d58c76052c0a0814d087e142c04e86a4815b05340a8814b0c8e0504056843f06d60dc434c84910d4102b60a5814d01a9028e04f8087010601ac074814b029e05340758669049a05443238527028202b423280a301ab0fcc1f886a509261a62051c087029a052c041806b01d6050404f852701d20544323814f0cd209340568465014205541df8447059a028c35280cb891e1a8408485e6815b09e410086888147027c043808300d603a40a5814f029a03ac334824d077e05443238527028209f428586890c72081c10085e50d4211941b584910d31028604f8087010601ac074814b029e05340758669049a0efc0a886470a4e050427d8417053e028435283f304fa142c31c863b0bca1a241b5837104021a64350849108c90286035829f0106105c27d809f010e03a40a5814f029a03ac334824d02a2191c293814101420fc434c848d09261a84232820704f2069434484610c861a5c0a485150946135434d82fb0d390286043808300d603a4075809d053e105c27d809f0296053c0a68669077e149c0a085a10c7a145426a869d08aa111c1d8409d829a05440a5864706d60dc434c848d0d4101ae0438083014601ac073814d07e21b1c1f786cb02a2192404e86cf013e19ac03f8151029a19241b88207049a0efc22a844f0142152c2a787cb0c1633e435a80a908c20ea417686c4814705440a68083010e01ac0738649013a1b3c1b882070832027c335824d077e149c0a080ac813b05440a68083010e01ac07386490832027c335824d077e149c223814b02820b34085809d0d52032c21f85e50a82157431c80d90d5a080405186c7091a0354297828509e616940aa82a30a3e12c435b40d982160534335824d077e0b5c169848f0a5e148c35c815d047202a467c40a382a20534324820100aa028a06ac10b029a124424682850a1614ba065c083010e01ac073814d013a1aa40a88649013e19ac126852702960dac1b3836f0d8e1b24362849108e61ab4072820102aa0a9c08980ca813b021c04180e7021605440a686490832027c335824d077e149c223814b02820b3406a836b06ce1b1c364848d0a5e0364279809c81b3039c0a681510c9205043358419021603541b586c7091a14bc24882850406032c28581230c6a1f2c06c410b829a0fcc1f8852f091a1b1a06ac203015b02b421f85410141032e0a8814d0c92050421c836b0d8e124424682850a5e1a2431d850a80d7027c04380830cd609341df845502a2052c0a6844f0ca21a541fa80cb02aa0454089836b06e21c0c385849108ca0a0c028881700d60fdc1a486770e0d032e0a580d50dd6027c0418087088e0b3406586730a3d032e335814b02a21944101814d0d2a0fd412683bf0a4e0504169844f106a18ec21f83d90195035e23186b481ab052c0a88651010e053422c82db01aa20f410081fd08ca1bcc248870306d6045406b84b1098d0356041814b029a1a541fa81510ca2027c043866b049a0efc293814101aa055420b810b0e02043c089811506d60dc41b387030e161c14248848d0b1a119429786f30506142c152885a822b021c041814b029a055408984170d2a0fd404f866b077e149c0a082d3089e179431c80ca82270b4c227850f1059043e0a581510ca2050422f84730225042e1b7810a81ab020c0a5814d0d2a0fd40a88651013e021c335824d077e149c0a080d5021e117c06b81138a121c2a06bc447059a035a087c14b029a1a540a886510282116416d810f0e16131c339810a821f05041b8810b906a10fa06ac14b010e020c335809f088e0b3421b84150e0a0354072870b0a3e052c0a6869502a2194412683bf093e198441a860c81cb116416d84af098d03560a58437088e0b3422f80d509821c2c06bc4c30a3d03560a583d9029a1a541fa82d3089e180c67680cb8266143c297409f810e020c04f80e90296039c429870c813f020c043845505ae05440a680cb09da027c06b866b0c920354072837106de1b3c23786c481cb05440a686490d52080c07280a081ab05440a686490d52080c124814b0d2a0b5c22a84ed08be05041698121024e042c36785290d6a0694305860d1a26188406a817f0152054c11482390d71042e0a8814f09f103960a8814d0c921aa410182d708aa13b422f814f0a9e182c26084f90d9d035e16b84550106) (ReplayFast.packedGroup 6 0xc020d7c2ad055206ba10dc385043506e60dc818b02c1084e1098160823b13142d440c5872a186464640bf817e0314206811c8a5b27a451783e11481077e0f381de8a5314a429683dd07be308a296cc2d07c2306a294cb5516a20f6c5a74399873212e2293c52716662cb41ed8b2a8a4f33041f083df174d1496025827103c206ba208c41117ce2cec1f08bd6882310441ef83db167110462088b3e8357012c0d5427784ee027a291c5bf0a4214e2123c047048e03ea28cc403179a2f441ca8a868807100c3ee8a8888070e6c1c98be284ef0f9c2018632848b09dc122859a834f09cc02381a68a2b011c001421b8436029a115c499092a0a5c115450d88020f04210845a86430cd419044fd87b6121c27e4509940a006456e42078bee32ec103450785ee0bd41e0866489f3074c0eb8be0857b0e4415e441d839e193a046c41d011912be18e84ae89af149426b40f3891203ca0dec013037910ee244843a80c3002c03044a3808e128a27ac2b303ed10b60ea8a428237029401c865506be0254636842d0235077e0ef82e0878b1da40c98315031210a423e83c5076104360f1810d008603da05cc03d017113ce00481628543007415044ef803628da276c01b140506de02281b689d30d3422f40ff890a03fa26ac393028d132e1e8865c8993291c2418a36898311bc315865d010b1014042446f838a11ba25ec3df194d12d619a8c7a89670f9c06544b1975e12045d444af883e121c5ba4493875a124a251c1c304de06b21fbc48707ed1276215851a892708f41c6449187ba175c2e3873087ff0ffc578848115e904962898124891f17c43e4448d8916121c57a447f890e139223cc01b142d11c61cd874488df0d1c24d446d890e02c2233c0191405119624085b888c70ff43e043bb89020eea162c3d106620b12230c8af1931117e1c9832b065e0cc41e88c9f0f910e361ed84df05460e32146c1c1051911362228c0f09023022222c489090a313221ec43917f6121c60744398912122c61f4437824203c221acc0509022ffa219c969090e25ca211c9f1090227aa20fc48309022d821fbc3db07ee20a220dcc7f089909961c88264875f17641d740b187b6111405844198036270a20bc01b1395105624383db194d087e1ef821e854f121c1ed82a688230f745ee43ff890a122458e43fd87fa121c2408b0687fb2c342418b1c87f716a40b243f987b60fde1a6878e87eb0e4c22b43f3803a2bba1c5c01916190bb61768aee85d30e4c1c582e905d50fbe135859c87db0d6c18040c3818621121f5ca1100322ba21ecc01915cd0efe00e8aec858b0bf4180830307560b121dec01915a90ba61e882e88777322c2fa84de874f280400c8ad8846f006456641bd837a08da1d2ca0d00322b9212cc5f904b10e8600c89f0872f079407b4379872620a21bac01b13a906fe0df816486e30e4422b436f803627e21b6c3e106410a4600d8a2e84b30a444098185016a05cc0b18209055a0962127c35f0ed1009e127802686d7006c4184367828a0d4e505801915c5051600d8144869f2b4c00e8b8286930074581433f95a600644fd433b8032280219cc01d17150c1600e8ada85db006450b42e98662032a16ac3ab0ee50b161c682c3993a0b9a160c01b13bd094e19a8252857f120c27242bd87362a4215dc1d718ad0ae613c845c856f0c141cb82e8856b00644f642af89060d4463a42a7864632ec3e442a5890611720f5c3df192900ae32a835f03d61a3c394802b0ab10a8e2ea861a854300644f9429f8036271a0dbc0e7036d0a761ad80e70eb10a562eb85b104c908061c9820105290a6600c89f884030c0c10041b78ec60d6c0db4295872604f20edc59503b5045e1c8811684a7094c646420b8736082a123c295035900d6017824700690a0e1c98282850f0e4c1c8894c850b1b8c40d428387222a4a13fc01915f1087e1c8821e84fb00c4017830302ee1f52129c25305d504ee1cd8c8682370acc09d4075847e05d2038c07100ea104408d427b8af209e62d78c7f0c120b9a134c5af0baa09963d982e884c70cbc195842108060f9a0a4c149146e122450a425d829a05440384259849e0b8212bc4890bd509361ee8154849712142724249807e1e2a099c18902e504ae0958132848700f43c5413f856604fa114c14f029a02fa10fc5b705d10876130862a8417322463785e302b20ba423384d2840f0f741904205807e16ca101c26b18b108060d282fe83ff08240fb41fd89160c8a0fcc505093907be1ac830082ff11742d781a502fd06de3a3832e836b0c0c09e41a5875618020c0c18113e5064e18a82fe830300744e7417f90ca0ba20bec01d159105761d38449074905563c483208293121c2458a1e828f0f6c2438c94828b00744eb414386b2050617e83010656092c197413393860e6c51e412f869a225a095c3910726271a093cc95190e0f440934129803a2072093c331065900a62408028824b12241fc41198076046203bc03d00ed048e185833e81ef03dc0ba40a186e6028208ac3410845044e3188174821f07740c04079801a01e2086c0430b81042e02185ba8213079425d40eb84e60e82074c2af0de101be14a806e81cf01143e140e5856a10ca06cc0470bf9035e1e2879a81ab0de405340cb80960cb2056c34101c5028e261847881430dd417a409f87da))))) (q (q (q (ReplayFast.packedGroup 6 0x24003801905ce10343ff88190b56041c2a2855f00b606cc413817b04c2326407683d101a60324353866f05f619b201ac02f00a600ec1a380e700a20cc416d814f006a05dc035801905ce007440c85b1104a15ec2fc840d00db05a441d406b829e0b6c029803b068e039c01a817700a20cc401782d3003a006417388250b6217e42bd882102b2089c05f406580a60204017405580121f4a029c459089e00ec1a580510ab200f41cf4051807601544048051105600e403f80530aad015622784590076013c03f834a80a709f4036403b80ca01ac029805500e601ec0178151029600ea03dc03d0ab101ce0a8814d00f6201a029c05500e607c4035802f02a2052c029810b0156007444040ab80aa01cc0f8806b00a605440a5810b017a02ac223844f07d200bc0a7801d11ae23042088487040e033c34040ab80d6015403981f100a605440a5810b015600ba05ec02f066a02aa029c02f00a60cd41f24053805e0f94223844f07d200bc0a5814f00a6014440f83e10e2a0324340405380a600ba039c05500ca036428e80c280ab0194060802f0296053403980d9009203f41e88119017a015208cc8ef11c200bc47287c711d501ce0738072817b01143a1407380ca00bc02a8447089e12ca035c06511b600bc0a8814b0772042c2a4406580d606540608151029601940f888f300a201cc4154065805e0194035c06b032a01b4169844f023101ae01780190182039c03581cd017a067c2c1852106b221041a688370a7220fa0e6c447089e0676195832900920f9a05ec02f0912014a035c19505a60b3405e806b04ea012419540bd86b202f208cc50f093502f60738119088e0b3428f819d03ae07544208825107e144c2fc804f032a05440a682d305b6073441080bd03661d420cec051106d0466060805102321ffc0ca81510296039c0f8880b00e70104039809501260f441a681cf190104660ca8447089e0464164855882530cd435940c380aa00ba060c26100d5020600c80e7103d01ae03584470296053422783e701020f8a055c01d117500ee00e8805021600ea04cc4870bfd01fe017806581ce006441540558032209a029c0191081014600c802e807700643ff402f90ee014c017880100aa00ec01e81c504b900ee017880100a60154028803f0075015616b82d3001a1e4a028c151029a019412e834310d500be017881d00a204b402a886d00a200bc40e8053044e219c03f85bd10c101fe2458151029606cc0ad85790aee31fc632819d010e09840e7806b09ce026202ac02f01ce2072028c02f103a039c4228053009e089c22a8151029a1164227886d0a9e21ac1d4834b07360cd4129865f0dae217c02880d900da1d3a017c055000e030402a8053071e001c1138151029e0184435802f006205dc18184f10a99015602982d705a608e42fc812880a708a442280c308aa113c2a783a90aaa014c40e814b025201fc2a5860680a7030c2a7845508b2113c2ae804f045221141d4805300aa039c1a54055829a053c3be86d7015619fa029c54f10d6030c2ae8229108a115422783a90aaa0534198833500a6015443686bb0d5e0114116832d065621841e8835d038221cc4338485097e21ba114c0070451030e2a7886b029a053c1c7839b01851576400854f10d600e42acc00500c9155e002825c8aab05440a6814f0cae192c05586448a9f05440a7806086870d0c036454d8c0e04a22a5c22d0df1152600e88b68a8332240b4453d87260e221fcc3930c0101ce0a5814d07f101960a8814d04ba0194039453b8366321203dc06d00f5020602480fa80db01b42fc80808a3b111c0a5814d089e07c41f183f9808203f21f2c019105d0dae1a881d70261021e245819a810307c403685bd01020dac020852f105e2064420814910620f9441d4081810201b4166807d010e006c45d88b31196122c16685bd05a60b6c16b884b088e147446b88c111a212ec1f2c39507f10dae223814b029a113c1f180fc810302041b5804103e30b341698447089e0f9413a806a810304a416d82cd093e07c40a8814b01260202297c455088e22aa13bc4850ed500ee01d827688bf20ec1cd8818881b208400c8860877320ac00c886a84ef111c22783e9023101b616d82d3073e073202cc0590772012c13b806d00d606840a8814b01260dae0408129803604a2036c0590772012c001805907720c9413b82d705a60b6c166800706d6012c3e2804b08be01b213bc059077209dc192806b0342187a13bc04b065e0364223827687730164171827d88b2113c1dc41298032218a040c81d003a209202cc065089e1164171834b066209f422a844f05c60ea416d82d3039a17e40d8814b059a1034297830305ce16ac2a280e7010e14ec1cd8129100a209402c807f01021bd2094c0e7003604a229dc8d1003620ea297c009098b05440a78030881b17e416b82d305b60b341b5c84b0036039c40c427d85b60b4c2de81cc80cb072c032411980d61154223814b05a61164166811880db0dac460406580da0194198834704f901961718459089e0c74032439f88aa111c0a582d308b2113c16683e300d6046608c827484fb06c44518151029e09f21cec39d073e116a1d1c40907450ec621483b08427005c0c58213006d0e1619a8c72859300ec01f83e8855b0b24163823885270a4c28742a98862) (ReplayFast.packedGroup 6 0x2b0216bc17102e6073c11d81310e5e0eea161c00d18d1086e1c884571581063e0bb817102e6073c11d82de826704cc11d83bb011f0eac0c9405d96b612145a140338012063c3b4805d08f600cc047821a852f026c3b287e0836b06d459c427d879a2f2a131c42f0a35091e00d8a1e83df007456141b5803a2b020a5c1b505f9034e65d8736813b126424a829701390306083814a8023004429f40ab84d610ec65e843680d70eb411683950a561e1a01fc2f7045e0304055806b007e0d6416b81ef07560bf418180d304720ca41988019143e278c161877281a70d6401f80ab03de0bf418183ab00d62af457a83df0ece2bca055c359018202ac166832303de098c069831104f902ae035824715d60b5c1ec406b807e0d6416b806b01560cbc02481ef07560c8c193832b05ce0bb2195c01914590c9e58082e7157d0c8e1ac8341065102ae1e8806b007e0d6416b80c103de0eac3ef80ab05db2afc00c89e4815702ac5168019160101ae03580c180920302035c2d700d60bb418dc3a115910bb61ac81ef05da08e419442b5856a2b1a176c35905fa0cc424484a485cf0f7c055406b86b201ac19481ef047310843f840ab891209ac3b985710ba2144463284bb039e10ea035c34506b201ac17e83c303dd01ae198803f06b20b5c17e81ef06060dec1d5806b0156073c17385ab0b5a31942e9843b0c2e08e400c8a4a847310ec590403f85da00fc193414180322b4a01fc35906460cbc17e832906060cc4024803f04720b5c18682e70b563194195836706362dac0a08b2c86370064520831b01e50d9e58b8ad3028312240a0432b926e00644af42ed86b20c8c35382d705d90c9e16b8366864707bc21083590fe108e6191835904720ca40f78421033a10040288af8847308e4191c2d7064e0d04191432786b20b5c319832b065201241e881ef08420674200805116a2288c6168bf30242122413580f10ac2158c2c38326867b0d1419e806a87b3006450943a38036288a17bc001018109d61258255836615ec29b86e481af035c12a827505fd094e129875709b90bd617b83a305e905860048160879f09c403243cd97aa0f6c5e643c1803624da1dcc01d12bd0ec630b82a30c090ebe00e895a875300744b0439f84ca1f3a158c57d05620c021cec26508b90a0626984d10502142a128c6d504a10e6619a848b04f609e40bb858902e2073c128427b89160cd413d881a872f0e4c1bac3dd19410aae1d684aa83bf0aac0ef41cd86a2075c64041a3847e0192072c0e501f6040c20381cc80d3068c03442a9803a0dd212dc3d9141d04e623a82a90271068e12d81a28707006457640a1885202841b04381803a2baa1b9c4890916308a1aec3dd055d0d2e00e8abe868708b407f43278c5a056a192c019140d0936198824c86470064511431b926e06cc4fd40e780161e5c18880a101ce0bf218cc48710a90c5e243874085b7002c16d42598016096201dc04500750c3e0ee8398837300240dc430d80120962185c1dd0a610bee125853704ed0bce3af8170842f0024117420d89162f720f9c1f3041a14d40fb40ab885210ac25d4031815600c206dc1b301b502ae03583c7014e085c05542f1875e1682170c01916290b6e18c86c3079600c216bc045018109962d785d504c90b4e1ef84610791052e079826b0295045602580cf859a203c08a80cf00a108a601f878c81b33194079407f86ae0d5400a80d9045201fc17c410589f612b2063c54318de016c1758105018d053e00e89d2829b053c0a68c0a859b0d543c0406380c61d12165c2ff07620bf2164c431012204fa017c487005d0af600c8af6851f0064577421189060842142c04509b109f600082f3064e0bf2067c401019d09d61e684ea81cf10a4073426f801603f60c9831b01c61da41e08409085203f403540a181421e0212fc5d10b0a1b9a12ec74b0efe0c3c214822884a7138c62942518366021a123c35900f508e61a08af88453005417a82f706e6036210ac487182d081e03184d283e30864128806483bf0a3c03241cd884a0f8a0e4c21908e60e020e3c3cf04be13aa0cfca0b09f22f0a064c0470191061e26184b682b7140c0cf8511039e12ea0aac48b194d05464118b9d17660e6c53d414f857a2fcc1ca8a8c829b0a0c5fa414b8b12158c0774143803a29820a0c5b10af616ac63281b30509048e0d9815a823309bc123411389020d44291832281fb0dcc18b82f480bb001402a818f00ba00ce18a8032805f0f6c63a4027805e009a07bc02f03bd039e017850681b300bc1ce40d3805e1432067c02f039103260178396817300bc05c40c3805e0502060c02f028502f601781c6815700bc1c14081805e061a03fc02f024501ee017875880e700bc089406d805e03da035c02f08b5019601782e080b30e440aa40538c3617ec2718053094211ac2348177060605cc17f823b07561812029c4e30c3617ec2b384db075608ec17f81730606114a028c02f06820be41788001061e0c3418581150286203c22d8405092a126c10a838080770d6c2a84035890e0f6c165402f8a9e014c01d814b029a00bc02480fd064a14ba017c0350606131401a8303005e05440a780370012001c0bb80190076014c073805106622064410806d0af216bc22f82ea806b0144017806500a600ec1a380e700b20cc40a6814f006a)) (q (ReplayFast.packedGroup 6 0x18428f812717322e5c5938acd07be0b62093c53f00c2147c093833b05bf2b6c4e78abb15b209ac0eb83df0249049e008803080c314fc03080490a3e0b7c093833b8a920cea093ca51159e0e4c093454982a2115a29fc53f0a8706dc5d78b8f175a018c293826b0f8e2b4229fc095171e1ddc29f42a38546137a04accd906b60bf4010c02101290bce10481f70eb60ab466f41e383c6193a10cc2f304321d8229fcb9b073e2eaa29eca79091e2e6a29ac01b137914be1008b9a8a57142c56584571711142e539839316fd0de62858ba2860f0e4c4de42d1959e2b4c29e8a5084470d6c1bc41f38cba07141a3822303e601da163c3db060e1d2464a428b80960b1c16881f7051507f628983e103f9148e4f98c6b12e907f613581fc8a4309cc315451f8a3e2eec2428b988a3f12242408b92810b021424d41d583aa11da28ec0d1075a2b7a16ec251133d03c61ed851305ba1cbc0fe408d811a03c207ec00101f9146e0238c9a8147122c051403180160c443cb803105f91446424806288a316141904429808e3382018c42905961144018450f866a122c22e840b0b5e0d34308872c89bb0f6c26e450d83660bea285c39315011126223894309aa260201ac3db066a31c43ab8034878f09444ce411387b6044a128c4e50aea14dc128409580820c0404a8137826e1fc2018c3c7089200c2283c01b142912862508a088a0730042448c4681d300645814025803a0ff200fc0bb102a18a400f802501d20bfa27dc1d3087513e613289da89e3121c2418c4c809b1dec0b281c1009913ae00c8b1688eb11d44fb44e78aca124226ec3351941136e22389ac89b30f841358c9889a705e4617420d89120832258c01d091a2bb224ec01d161906fe00781be88ab11542584407880e2f642408bdc84c71274131830088bf117c5fe44c588b22e3a10ac2151801062e289862e82c3062c0b044c389160dfa25bc3ab0c1e04c2257c335061112b61358c54894b319c6458561011203c221ac00901e90dfe1bf8435090a311215dc26b0575128600c8ae08933160421b4495807e2bb223dc07300f6073c1a681308303060400d81e888eb006c5bf4473803a2772235c01d160111a624488b486ff122421a429980362882030c29915a1017e18880e300c2000c1bf805f10f51186245848717f1117e2438c1088b7122c24184871829116624584871731114e18e845288ab120c2438bba88a7121c264444f87c20aba223c335057110de0ba8171047605dc129443395ae2bcc12a89608863122c2438bc8885f018c1f085b504d6063e1a6815a805317bc2e784e30a2600a40c783ab10ca1f82212c243127d107e0078cce881b0d342da4409866a0db2019c0090066000a105c22d04150db6243836c82b712240ad41098afe0ac408440b3845a0e6c0594407890e120c5f543ef87c20fba192c32515bd1006501801915b50fa60eb811286bf27cc0f4c0191595025e05d835f0e4a010c0f48021012d0f9e635894e87cb31ac4d543e3954a0b0c4d1417d82fa32521ecc01d14b90f360bc857487871f0403143a1808233821c7cc6b13450dee63589a486cf0074584436198d6264a1accc6b12910d2e00e8958868b007457c432b8af614dc31f431b866a328a081c76f02050be622482ca849b038c3c2838f0499031611680c485db0e4c1c88aa685bf012465542b5803626ea140c03f13f909e60b48a3c848b006c0a741db81b62ac20bec38f02f907660ec8112836b076c122418989c60a02085c1b502ad035e17e82cb085211441b040a386221e5c17e83ab069a0caa031c0e704f2042c02e806308da2d52031c3450216028c02e80d7021a018c5bd89ef16ee121c1ed82af00b22dcc19a854712e1018e086805d00c6105415a406380ba2dbc5bc839100c612bc2a38433066a0aac564406380c6321c11683350695035e0c4831b01ae11742d785d505da0c0c04d82de83df0d44017418981ae00ac0f783db03122d2c5b987cf057e175412a87c912e20b0c537418980fa0be45a384e504aa062217cc3db099a0b6418c85d5066a1f2417c41ef80fa035c5a68b75057e09540f7432787b60b6216fcb49158e139412a8019064e25ba13cc10b16520174599852705bd042e051805d068a2da45968b6b1586042c5a2810d003227a2085cb5116c6121c23f857b158617b430a852108ba095413c896b066200644f4802b16ca144c0c78358820b121c27285370bda14840eb82bb055e0d44082401f8216010c00f881486b3156c18f434b94e202bc4b94345878a028a0acc24b18ce15ec1308159044e08920fec4870b8a07f2197c23b07750cae300890306620e3c3ed41ef83de27c217cca4f12a60b0c4e642df85be2cba0f7cc6b12e505f664182f88147039c05181ef00ba05f42368b3e865300bc1a687bf01a105f60f7805d02fa121c2f58c6f1916174c176830301360f6c22e8c7f064225bc00d832798d627b2176c2ed05fd0c8e19a827885ef064c176c3ab01a10b9e017834d0ed10b7e2438ca683df07bc59d421b866a321a0dac1b103510626635896c81af121c2458b4c81470d2c59b405d81ce2d3c02e8b5d04762d7c5ab80d701462d641d883ad1581028e0da81890436028c5ad421b883e086a02ec1b502ea0b7c10d81b50056078c02e421b81ce2d3c5af8b5d04362d5a16fc9e70032) (q (ReplayFast.packedGroup 6 0x7c01580cd08aa026403187c1013200ac06680e481e32bb416c8c0281cb150c5d440cd8042001c68740a1865e0282060c01502f902661d0802080fb2c3457a839912c501ae2788c3f090230e2034c023180a269c13a8c448047116c1bf4021821a00ac010844d004629ec54881b7154209441ac4023805606dc010844d00462fec0738361088e2fca011c02b036e00840118c4d176230e4034806307c201f41f24069836e30e43bb8c2707320f92011c02b036e008422680050046018c04f826300d201ac1f0807d013202ae1f0826b0a2607f4092834d094e073c17e87e7039205c2035c06901ce30b41cc8c6b136101a60db8c6b04ea2682011c0230eee01a40358c2b0732026663589ae80d7144c12582d70142322c2bd8177047617840ab83bb03620eac18082ff069a072420581310662065c0fc84fe80d331ac011806784a226c2011c1b7187e30f412582d70af605dc0b48c3a804300ac0db802100c6008c03380c3151d019e26187c115522a9455583df04be2962011c1b70042018c01580c10046030c1bf8c0507be12fc600402380c600ac26187c100460f7c135807d00ce0dec12f838e80cf2c2c2ce8b068047312458683f501ce308a010c1b7018200ac0108023152a2a3c54b8a5508b60c9a011ccd9036e130c011806907b6019c3bb80ab07ce0e6454e406787b6336452f8a6305ae16740178251014205bc130834d1282019c09b830080d301a454f839918d62542034cc7904a22542011caa914b20eb43bb8a9906d22a9a010c02b0042008c22d806907b601ac3bb82d909aa2fda035c4d50eee2baa034c45b18322bd41fa877717f1008e0db837f15da300c1fa877717e100860db80c10056130c015806b19b203940788777004600841d583ad060230c41a682a680430f6c010402380d61ddc0118c6b09aa0f1a011c3db04c606dc1d6851300460e3404c8069019a0d3411c868681e31ddc1ed84d5097e2bf2072c02b00d61ddc07280f1186e31ac1cc89b681e30fd463582dc81cb09444b18c7904022c02035c1b701ca039c1e28c6b00d6307c1fa8c4280d701ac04ac275134901ae04a83f500d63082072cb0701ca257463c820115ed03961a18b088187116c3e040c18056001428f8b93177629f40db8ba907b60304031826b0922159464c8c6b12f503061ed802b1772336456a80ab875a008604c802101a1008e1ed80410a260eb43e3838d019a098411d80e502e61a0c0118002814305d40b981cf02ee056204acc1d07ea2a8a03ec1b30181001603e834f00fa0014086833e80fb127c04a80ab00fa03c403e849f014101f624f807d015602541b7407d8156127c04a80c30156127c04a807d0582127c08c80ab012a13b41ef81670036325418384748233045400240c3890213b2055c49f012a01f400280ab0906030c08c82430891046618e8063090627dc1a8872b159e0eb45d140c3893e02ac050c31d012a0c44005879701420bf2002c49f000902ae04a807d000a02ac06184550a4e14f2061c40102320d7c1ef804b00e6030c0e7834d0242006423d8a008243294456c8acf0a72165c3e441198096299c5928b29157601cc0618393039e0d3459888590b2e14e2055c09500fa0014055811900c6027c29389f9175a098c2898ad1027204843904119822a0012055c115175d025603e8005053a11540318527012a1f0429e4095812a01f4002829d00c61154126829d00c62ebc5688bad047a0eb41518772812b01f4002829d0a4e11540868a73097e2e1a03ec0050156059c04a811902a20dbc27683db00fa049a0c0c1310e4604f20a8c2730fa20bcc07c4119812a0014055829d08aa04641828151028d049e4de81d9150102ae002804704e602540938b8b14e62dfc2408181170203e45c481cf015506065bf850b07b61cdc31585d108a225d2093c1e30802120408981190902090c093897f088e2e8a093c3db09020b640f789ce823314bc53c411380e614943e8807b03ba009c1648cdf0232068a04ac00500c3011c655400580c22e44002833f036e2ed45d38bb707de2cb2002c061067e01840738b9d1722336404a8ba7000a143c4bc40f18a6a01f6276801b09aa27da030c06100fa0602055c4e9026101f6030851f015603c418e852700fa29d425f8b9480fb0c74293806300fa044c19c826b0922159429b820314e63264291411395b612445658537040503c605580610a3e03c453a8b99171e2c9c1ef803b091e2e32078c0f1022600740f54113822600ec5c084ad00c503c609380f115a106961c981a483d72e2c28581eb1649049e01d8ad0822700ec5d740ab822601f4030851f01561ddc19c83db003a142c5bf87370a4632ec19040ab82262b6c3bb80aa8227018428f8113003a049a0d2c1a507d9049e3bb852a82272b443bb80f186b60fb417e83ab06060b42030c061024e03c45cc89f5172e2b341a883ad013103c61d38113075a0c5c078838d04c208ec1128175055a21c218bc4670227273c56d81d70225049e030831d0a3e049c1e1425f84d61f1a093c0610a3e098c66c8777024e0cec5de837907b61cdc18b802184be0d34010433b875a0cec1ed851301320e341a680cd06021fc403484210d0d0cee1d68a8307f22e92093cadb0157294426a8ace80c314fc030812713f22ebc5c780630a4e075c0558ad0824f) (ReplayFast.packedGroup 6 0x1d40648a170732212449b407580a6009c51f8073147629040188a2f090e018c2968075069a042418087fb142e10ac1358187147a126451c407598ea28ba039c02700a600c45178a41090e00442668323126e21245178a41090e17bc39d806307de062c10e8a16804f014c17080270062014c00c8b0300e600440188053162e10f45778b1307320f145878437093217bc15c85eb039e09ac63283310416021c03181b100f101ce02988570afe2c5c58981770476121c12983c5161d009e018805300322c0c0138aef00e60dac588407380a62c5a013c02700620254029c03100a601cc4ea807d091601d203ec07300a601f407889d080fb00c402980cf00e6275403ac0b113b901ce03980110062014c0ca814900ea0e643e0806300fa1054424893e80fb212449d4075946a0dc4519407380e6014c018801100ea01f406b8a1d149a00d42a3893c81af0044018805300e601d403e809b064e287a04dc3ad00fa0324031872b069a042203ec149090e03242a38063127e0f7418d8a4a80eb01cc02980110062033c03a8a1d149a00d4121893c80eb00c402980cf075a01cc029801105b20da41ed8a4a80e7014c0088031142a28d41d68a3700e6079406488570afe01d4031817704820ac43b9830f0b9a0194644826d021501ce1d680cf06d228ca029c01100a601cc00c8b23082a2c7a039c053006200645854053802200c4029801900fa026c05080d7082a01ca06bc39910922582050c48b0785026e03e80110062006404d8b0904ca15e40508849059e2572050cb0d14b2145c234895c813701f4018801900c62c2458683c5091209ac24c8b0480fb0044029801900fa2bcc20a8af480fb00c4029838280e7212403e4053832a03c40298019002200c45788aed090611743e0832300c621244ac4053803200c4029802708c6018a029c0110062009c03183fd161a12f45844031807e014c0188a3f0062014c51d8073142e1214520824b05ae15ec12a8177126e081413c89c280e728ec039807b039e0d3451f81311481014e00c805300622c52029c01900622c4400c809b03ae00c42228053162d026e00c8031162200c400c809b00622bba04dc47b162d014e25b80a0806300fc01840498c9e03ac16486a6806300c4008804900a62874522839f1491014e526811300f627bc1ab83df01fa2922024c0110092014c4ec84f90f9d014e0ca80cd075a014c523860108d20e4c49c82051389014e1d6824b08ae0da412a812b040a24ea024c011009227644ee847b13a101261d68049148e2864089807b13d60d5c1ef8a431946035c3b34049875a01240668369143501261d6807b08f60d5c52583910556035c1c44031802200640188b1b163e09942668b228063004400c803100922c6458e805189120e72024c195090a075c12587cf04aa16bc2ea804901360c0c17f83ab01420b942658962809310cc0838b208063004400c805300620e4407480510b5e175404d82eb06060cc417f83ab05ca0f440658abd00920cb2074cac502262bc2028c4cd1592044c57a403180a200c423d8af280a70044074839104ca0a542a9805315e201ec1ab8b1d07be03f610f8ca301af0c0c19882f901ad014e266805301fa0f1460840fd845e13041e28007136601a455a40e996322bcc23d8b2081af044c25940519826044c5b84031982e044c5bc401180a200440148a23145a00fc2368a20805307d4018401180a200440148a27145a04cc5154029945a289c2408a250bd617b42ef8615145600a4514401180620c443cb801101ad014602880fd020a09fc074828f09d600fc21e803f003211fc2f782510a6e161439d895f0c4e10ba074c03f01d10416082846d020a03f4028803f057a006424a803f0232018c31380308233122413583df0949041607e8051007e041408c8bf908c209443e08511133d046601f801915ea12343e0825100c6189c4b14105807e0e2a07ec05101e3079442b857f04820ac425c81f104da070c0d4405180a203c4073801915d62c0457b810515f503c602880e701e230b46138c1b18560b5c15f8351055e05dc2bd81310a52055c0e781b1034d03c600c8afb160207bc57b409580c600645818b11089e2c5a013c273008e128c32781ad061607840138065047e337a028c051012a03c400c8aff15d603f40d98afb03ae2c044ad8107825e04c207ec2fb15f503c600c80f080a3014407e801916022bec57f81d7026214341a6889712b503f6028801915d603c657f8b0108f62bea072c459098a12245d740cf88a613242408a30819b033450c8489148d03362428481143d01e64af807914b5030e18e848b042902ce0d882fa815702bc49d405184320d04115805080a7014c22e4099800a29f204ac0fd019d01ae1f0809480d3041c0594067800a2ec2015c005173d00860028bba803f008404c8069058600ac06680e5003e01ac0318067181e30245fd8993181a302c1848c8b0bda0cd42fa85e917e600a412e8c0680cf098c035809f00ce09ac0618251135602ac4d740c380d6030a033c06b00ce30fa072c09900d20334031809f00562edc5d88ba7021a098c5da80ab1721030e29d89a0812b10340ad406981320084161802b019a018c072810d004601a43e083df021a0b0c05480f104d6030c04a8c428187167445a83e280d3030c03440e58132)))) (q (q (ReplayFast.packedGroup 6 0x1b60d9832a80cb0a1c3f7405187b601c2027c00f003a2b4a018c441084e047c018400f801e070400481b9020a01540b282330b5202f4063827103ce099a019c2730e7900c613980470201003e04a800f006200cc02780ad029a002406180091a1e325400d8435143e0f7c4f1404f806600c42268c0b012a2a4400780ad17e604ec198876308f100ce01f800e806300c4114800e8063003c04a8009007e03d401880dd1a1e105c04a85ef003631944e28203137500c600780410182003c0198041001203d404a8031091200fc00d85ef18ca0804513820313c901060048d0e80730e440a54033810e003c00480f5003a00fc58884ad158500c600482cd062200ec3c282f505b60f2c10980a6801f00c40278033001e31a42834033807200c40278c0117f602545478393180a2644004803317fa000c1ce82651806184c271801b09a2285427b804105a60172027c051001e013c018809501ce05340a38c69048d01460738031012a013c0a680390136121c1ed87370ba216141908ca71329013e01883f28073035c018c0510062003c0468c69009e02541768039192a006c51b83df10920172028c04f0062023407380bf1842025454c84bf109214a2027c031001e023404a804f18d2014414f8051001e31a404a80fd082d01461c9800f18d2051c060404f806202340738051012a2a7c1ed848b009e02540a985ef063200bc632873b06c62124535826b01d210ea028c051003a2bf2028c06d08d500c60188051188e01e4046809500ca0bb4004801b1466325466c807187be0172028c08d012a00c403282ed00a2269c03880231892006c0a486550e4a00cc1d5830318820ec40b6829680e324344878369194e321c645813d003a104c1f883370be60ecc17885a3006633b40c48c4080cb023401880e7012a2a6461080bf0012006c25f8a2119b214a2018c08d012a122c018806500e202540a140718722086c0a3895080cb135424580d30726086c4da4031811a039c01880950916002400d89c119b21f0453540318062266c61a848b0012006c5148cd916a6139c26c4031891600c400484bf003614a466c8a2c8073003c04a80230ef6072c08e82330462019400d8149007202940f68070811b041c0078439012a023455785ef18ca024c4248a6c812713ec63489c2811b039c083808d001e31a4148408d821210e4019884908ba139404985630b5e31fc29b8c4f122a312c5b3836d0b6a10ec1f0826b056e0074199808c81270e6c6458c870be60cc4049877b0396006c113831f08e228fa084cc1b185a10e42f7884916a212b40358c26820f10e407381071876136c614410781ce10e40838c1b187e0254550839b027a0c0c004829119b21c9402e84ad1871041e0738439012a041c0848949155e0cd41848a6d0012336420c41098736002409e8c8706060cd400d89b1126e3364392896b095a26aa083c09513322a6c61685ef0abe13645a8800900363364511410584621bba049c1cb00360c7c51c4071812604d403840f18916005c163406b84d631942c2873b00d503a60e880e901e503ae19a8487027502f603280bd02c103a666185008187343c06140d3873605fa050c3350726034c05040dd8912121455b40d984ae0e6c11040bf88c20dcc5f84095812a00b611a83b7002606fc0de8163017e037401682ca819f16a4063c4c706fa112c14986e0812b025406380131a1e0322063c0c7002602546878144818f004c04a803f1a1e030c04a839d0026343c01f80b701d2033c00d8a4b08ee27b204ac095046a1dea04ac0d901d6025407880c7077103c61a4809581d6036404a80f1020a03f41d44105803a258a07ec3db02a903c6075809501b2031e009823502ca06c419a848b046a004c063409581d60364009823502ca0d9c24e81b100260e44244809519b20aa2075c0d9002608d40b281b101d610f44c98bfb066a031a075c0d9077e0d2c19a809b090e0f6c02c80e9803a2bca06cc0e701ae0dcc0738013046a05940d8801b08d6053c00e8cd90bde036455f40d781ce0e02067c1d30859031e06385ea819b0f5c51140c981ce091201bc47d038e00da061c01b0199030600d847281430f6c359409b803a2bd204ac5ef18ca051c079805c810f007458b407d85aa1952026c0010099017e005805e80f3030c2814075821a0042039cb83003f007c008406d872a051a029c3db09121394645802f0a6e17840c740318912014a014c029139e00441504029803600440f44027890e0f6c06040118052004401389fb004e00440a0402780620044501802713ee273c500849f050201b44fc809b13e901b6008849f050227e42458326806301cc013801100da006456780c915a22124018406d80e6009c008801900da01cc00c801100ea0284568407580222b32036c1e515b62b44567806d090e00f401a895480e700fc013405387b612fa013c011004e27ec4fe8005005227dc03989f90906014c28b84471265014e241801100a501ce00889fd0022280403989f5090a27dc4e783ad06d227fa039c01108f6280a029c7c113bd009e014802700220ef44248011000a02dc670804700322b3c568803192aa143c56640278022050401380110779009e0138011046e006416f402780220014670804b00c600641ae8ad08023009c0298031145e004451f80731476) (ReplayFast.packedGroup 6 0x9ac2e185e1023900e602a804100210006000803880db00040364035800200d2095c0011909049e0008180824b000419141218002086a08fc00107090476000818a823700042234119800205f2089c001040d043e0008574821b0004190410b8002319a02cc00100b10426000841a820f00043e041018002329a07ec00118e503e600084be81ef000464340e980023252072c00118e90376000860081b7000463d40d78002240a069c0011915034600085ee819b000428040b38002066a02acbe301922f1c5f780cd093e03245e380b3001201540b083fb06fa131c1bb844b08860672066c0c507b60fa45f640c995ce02f40008be3019a2cf40648cd901a2002c01a8bd081a303342908b3c819b033457340cf800212d2066c0c9018a033c5e8824313160cd4066812d0179033e00080c9018a09345f140cd97a22f8c28c8374819306dc12d40c597ae03145ed40c785f60042062c00101ce0e745e540c380021392060c0930f0d02fe0008456817b006400e8010814f00041b8407f800217b2008c0a700fe02f400889bf14160e545048147142102f605680a7814e281a051c0010bd501fe3ef807f1412000450587c113c2146c0518a0481630e4c055c2690135029e0088001073a282a04dc00108b9024e00085f0802300040088a3d0162292a008ca33015a00045148a3d08ba00442d785d51436024c51982e9009633844e340938002004450d845d18fe292c5148a3d07b6135419080ab138d004600080110072283a008c30d0021021e0008ca4809b0004630403b830a13ca012c2230055008e02580f90a620f3a000c0010e6a008c0128487009e029c00087350126008c24383ea8047000439a80930046029c04d84a08047003c049809b0551000600084870076026c0118043055100f617683c8800300ec04d8023008613bc04d8023008e0004031803d0046010c520801b007500f601d8023008600f400d83dd127e292c18d80868077008c023803d014e026c01d8bdd131e2f9c2088bef0636039c5ea403b8046026c053848700861282000c023008e010c00080a70136003c0e0804d080e063405e803b04cd02f601181c10086011c04d804d0002063414482710179029e0118075014b070405a409b8046085c04d4081821e012c14681c1035605ec04080a503be060c067815e814b07042c586e0813700fc012c093014a02fc012801b1475009605380bf0136008c012804b012600a403a83df018201c449c8003000e27140628a428183006c05240a7817e029404980a6817f029400d80bf0902024c4ee40bf803a029204dc0a5004a024c01180750036108c05b809a814b02942408093004601d41d240a58046024c03a80a507d5029e00d8a46814b024c060409b808e193c1398033094618ac0dd84f50205025600e8a5e8127008c14e8023012e00960118075004a101a03bc005170900ee11980f68047008c03b801d007e0ffa011c023096201da011c48900ee00ec0278022807701dc24284890126006c01f8c330076291a049c489090a006c01f8445148e01141118ce101b901de03b8079861a007a03bc079041a00fc03b407980ee00fc2188bc080ef01dc5e28483178201e40568bbe80f32f0c5e28483178201e40038d0f0a1101e62848bc509062f041118a8480ef12142448bea80bb007c5be404f801e00fc060809700ba03940278b9880bb030404b8725007e0c44046805d00ee01e202ec0bf00ba2fe2046c43d0072303a03bc03f0182025c1278077003a02345864077982201dc01c4079803601e404b842480f3006c01f8079143e052401c4079807e01e44cb89a7091600e2046c01b02f209ec0468c17012e292a046c33502a600fc1c884ab063633f41d583dd045a195403189cb0852287a043c0e7145901de22f848b08be1224620403597b62fbc01a898a80e311bc1a3865d080a01dc05281f280db2a6429484bf184100e6027805d007201c400d8087049201b2043c01b001e01b4424806308ba09943e08a3280db139400e806d126101c60a2803998d6013c02e8071010e00fc0d2835b008a1da46708039129a0f340ed408789ca01b40bf839308ba1754007801d12ba1f04194806307422542038c04f09ca01b41dc405d819231ac027805d00e20ebc03880870016006c49f82c7015a24d2043c00b00763364188872504de021c0d983cd01b632145b6826b18a1021e00784e50a6e018c3e089a30406269a02ec04f010e212402e80e7185a309c0ea8b50810f01740738c2701b6266202ec05d00f2039c1d140799092046a02ec05d00f2021c0d980e70199021e4cc826f135101e61e683c080bb1c94127831113320f34612404f809e003c014805d00f201146708029007e069404c4079801e00a40228ce1007e003c014803b005501760078029008a00fc6708066809f003c014804f00f231ac0078087011a024c5d4800f00522ebc25683a100b9024e043800f088e1e42046c2e3000a208c4bd821b1751021e046800f01ce2e6c0438028811b003c002802b01462ea203cc04f001e00a4392830300f2023416182e3104604f2046c00f00521c94181808d03322eaa046c00f005219541d5845d088e17544c0897d07b60b9203cc04f001e00a4392807906222e6a043c7c10742018a03cc00f005219541d5845d0baa0344182407189ca)) (q (ReplayFast.packedGroup 6 0x13406280e500d2232446681b3014604ac0878c89053607ec0da812280d30d3402680c5009212a406980ff0ba6178401a80b9060213f41d584cf070d017e024804d00aa0314012808b01c9015606283db0171013601f81b3036e004406180190a6e09dc5724025809a0092024c055130e0124062800d178606cc01f8be1036e031a02ac04904920312024c04901ce2f32024c0350172046c061853701a2261c18e800d1786054c0248a8901920b0c031843b00d6067a024c00d1786095c637839b027208b4105861d02ee044c5ef830309c211f2020c77b12c900e60e682c3002100de01d8049006e00e45468a93082a2a5a01cc3810a2e00e44ca833500a900e628b8039003a0cd44ac403b80762a340348bbe8077012401b803b150a007c1418a9709ba251c0e580b48077145c01d801f0082260a01dc517046a015419a803b1305015618c8039182d01265f98bfb006e2a4428b811b132500de01b80550092039c0288bf317f62a445e18c0901a2161404685b508120d444c982c3142d0146073805f17e2301402881011801017e02a81070091015602a801f00de017c548406f80c201a40838a6880d3017c00f406197f62fc46008c03014e2bb202ac259003d00de0738036809304cc59a4037806e012402e8055018a017c5474055806e012402e806100aa041c5a0406195222f0c02fc235007501560838b4b1692029c55e404982a6007c0318055178500de0078063006e026c2ea80d10b0a017c024807d009d017e5f98bfb132610240464037801e018c01b801d15de012600d8107142900de1618a8f020e2a42012c1b30165008e005800d001e008c01480ad004a019a011c29d001a059c1458023035605ec13881f7041e02142078496804700340b3828b0092008c0dd81b1009600340b3807100f60d541ab80d5006e14cc04e80c3067a15ec18980df0f3e055a01bc315032200da024c1bb001a003c0b381a103ee1d6c1568224807b0ab40fb400b80be012455280611556002c5518aa9001a09bc54c80d30ba6003c3b4834d007a04c420e80628093002c00683d9001a01840248069036e0ad406985d3011e1dca034c00d003606dc4e54049801a01a43e8864f04e6012400e806f14c90126030800b157201241e8810100e901be10481cf001a012c0b38131069a18cc03780fb056606dc0fb4069812a0032030c05f1542003400d81b71385017e005805f00c2002c0344075953a09bc5594069801a01a41738ab309262972034c069156a09bc54f406980d2090c08d895080d303442c283db0422043403483e7139101a6068858507b6043406985d30e761194130862b05ee252a030c00b15620b9c55b405f955a09bc1218a9b02362522005c00d001e02640bc801d0036028c0688c890b0a055c0d8800d001e29944dc82430176002c4a08a5700660a74031840914b1003602f80a50019017e03a800c805b00b425d4059828e031200bca870a2e2612006c00d00d2031400b813500d203140ca80b900c202f402c83350a42037401a405980d2031400b83db00b200d2016c34d01c9005e00b802d0662038a016c0b9002e01a4062800b0a2a0c2459d401780d203140ca80bd002e00b419a8987015e04a40e28411013e14640ae8752805b01a406280170822036a00bc19500d202f4571827300320484008400d802e06540a9800d010200b45444017802e02ec3c2805f020a00b40704081815202040738069032a02f4097851901ed02060a9819501ce0032034c04b0276020401a8115179a021c59d84c1130e085c03980c30aa601a46708a88810f04ec040821700e606545f2803f015a042408e803301e2193c0dd808703ee089c3ad8cde813b027406540858196012c04281ac827704ec040c081003d04ee025813b0136028c63785d505d201dc008801919c2294a09dc195022a0422064c9870a2e2a2205cc3eb027602e40648be6827702b405cc0b917a9032600580c519b2041c59f40b997ce02ac5f383910069028600780c480ef0d6c14282c50ec5003608480a10f9a042405080b9018a02ec04b8077001a046c4ba40b9853a028601480b90142085c06240a1806a028406440b9817200a2084cbbf017a0a7419240bd95be2efc0628bcd017a025c13e8bcf02120a9209cc541014504de17780a2805700a404b802a826b041c0314133801e018a074c39301d104be06283350172261a094c1b106620c7c1a9411d97c204a459d829d17ce034439d80c5095e047410e8986825309cc090c29d018a046c315898681e306c401940dd930e2614064c415131d01060628335008102861c8812080ff2f0c1ca8bc301ba0eac0558797177d010601a8039872203da01ac03917d200d401f80c4806b2f8c18e80e717a200d44248107167900e65f180410072015608380c4807300e40568bd0807300e45c380c9178e01540628249131606cc0638055018a2f8c687800704462a2a02acbe3008203245e383dd054a0abc63f8011025231ac4c540418082212459e404193162fbc0648bc700722e1c0d98ae717da01fc07f812b0c2a089c130822517c608ec1d684de80732f8c02a801117de03245e38039018a010454580f117a202843db898a81e303245e38039018a03c45f7404181ce004c5f78039018a0f6c02a801101922f1c5e88bed18d233644c58b3d021a) (q (ReplayFast.packedGroup 5 0x2dfc00580c5171601cc28583f68037145c0678974801700a400f800100162dfa006c01f00022dfc00d800d0189006e00f8b2500e60f7400f81010069003603980770051002e03b8072800300040024007832a001604d85d5003a002c01f8007012e039c00680050036013c1948a20803b001c006800b012e039c00e400b800e039c005800d000a0d1200ec0050745002e0038023000e0074021800b19c2090c0108007008600140738ce100d9002e00e800b025a001a005c00701ce0034002800f0056002c0128027045a03e409b83db09a5009e00280e708da30d2012c007001600140738193075603041738c34803b001c00680e7000a0a64003800d001e009409a8ce100390096003800d001e011c09a40218946009a00ec00d001e059c01280330c9e082401e4005800e00740068243001e00b4021809719c2002c0188067000a00841c984dd12f500c600e802d012e010c670800b016200741218031023626c2018c01d0236003400e802d012e010c670800b048626bc1f289ad00ca04e40b58126805b0034121801b013600b40928936805b1754006824300360ca4092893e803b003400d801d004627540068097008633840058023003a02c458140278c9e09cc0238103006204fc04887fa8047012c670803f00450096023800d02ce337c0d7803303fe193a003c025061a00940078509005a001c687802705c60182016c02d000e31a466c8037020e259a01bc11b004d0096003802d004e0b8c012805d0052343c66c8c69171e04cc4bb8335072e00da003c02d004e00940038009016229d2016c0251722003c1868bc2804f039c0128b8d001e0c345df402582a6007c00a802d004e006c00e802513a201141118ce114a900960168025004d00b60738153003e0e0400a4027804e2bba012c153003e0054171802d01620094028801b07422852016c2e3006e0e4c013814715e9009e0a9801f003a0052012c037151d005e07784d7019900560138025009200544a2898d006a0e5400b401584920052013c0150092009401a80ad040a26141c8898d002f02fc4ab4015806a0054013802d018a02e400b84150091005600a81f50092015401a802501f2251200ac0c50092005402a8118802f01240128153002d00b605c80490152146402c4027818a01240068bbf007601540744017818a0f6c00b8a8700c609ac029898500722f3a012c00d004a00d403f803501720124012800d150a034c2e9802d018a009c01d402d801a02b40848391079202dc59a4025809a03140d9804900aa009405180c30256322429b8261024602cc11381cf044a0ac401640258092013402a805f004a) (ReplayFast.packedGroup 4 0x8079002a039c005830d0016000c049800f17aa003c00280c5179a14745e94005800a003c0688c650012343c008803f086a2f3c59b82bb17a9000e0058003001e02e2001c00b001a0024002800f000e02840098a89006a005c59d826b01a20364095810b0abe08a40018987008a015c008808901d9005e00380f50141004e00980f5000a03446328013001e2cec3ec80f2801b002c00380a1001a003c0688c65007e004c6878011046a0064002800f15ca189413b400d8156002c0078402800f003c003800d0806051a006c007001e0c740ae8519001a027c208811f01fa261c0e581290ea500360078007006a2a24075841f130d001e0078007118622fc00980a901a2026c2a285850b5e00340648335021a1cb407b80d707a60f541da8365087e15bc00b81110fb2016a00bc00500261f64095400d800a034439d8c65000e0c740078b3b08220c2413580f3066203340d885050935001e054800f0632034404d83350abe1cec2ea8007001a08d4020400d800a0f6c1358117002d001e002800701a21cec2c28c65005e0d3418c833507b6004c007851719b20044108898902b6098411a822502c60ac404184ba8017007c000807316fe003400580c517160f6c00d8001003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20596 : (runProg 6 (evenMask 217) (s20596,get4 s20596 0) p20596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h73 h75 h89 h99 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u54 := (R u118 Z2734 118)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s20596 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6038 u75 75),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1215 32),(R Z7093 u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2375 112),(R Z7664 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3823⟩,⟨⟨(R u3 Z306 3),Z6298,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u32 Z1532 32),(R Z7213 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u49 Z2692 49),Z5024⟩,⟨⟨(R Z669 u73 73),(R Z6568 u125 125),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R Z7361 u75 75) u125 125),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,(R Z3130 u57 57),Z5258⟩,⟨⟨Z1016,(R Z6958 u125 125),Z1016,Z1016⟩,⟨(R u112 Z2073 112),Z7493,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3515,Z5652⟩⟩,⟨⟨⟨(R u68 Z180 68),Z6114,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u121 (R u89 Z1287 89) 121),Z7129,(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨(R u112 Z2428 112),(R Z7745 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3863⟩,⟨⟨(R Z378 u4 4),Z6364,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1578 32),(R Z7265 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2789,Z5069⟩,⟨⟨Z735,(R Z6668 u123 123),Z735,Z735⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z7396 u75 75) u122 122) u125 125),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3264,Z5306⟩,⟨⟨Z1070,(R Z7009 u105 105),Z1070,Z1070⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7528 u122 122),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3617,Z5716⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6166 u125 125),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1397 89),(R (R Z7157 u105 105) u125 125),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2472 112),(R Z7807 u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3885⟩,⟨⟨(R Z507 u73 73),(R Z6422 u105 105),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1636 32),(R Z7299 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2866 u54 54),Z5133⟩,⟨⟨Z777,(R Z6901 u75 75),Z777,Z777⟩,⟨(R u118 Z1956 118),Z7424,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3339,Z5408⟩,⟨⟨(R u118 Z1128 118),Z7043,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u112 Z2269 112),Z7570,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3665,Z5779⟩⟩,⟨⟨⟨Z281,(R Z6238 u75 75),Z281,Z281⟩,⟨Z1466,(R (R Z7185 u75 75) u122 122),Z1466,Z1466⟩,Z2645,Z4896⟩,⟨⟨(R Z614 u75 75),(R Z6466 u105 105),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1658 96),(R Z7324 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3052,Z5185⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R Z6929 u75 75) u122 122),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z2027,(R Z7467 u125 125),Z2027,Z2027⟩,Z3446,Z5541⟩,⟨⟨Z1185,Z7069,Z1185,Z1185⟩,⟨Z2315,(R Z7614 u105 105),Z2315,Z2315⟩,Z3760,Z5862⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6062,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1229 96),Z7099,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2385 112),(R Z7669 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3830⟩,⟨⟨(R u3 Z317 3),Z6318,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u96 Z1546 96),(R Z7220 u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u49 Z2699 49),Z5053⟩,⟨⟨Z677,(R Z6620 u122 122),Z677,Z677⟩,⟨(R (R Z1843 u4 4) u35 35),(R (R Z7374 u75 75) u122 122),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,Z3165,Z5263⟩,⟨⟨(R u68 Z1025 68),Z6967,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7499 u123 123),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3524,Z5669⟩⟩,⟨⟨⟨(R u68 Z185 68),Z6124,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1324,(R Z7134 u122 122),Z1324,Z1324⟩,⟨(R u112 Z2432 112),(R (R Z7751 u105 105) u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3869⟩,⟨⟨Z459,Z6380,Z459,Z459⟩,⟨(R u96 Z1599 96),(R Z7270 u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2807,Z5077⟩,⟨⟨Z739,(R Z6700 u125 125),Z739,Z739⟩,⟨(R (R Z1918 u97 97) u117 117),Z7401,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u48 (R u32 Z3284 32) 48),Z5335⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z7016 u105 105),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R Z2188 u122 122),Z7542,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3632,Z5733⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6176,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1430 32),(R (R Z7170 u122 122) u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2477 112),(R (R Z7817 u123 123) u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4757⟩,⟨⟨(R u3 Z517 3),Z6433,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1644 96),(R (R Z7306 u75 75) u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2958,Z5140⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6910 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u118 Z1969 118),(R Z7431 u122 122),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3393,Z5416⟩,⟨⟨(R u118 Z1139 118),(R Z7051 u123 123),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2279 112),(R Z7577 u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3675,Z5784⟩⟩,⟨⟨⟨Z288,(R Z6248 u75 75),Z288,Z288⟩,⟨Z1482,Z7190,Z1482,Z1482⟩,(R (R Z2649 u50 50) u51 51),Z4904⟩,⟨⟨Z628,(R Z6484 u122 122),Z628,Z628⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7331 u75 75) u125 125),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z3078,Z5192⟩,⟨⟨Z941,Z6938,Z941,Z941⟩,⟨(R u48 Z2044 48),(R (R Z7472 u105 105) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3454,Z5571⟩,⟨⟨Z1190,(R Z7075 u105 105),Z1190,Z1190⟩,⟨(R Z2345 u125 125),(R Z7627 u122 122),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3764,Z5866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6090 u122 122),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1238 96),(R Z7106 u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2389 112),(R Z7677 u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3847⟩,⟨⟨Z346,Z6328,Z346,Z346⟩,⟨(R u96 Z1556 96),(R Z7231 u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u118 Z2776 118),Z5059⟩,⟨⟨Z694,(R Z6628 u125 125),Z694,Z694⟩,⟨(R u99 (R u68 Z1848 68) 99),(R (R Z7379 u75 75) u105 105),(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,Z3211,Z5267⟩,⟨⟨(R u68 Z1035 68),Z6974,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2144,(R Z7505 u105 105),Z2144,Z2144⟩,Z3533,Z5702⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R Z6142 u105 105),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u89 Z1335 89),Z7148,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2436 112),(R Z7764 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3874⟩,⟨⟨Z478,(R Z6400 u125 125),Z478,Z478⟩,⟨(R u96 Z1605 96),Z7279,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2822,Z5097⟩,⟨⟨Z748,(R Z6885 u75 75),Z748,Z748⟩,⟨Z1924,(R Z7409 u123 123),Z1924,Z1924⟩,(R u112 (R u96 Z3310 96) 112),Z5359⟩,⟨⟨Z1095,(R (R Z7021 u105 105) u125 125),Z1095,Z1095⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),(R Z7548 u105 105),(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,Z3641,Z5746⟩⟩,⟨⟨⟨Z261,Z6188,Z261,Z261⟩,⟨(R u96 Z1444 96),(R Z7174 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2481 112),(R Z7839 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4773⟩,⟨⟨Z522,(R Z6438 u122 122),Z522,Z522⟩,⟨(R u96 Z1649 96),(R Z7312 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2967 u50 50) u57 57),Z5145⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6916 u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1993,(R Z7446 u105 105),Z1993,Z1993⟩,Z3399,Z5480⟩,⟨⟨Z1149,(R Z7056 u75 75),Z1149,Z1149⟩,⟨Z2295,(R Z7594 u122 122),Z2295,Z2295⟩,Z3701,Z5788⟩⟩,⟨⟨⟨Z294,(R Z6272 u75 75),Z294,Z294⟩,⟨(R u89 Z1503 89),(R Z7201 u125 125),(R u89 Z1503 89),(R u89 Z1503 89)⟩,Z2672,Z4916⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6492 u125 125),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7339 u75 75),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z3107,Z5217⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6944 u123 123),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2050 48),(R Z7483 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3460,Z5583⟩,⟨⟨Z1196,(R Z7081 u125 125),Z1196,Z1196⟩,⟨(R u48 Z2350 48),Z7644,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3771,Z5870⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z6102,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1245 96),Z7114,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2405 48),(R (R Z7687 u123 123) u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3855⟩,⟨⟨(R Z351 u67 67),(R Z6342 u123 123),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1573 32),Z7249,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z5064⟩,⟨⟨Z706,(R (R Z6648 u105 105) u123 123),Z706,Z706⟩,⟨(R u68 Z1859 68),(R (R Z7392 u75 75) u122 122),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3236,Z5298⟩,⟨⟨(R Z1064 u17 17),(R Z6994 u105 105),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z2154,(R Z7511 u125 125),Z2154,Z2154⟩,Z3613,Z5712⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6156,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1359 u122 122),(R Z7152 u105 105),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u48 Z2462 48),(R Z7799 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3878⟩,⟨⟨Z501,Z6412,Z501,Z501⟩,⟨(R u32 Z1628 32),(R (R Z7290 u122 122) u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2835 u115 115) u117 117),Z5116⟩,⟨⟨(R Z772 u75 75),Z6897,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R Z1948 u54 54),Z7415,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3331,Z5368⟩,⟨⟨Z1122,(R Z7037 u75 75),Z1122,Z1122⟩,⟨(R u48 Z2255 48),(R Z7562 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3658,Z5750⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6224 u122 122),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),(R Z7180 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2485 112),Z4854⟩,⟨⟨(R Z590 u4 4),(R Z6448 u125 125),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1654 96),(R (R Z7318 u75 75) u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z3020 u51 51) u57 57),Z5160⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6920 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z2015 99),Z7462,(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z3436,Z5514⟩,⟨⟨Z1167,(R Z7064 u75 75),Z1167,Z1167⟩,⟨Z2311,Z7608,Z2311,Z2311⟩,Z3716,Z5837⟩⟩,⟨⟨⟨Z298,(R (R Z6284 u75 75) u122 122),Z298,Z298⟩,⟨(R u32 Z1521 32),Z7207,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z2676 u114 114) u115 115),Z5007⟩,⟨⟨Z664,Z6548,Z664,Z664⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z7355 u75 75) u105 105),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,Z3115,Z5240⟩,⟨⟨Z993,(R Z6952 u105 105),Z993,Z993⟩,⟨(R u112 Z2065 112),(R (R Z7487 u122 122) u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3495,Z5603⟩,⟨⟨Z1200,Z7087,Z1200,Z1200⟩,⟨(R u48 Z2361 48),(R Z7651 u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3794,Z5895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z6042,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u32 Z1218 32),(R Z7094 u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2376 112),(R Z7665 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3827⟩,⟨⟨Z308,Z6300,Z308,Z308⟩,⟨(R u32 Z1533 32),(R Z7214 u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u49 Z2693 49),Z5046⟩,⟨⟨(R Z670 u73 73),(R Z6604 u105 105),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1818,(R (R Z7370 u75 75) u105 105),Z1818,Z1818⟩,(R Z3131 u57 57),Z5259⟩,⟨⟨Z1017,Z6959,Z1017,Z1017⟩,⟨(R u112 Z2074 112),(R Z7494 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3519,Z5658⟩⟩,⟨⟨⟨(R u68 Z181 68),Z6116,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u121 (R u89 Z1293 89) 121),(R Z7130 u105 105),(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨(R u112 Z2429 112),(R Z7747 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3864⟩,⟨⟨(R Z379 u4 4),Z6370,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1580 32),Z7266,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2795,Z5070⟩,⟨⟨Z736,(R Z6672 u125 125),Z736,Z736⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7397 u75 75) u123 123) u125 125),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u48 (R u32 Z3274 32) 48),Z5308⟩,⟨⟨Z1071,Z7012,Z1071,Z1071⟩,⟨(R (R Z2185 u105 105) u122 122),(R Z7529 u123 123),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3618,Z5720⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6168 u125 125),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1419 32),(R Z7167 u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2474 112),(R Z7813 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3886⟩,⟨⟨(R Z508 u73 73),(R Z6423 u105 105),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1640 32),(R (R Z7300 u75 75) u105 105),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u118 Z2867 118),Z5137⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6903,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1957,Z7426,Z1957,Z1957⟩,Z3372,Z5413⟩,⟨⟨(R u118 Z1130 118),(R Z7046 u105 105),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u112 Z2273 112),(R Z7571 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3666,Z5780⟩⟩,⟨⟨⟨Z282,(R Z6242 u75 75),Z282,Z282⟩,⟨Z1475,(R (R Z7186 u75 75) u123 123),Z1475,Z1475⟩,Z2646,Z4897⟩,⟨⟨Z618,Z6472,Z618,Z618⟩,⟨Z1712,(R (R Z7325 u75 75) u105 105),Z1712,Z1712⟩,Z3054,Z5186⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z6931 u75 75) u125 125),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u48 Z2032 48),(R Z7468 u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3447,Z5550⟩,⟨⟨Z1186,Z7070,Z1186,Z1186⟩,⟨(R (R Z2342 u105 105) u125 125),(R (R Z7615 u105 105) u122 122),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3761,Z5863⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6070,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1232 96),(R Z7100 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2386 112),(R (R Z7670 u105 105) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3831⟩,⟨⟨(R u3 Z319 3),(R Z6322 u105 105),(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1547 96),(R Z7224 u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u49 Z2700 49),Z5056⟩,⟨⟨Z678,(R Z6624 u123 123),Z678,Z678⟩,⟨(R u99 Z1845 99),(R (R Z7375 u75 75) u123 123),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R Z3182 u54 54),Z5264⟩,⟨⟨(R u68 Z1027 68),(R Z6968 u122 122),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7500 u125 125),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3525,Z5671⟩⟩,⟨⟨⟨(R u68 Z186 68),Z6130,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1325,(R Z7135 u123 123),Z1325,Z1325⟩,⟨(R u112 Z2433 112),(R (R Z7752 u105 105) u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3870⟩,⟨⟨Z471,Z6388,Z471,Z471⟩,⟨(R u96 Z1600 96),(R Z7271 u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2809 u51 51),Z5083⟩,⟨⟨Z740,(R (R Z6704 u122 122) u123 123),Z740,Z740⟩,⟨(R (R Z1920 u97 97) u117 117),Z7403,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u112 (R u96 Z3300 96) 112),Z5338⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z7018 u105 105),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z2189,(R Z7543 u122 122),Z2189,Z2189⟩,Z3635,Z5743⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6182,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1431 32),(R (R Z7171 u122 122) u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2478 112),(R (R Z7820 u105 105) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4761⟩,⟨⟨Z518,Z6434,Z518,Z518⟩,⟨(R u96 Z1645 96),(R Z7307 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2959,Z5141⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6911,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1972,(R Z7432 u123 123),Z1972,Z1972⟩,Z3394,Z5417⟩,⟨⟨(R u118 Z1140 118),(R Z7052 u125 125),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2281 112),Z7589,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3677,Z5785⟩⟩,⟨⟨⟨Z289,(R Z6254 u75 75),Z289,Z289⟩,⟨Z1486,Z7192,Z1486,Z1486⟩,(R (R Z2650 u50 50) u51 51),Z4910⟩,⟨⟨Z634,(R Z6486 u123 123),Z634,Z634⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7333 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z3101 u122 122) u123 123),Z5197⟩,⟨⟨(R u3 Z942 3),(R Z6939 u105 105),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u48 Z2045 48),(R (R Z7473 u105 105) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3455,Z5577⟩,⟨⟨Z1193,Z7078,Z1193,Z1193⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7629 u125 125),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3765,Z5867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z6092 u122 122),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1241 96),Z7108,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2402 48),(R Z7682 u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3848⟩,⟨⟨(R Z347 u67 67),Z6334,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1558 96),(R Z7235 u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u118 Z2780 118),Z5061⟩,⟨⟨Z695,(R Z6640 u105 105),Z695,Z695⟩,⟨(R u99 (R u68 Z1853 68) 99),(R (R (R Z7380 u75 75) u105 105) u122 122),(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,Z3222,Z5272⟩,⟨⟨Z1037,(R Z6975 u105 105),Z1037,Z1037⟩,⟨Z2145,Z7508,Z2145,Z2145⟩,Z3534,Z5704⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),(R Z6144 u105 105),(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R u89 Z1338 89),(R Z7149 u122 122),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2437 112),(R Z7765 u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3875⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6402,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1606 96),(R Z7281 u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2823,Z5100⟩,⟨⟨Z749,Z6887,Z749,Z749⟩,⟨Z1929,(R Z7410 u125 125),Z1929,Z1929⟩,Z3318,Z5360⟩,⟨⟨Z1101,(R Z7026 u125 125),Z1101,Z1101⟩,⟨(R u48 Z2247 48),(R (R Z7549 u105 105) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3653,Z5747⟩⟩,⟨⟨⟨Z262,Z6196,Z262,Z262⟩,⟨(R u96 Z1445 96),(R Z7175 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2482 112),Z4779⟩,⟨⟨(R u3 Z530 3),(R Z6440 u122 122),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1650 96),(R (R Z7313 u75 75) u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2970 u50 50) u57 57),Z5146⟩,⟨⟨Z883,(R Z6917 u75 75),Z883,Z883⟩,⟨Z1997,(R Z7450 u122 122),Z1997,Z1997⟩,Z3420,Z5489⟩,⟨⟨Z1160,(R Z7058 u75 75),Z1160,Z1160⟩,⟨Z2303,(R Z7595 u123 123),Z2303,Z2303⟩,Z3703,Z5809⟩⟩,⟨⟨⟨Z295,(R Z6278 u75 75),Z295,Z295⟩,⟨(R u89 Z1509 89),Z7202,(R u89 Z1509 89),(R u89 Z1509 89)⟩,Z2673,Z4926⟩,⟨⟨Z652,Z6538,Z652,Z652⟩,⟨(R Z1760 u97 97),(R (R Z7340 u75 75) u122 122),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z3108,Z5224⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6945 u125 125),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2058 112),(R Z7484 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3465,Z5585⟩,⟨⟨Z1197,Z7082,Z1197,Z1197⟩,⟨(R u48 Z2351 48),(R Z7645 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3773,Z5871⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z6104,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1247 96),(R Z7115 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2407 48),(R Z7741 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3856⟩,⟨⟨Z353,(R Z6346 u125 125),Z353,Z353⟩,⟨(R u32 Z1574 32),(R Z7250 u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5065⟩,⟨⟨Z720,(R (R Z6652 u105 105) u125 125),Z720,Z720⟩,⟨(R u68 Z1860 68),(R (R Z7393 u75 75) u123 123),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z3258 u123 123) u125 125),Z5303⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6998 u122 122),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2156,Z7523,Z2156,Z2156⟩,Z3614,Z5713⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6158 u122 122),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1360,(R Z7154 u105 105),Z1360,Z1360⟩,⟨(R u48 Z2465 48),(R (R Z7800 u105 105) u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3879⟩,⟨⟨Z504,Z6418,Z504,Z504⟩,⟨(R u32 Z1629 32),(R Z7293 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2839 u115 115) u117 117),Z5120⟩,⟨⟨(R Z773 u75 75),(R Z6898 u122 122),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1950 u54 54),(R Z7416 u105 105),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3333,Z5369⟩,⟨⟨(R u118 Z1125 118),Z7038,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u48 Z2259 48),(R Z7563 u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3660,Z5751⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6228 u123 123),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1456 96),(R (R Z7181 u75 75) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2487 112),Z4857⟩,⟨⟨(R Z591 u4 4),Z6454,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1655 96),(R (R Z7319 u75 75) u125 125),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z3021 u51 51) u57 57),Z5167⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6922 u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z2016 99),Z7464,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z3437,Z5520⟩,⟨⟨Z1173,(R (R Z7065 u75 75) u122 122),Z1173,Z1173⟩,⟨Z2312,(R Z7609 u122 122),Z2312,Z2312⟩,Z3756,Z5849⟩⟩,⟨⟨⟨Z299,(R (R Z6288 u75 75) u123 123),Z299,Z299⟩,⟨(R u32 Z1522 32),(R Z7208 u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2677 u114 114) u115 115),Z5010⟩,⟨⟨(R Z665 u73 73),Z6556,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u99 Z1796 99),(R Z7358 u75 75),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z3121,Z5242⟩,⟨⟨(R Z1010 u4 4),Z6955,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u112 Z2067 112),(R (R Z7488 u123 123) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3496,Z5612⟩,⟨⟨(R u32 Z1206 32),(R Z7088 u105 105),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2362 48),(R Z7660 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3799,Z5930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6050,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1219 32),Z7095,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2377 112),(R Z7666 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3828⟩,⟨⟨Z309,Z6302,Z309,Z309⟩,⟨(R u32 Z1534 32),Z7215,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u49 Z2694 49),Z5049⟩,⟨⟨Z671,Z6608,Z671,Z671⟩,⟨Z1832,(R Z7371 u75 75),Z1832,Z1832⟩,Z3158,Z5260⟩,⟨⟨(R u68 Z1018 68),Z6961,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u112 Z2076 112),Z7497,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3521,Z5662⟩⟩,⟨⟨⟨(R u68 Z183 68),Z6118,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7131,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2430 112),(R Z7748 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3866⟩,⟨⟨(R u68 Z380 68),Z6372,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1581 32),Z7268,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2796,Z5071⟩,⟨⟨Z737,(R Z6692 u122 122),Z737,Z737⟩,⟨Z1899,Z7398,Z1899,Z1899⟩,(R u48 (R u32 Z3280 32) 48),Z5309⟩,⟨⟨Z1076,(R Z7014 u123 123),Z1076,Z1076⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z7530 u125 125),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3619,Z5724⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6170 u75 75),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1424 32),(R Z7168 u123 123),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2475 112),(R Z7814 u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4744⟩,⟨⟨(R Z509 u73 73),(R Z6424 u105 105),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1642 32),(R Z7303 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 Z2870 118),Z5138⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6904,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u118 Z1958 118),(R Z7427 u105 105),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3375,Z5414⟩,⟨⟨(R u118 Z1131 118),Z7049,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u112 Z2274 112),Z7574,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3668,Z5781⟩⟩,⟨⟨⟨Z283,(R Z6244 u75 75),Z283,Z283⟩,⟨Z1480,(R (R Z7187 u75 75) u125 125),Z1480,Z1480⟩,Z2647,Z4900⟩,⟨⟨Z621,Z6478,Z621,Z621⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7328 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z3066,Z5188⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6933,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u48 Z2035 48),(R Z7470 u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3449,Z5569⟩,⟨⟨Z1187,Z7072,Z1187,Z1187⟩,⟨(R Z2343 u105 105),(R (R Z7616 u105 105) u123 123),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3762,Z5864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6080,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1235 96),Z7103,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2387 112),(R (R Z7671 u105 105) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3832⟩,⟨⟨Z320,(R Z6324 u105 105),Z320,Z320⟩,⟨(R u96 Z1548 96),Z7228,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u118 Z2774 118),Z5057⟩,⟨⟨Z679,(R Z6625 u125 125),Z679,Z679⟩,⟨(R u99 Z1846 99),(R (R Z7376 u75 75) u125 125),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R Z3184 u54 54),Z5265⟩,⟨⟨(R u68 Z1029 68),(R Z6969 u123 123),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7502,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3528,Z5692⟩⟩,⟨⟨⟨(R u68 Z187 68),Z6132,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1327,(R Z7136 u125 125),Z1327,Z1327⟩,⟨(R u112 Z2434 112),(R (R Z7753 u105 105) u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3871⟩,⟨⟨Z472,(R Z6392 u122 122),Z472,Z472⟩,⟨(R u96 Z1603 96),(R Z7272 u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2813 u51 51),Z5091⟩,⟨⟨Z741,(R (R Z6708 u122 122) u125 125),Z741,Z741⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7404 u105 105),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u112 (R u96 Z3306 96) 112),Z5339⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R (R Z7019 u105 105) u122 122),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z2205,(R Z7544 u123 123),Z2205,Z2205⟩,Z3637,Z5744⟩⟩,⟨⟨⟨Z244,Z6184,Z244,Z244⟩,⟨(R u32 Z1432 32),(R (R Z7172 u123 123) u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2479 112),(R (R Z7829 u105 105) u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4763⟩,⟨⟨(R u3 Z520 3),Z6435,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1646 96),(R Z7308 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2962,Z5143⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6914 u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1977,(R Z7433 u125 125),Z1977,Z1977⟩,Z3395,Z5459⟩,⟨⟨Z1142,(R Z7053 u75 75),Z1142,Z1142⟩,⟨(R u112 Z2285 112),(R Z7590 u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3697,Z5786⟩⟩,⟨⟨⟨Z292,(R Z6262 u75 75),Z292,Z292⟩,⟨(R u89 Z1497 89),(R Z7195 u105 105),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R (R Z2652 u50 50) u51 51),Z4911⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6488 u123 123),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1749,(R Z7335 u75 75),Z1749,Z1749⟩,(R Z3103 u123 123),Z5203⟩,⟨⟨(R u3 Z944 3),Z6942,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u48 Z2047 48),Z7475,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3456,Z5580⟩,⟨⟨Z1194,(R Z7079 u122 122),Z1194,Z1194⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z7630 u122 122) u123 123),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3767,Z5868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z6096 u123 123),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1242 96),Z7110,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2403 48),(R Z7684 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3852⟩,⟨⟨(R Z348 u67 67),(R Z6338 u122 122),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1559 96),(R Z7236 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5062⟩,⟨⟨Z697,(R (R Z6643 u105 105) u122 122),Z697,Z697⟩,⟨(R u99 (R u68 Z1854 68) 99),(R (R (R Z7381 u75 75) u105 105) u123 123),(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,Z3234,Z5280⟩,⟨⟨Z1042,(R Z6979 u122 122),Z1042,Z1042⟩,⟨Z2146,(R Z7509 u122 122),Z2146,Z2146⟩,Z3536,Z5706⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z6148,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u89 Z1341 89),(R Z7150 u123 123),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2456 48),(R (R Z7767 u122 122) u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3876⟩,⟨⟨Z497,Z6404,Z497,Z497⟩,⟨(R u96 Z1608 96),(R Z7282 u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2833,Z5101⟩,⟨⟨Z764,Z6893,Z764,Z764⟩,⟨Z1931,Z7411,Z1931,Z1931⟩,Z3322,Z5362⟩,⟨⟨(R Z1119 u54 54),(R (R Z7035 u122 122) u125 125),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2253 48),(R (R Z7550 u105 105) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3654,Z5748⟩⟩,⟨⟨⟨Z263,Z6204,Z263,Z263⟩,⟨(R u96 Z1446 96),(R Z7176 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2483 112),Z4812⟩,⟨⟨(R Z586 u4 4),(R Z6444 u123 123),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1651 96),(R Z7316 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3005,Z5147⟩,⟨⟨Z894,(R Z6918 u75 75),Z894,Z894⟩,⟨(R u99 Z2004 99),(R Z7452 u125 125),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3433,Z5505⟩,⟨⟨Z1161,(R Z7060 u75 75),Z1161,Z1161⟩,⟨Z2309,(R Z7596 u125 125),Z2309,Z2309⟩,Z3704,Z5810⟩⟩,⟨⟨⟨Z296,(R Z6280 u75 75),Z296,Z296⟩,⟨(R Z1516 u125 125),Z7203,(R Z1516 u125 125),(R Z1516 u125 125)⟩,Z2674,Z4932⟩,⟨⟨Z653,Z6540,Z653,Z653⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z7342 u75 75) u125 125),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z3109,Z5228⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6946,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2061 112),(R Z7485 u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3488,Z5586⟩,⟨⟨Z1198,Z7083,Z1198,Z1198⟩,⟨(R u48 Z2352 48),(R Z7649 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3774,Z5872⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z6106 u75 75),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u89 Z1281 89),(R Z7116 u123 123),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2410 48),Z7742,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3859⟩,⟨⟨(R Z374 u4 4),(R Z6348 u125 125),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u32 Z1575 32),(R Z7255 u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u118 (R Z2786 u114 114) 118),Z5067⟩,⟨⟨Z721,Z6660,Z721,Z721⟩,⟨Z1871,(R (R Z7394 u75 75) u125 125),Z1871,Z1871⟩,(R (R Z3260 u123 123) u125 125),Z5304⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6999 u123 123),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2177,(R Z7524 u105 105),Z2177,Z2177⟩,Z3615,Z5714⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6160 u122 122),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1380,(R (R Z7155 u105 105) u122 122),Z1380,Z1380⟩,⟨(R u48 Z2468 48),(R (R Z7801 u105 105) u123 123),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3880⟩,⟨⟨Z505,Z6420,Z505,Z505⟩,⟨(R u32 Z1632 32),(R Z7295 u75 75),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R Z2864 u54 54),Z5122⟩,⟨⟨Z774,(R Z6899 u123 123),Z774,Z774⟩,⟨(R u118 Z1953 118),(R Z7420 u122 122),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3335,Z5370⟩,⟨⟨Z1126,Z7039,Z1126,Z1126⟩,⟨(R u48 Z2260 48),(R (R Z7566 u123 123) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3661,Z5752⟩⟩,⟨⟨⟨Z276,(R Z6232 u125 125),Z276,Z276⟩,⟨(R u96 Z1457 96),(R Z7182 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z4858⟩,⟨⟨(R u68 Z606 68),Z6456,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1656 96),(R Z7320 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z3023 u51 51) u57 57),Z5183⟩,⟨⟨Z920,(R Z6924 u75 75),Z920,Z920⟩,⟨Z2019,(R Z7465 u122 122),Z2019,Z2019⟩,Z3439,Z5537⟩,⟨⟨Z1175,(R (R Z7067 u75 75) u125 125),Z1175,Z1175⟩,⟨Z2313,(R Z7611 u125 125),Z2313,Z2313⟩,Z3758,Z5852⟩⟩,⟨⟨⟨Z300,(R (R Z6292 u75 75) u125 125),Z300,Z300⟩,⟨(R u32 Z1523 32),Z7211,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2678 u114 114) u115 115),Z5011⟩,⟨⟨(R Z666 u73 73),(R Z6560 u122 122),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R Z7359 u75 75) u122 122),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,(R Z3126 u57 57),Z5247⟩,⟨⟨(R Z1014 u4 4),(R Z6956 u122 122),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u112 Z2070 112),Z7489,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3509,Z5618⟩,⟨⟨(R u32 Z1209 32),Z7091,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2363 48),Z7661,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3820,(R Z5943 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6054,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1221 32),Z7097,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2378 112),(R Z7667 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3829⟩,⟨⟨Z310,Z6310,Z310,Z310⟩,⟨(R u32 Z1535 32),Z7217,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u49 Z2698 49),Z5050⟩,⟨⟨Z676,Z6616,Z676,Z676⟩,⟨(R Z1839 u35 35),(R Z7373 u75 75),(R Z1839 u35 35),(R Z1839 u35 35)⟩,Z3164,Z5261⟩,⟨⟨Z1019,(R Z6964 u105 105),Z1019,Z1019⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7498 u122 122),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3522,Z5668⟩⟩,⟨⟨⟨(R u68 Z184 68),Z6122,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1307,Z7133,Z1307,Z1307⟩,⟨(R u112 Z2431 112),(R Z7750 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3868⟩,⟨⟨Z403,(R Z6376 u105 105),Z403,Z403⟩,⟨(R u32 Z1582 32),(R Z7269 u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2797,Z5072⟩,⟨⟨Z738,(R Z6696 u123 123),Z738,Z738⟩,⟨Z1901,Z7399,Z1901,Z1901⟩,(R u48 (R u32 Z3283 32) 48),Z5312⟩,⟨⟨(R Z1089 u81 81),(R Z7015 u125 125),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z7539 u105 105),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3620,Z5727⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6172 u75 75),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1426 32),(R Z7169 u125 125),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2476 112),(R (R Z7816 u122 122) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4751⟩,⟨⟨(R Z510 u73 73),Z6428,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1643 96),(R (R Z7304 u75 75) u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2891,Z5139⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6905,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1960 118),Z7430,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3378,Z5415⟩,⟨⟨(R u118 Z1134 118),(R Z7050 u122 122),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2275 112),(R Z7575 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3670,Z5782⟩⟩,⟨⟨⟨Z284,(R Z6246 u75 75),Z284,Z284⟩,⟨Z1481,Z7188,Z1481,Z1481⟩,Z2648,Z4903⟩,⟨⟨Z622,Z6480,Z622,Z622⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7329 u75 75) u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z3067,Z5189⟩,⟨⟨Z936,Z6934,Z936,Z936⟩,⟨(R u48 Z2039 48),(R (R Z7471 u105 105) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3452,Z5570⟩,⟨⟨Z1189,Z7074,Z1189,Z1189⟩,⟨(R (R Z2344 u105 105) u125 125),(R (R Z7617 u105 105) u125 125),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3763,Z5865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6088,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1236 96),(R Z7104 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2388 112),(R (R Z7672 u105 105) u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3842⟩,⟨⟨Z330,Z6326,Z330,Z330⟩,⟨(R u96 Z1549 96),Z7230,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u118 Z2775 118),Z5058⟩,⟨⟨Z680,(R Z6627 u125 125),Z680,Z680⟩,⟨(R u99 Z1847 99),(R (R Z7377 u75 75) u105 105),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R (R Z3207 u122 122) u125 125),Z5266⟩,⟨⟨(R u68 Z1031 68),(R Z6970 u125 125),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2136,Z7504,Z2136,Z2136⟩,Z3531,Z5701⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z6138,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1333,(R Z7145 u105 105),Z1333,Z1333⟩,⟨(R u112 Z2435 112),(R Z7758 u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3872⟩,⟨⟨Z475,(R Z6398 u125 125),Z475,Z475⟩,⟨(R u96 Z1604 96),(R (R Z7277 u105 105) u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2821,Z5095⟩,⟨⟨Z742,(R (R Z6712 u123 123) u125 125),Z742,Z742⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7408 u122 122),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u112 (R u96 Z3309 96) 112),Z5353⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R Z7020 u105 105) u123 123),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z2214 u35 35),(R Z7545 u125 125),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3639,Z5745⟩⟩,⟨⟨⟨Z247,Z6186,Z247,Z247⟩,⟨(R u96 Z1440 96),(R Z7173 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7831 u105 105) u122 122) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4767⟩,⟨⟨(R u3 Z521 3),Z6436,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u96 Z1647 96),(R Z7310 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2965,Z5144⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6915 u123 123),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1992,Z7445,Z1992,Z1992⟩,Z3397,Z5474⟩,⟨⟨Z1148,(R Z7054 u75 75),Z1148,Z1148⟩,⟨(R u112 Z2287 112),Z7593,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3699,Z5787⟩⟩,⟨⟨⟨Z293,(R (R Z6266 u75 75) u105 105),Z293,Z293⟩,⟨Z1500,(R Z7200 u123 123),Z1500,Z1500⟩,Z2671,Z4915⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6490 u125 125),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1751,(R (R Z7336 u75 75) u105 105),Z1751,Z1751⟩,(R Z3104 u122 122),Z5211⟩,⟨⟨Z967,(R Z6943 u122 122),Z967,Z967⟩,⟨(R u48 Z2048 48),(R Z7478 u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3458,Z5581⟩,⟨⟨Z1195,(R Z7080 u123 123),Z1195,Z1195⟩,⟨(R u48 Z2349 48),(R (R Z7631 u122 122) u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3769,Z5869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6098 u125 125),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1244 96),(R Z7111 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2404 48),(R (R Z7686 u122 122) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3854⟩,⟨⟨(R Z349 u67 67),(R Z6340 u122 122),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1560 96),(R Z7237 u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5063⟩,⟨⟨Z702,(R (R Z6644 u105 105) u122 122),Z702,Z702⟩,⟨Z1856,(R (R (R Z7382 u75 75) u105 105) u125 125),Z1856,Z1856⟩,Z3235,Z5287⟩,⟨⟨Z1044,(R Z6981 u125 125),Z1044,Z1044⟩,⟨Z2151,(R Z7510 u123 123),Z2151,Z2151⟩,Z3564,Z5707⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z6154,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1350,(R Z7151 u125 125),Z1350,Z1350⟩,⟨(R u48 Z2458 48),(R (R Z7768 u123 123) u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3877⟩,⟨⟨Z498,Z6410,Z498,Z498⟩,⟨(R u32 Z1627 32),(R Z7289 u125 125),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R (R Z2834 u115 115) u117 117),Z5104⟩,⟨⟨Z765,(R Z6894 u105 105),Z765,Z765⟩,⟨Z1937,Z7413,Z1937,Z1937⟩,Z3328,Z5363⟩,⟨⟨(R Z1121 u54 54),(R (R Z7036 u123 123) u125 125),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2254 48),(R (R Z7551 u105 105) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3656,Z5749⟩⟩,⟨⟨⟨Z267,Z6212,Z267,Z267⟩,⟨(R u96 Z1450 96),(R Z7178 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2484 112),Z4831⟩,⟨⟨Z588,(R Z6446 u125 125),Z588,Z588⟩,⟨(R u96 Z1653 96),(R (R Z7317 u75 75) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3009,Z5158⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6919 u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z2014 99),(R Z7461 u105 105),(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z3434,Z5508⟩,⟨⟨Z1164,(R (R Z7061 u75 75) u105 105),Z1164,Z1164⟩,⟨Z2310,(R Z7605 u105 105),Z2310,Z2310⟩,Z3706,Z5816⟩⟩,⟨⟨⟨Z297,(R (R Z6282 u75 75) u122 122),Z297,Z297⟩,⟨(R u32 Z1520 32),Z7205,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2675 u114 114) u115 115),Z5001⟩,⟨⟨Z654,(R Z6544 u105 105),Z654,Z654⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7354 u75 75),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z3114,Z5230⟩,⟨⟨Z989,Z6947,Z989,Z989⟩,⟨(R u112 Z2064 112),(R (R Z7486 u122 122) u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3491,Z5597⟩,⟨⟨Z1199,Z7085,Z1199,Z1199⟩,⟨(R u48 Z2360 48),(R Z7650 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3793,Z5879⟩⟩⟩,⟨⟨⟨⟨(R u68 Z179 68),Z6110,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u121 (R u89 Z1284 89) 121),(R Z7117 u125 125),(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨(R u48 Z2411 48),Z7744,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3861⟩,⟨⟨Z377,Z6356,Z377,Z377⟩,⟨(R u32 Z1576 32),(R Z7256 u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2787,Z5068⟩,⟨⟨Z723,(R Z6664 u122 122),Z723,Z723⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7395 u75 75) u122 122) u123 123),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z3261 u125 125),Z5305⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z7000 u125 125),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2180,Z7527,Z2180,Z2180⟩,Z3616,Z5715⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6162 u123 123),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1388 89),(R (R Z7156 u105 105) u123 123),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2471 48),(R (R Z7802 u105 105) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3881⟩,⟨⟨(R Z506 u73 73),(R Z6421 u105 105),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1633 32),(R Z7297 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2865,Z5127⟩,⟨⟨(R Z775 u75 75),(R Z6900 u125 125),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1955,(R Z7422 u125 125),Z1955,Z1955⟩,Z3337,Z5381⟩,⟨⟨Z1127,Z7040,Z1127,Z1127⟩,⟨(R u48 Z2261 48),Z7568,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3663,Z5771⟩⟩,⟨⟨⟨Z277,(R Z6234 u75 75),Z277,Z277⟩,⟨(R u96 Z1458 96),(R Z7184 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2628,Z4869⟩,⟨⟨(R u68 Z611 68),Z6464,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1657 96),(R Z7322 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z3025 u51 51) u57 57),Z5184⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6925 u75 75) u105 105),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u99 Z2022 99),(R Z7466 u123 123),(R u99 Z2022 99),(R u99 Z2022 99)⟩,Z3445,Z5540⟩,⟨⟨Z1178,Z7068,Z1178,Z1178⟩,⟨Z2314,(R Z7612 u105 105),Z2314,Z2314⟩,Z3759,Z5856⟩⟩,⟨⟨⟨(R u3 Z305 3),Z6294,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1531 32),(R Z7212 u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z2679 u115 115),Z5022⟩,⟨⟨(R Z667 u73 73),(R Z6564 u123 123),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R Z7360 u75 75) u123 123),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,(R Z3127 u57 57),Z5253⟩,⟨⟨(R Z1015 u4 4),(R Z6957 u123 123),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u112 Z2071 112),Z7491,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3512,Z5649⟩,⟨⟨(R u32 Z1212 32),(R Z7092 u122 122),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2364 48),Z7663,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3821,Z6030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20596 ok20596)
