import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s35136 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3539291) (lf 1098986069003452484) (lf 1204357)) (node (lf 128654538801323) (lf 8043735266125826129950) (lf 128654538801323) (lf 128654538801323)) (node (lf 128657491853515) (lf 747686058359308302) (lf 128657491853515) (lf 128657491853515)) (node (lf 15772246187) (lf 1107962482066833420) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080514063) (lf 7526974222785304559632) (lf 2080514063) (lf 2080514063)) (node (lf 16174686353) (lf 9298239971626505338924) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954121427) (lf 1107974029354909722) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8523800663) (lf 9076743918260092289038) (lf 8523800663) (lf 8523800663))) (node (node (lf 963857191877664914) (lf 7379517368183718068248) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11585104751533025091626) (lf 9298077849736501100602) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1794139) (lf 1157559257807093828) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 7453250302382673575962) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7010483411371519295630) (lf 9371765730346996776988) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564833) (lf 9298276037806919712880) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 7748380183268449107976) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 7748398214159633039398) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188989886728896521) (lf 3441009) (lf 115456103776338) (lf 1188989886728896521)) (node (lf 103915460059277) (lf 7379535391378320605224) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 1107974028549603342) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438094895) (lf 7453178238191565750286) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854093) (lf 7822230214356251344912) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 9371873826633658515502) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 141298250924068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 693636813369327638) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 8043735262827291246616) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 9372026963314640552008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439131) (lf 141301337931858) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061708849987774) (lf 9002920919765170602010) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1315079681447624741) (lf 8043699236229295472668) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178125984563269) (lf 738678858701897736) (lf 178125984563269) (lf 178125984563269)) (node (lf 1056857) (lf 74774173548552) (lf 1056857) (lf 1056857)) (node (lf 3162411) (lf 9002920926362240368678) (lf 3162411) (lf 3162411)))) (node (node (node (lf 122893) (lf 3506553) (lf 122893) (lf 122893)) (node (lf 61026049777679) (lf 7527082324569524437036) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480378728590) (lf 909809596758573078) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1990867) (lf 9224110705267177717774) (lf 1990867) (lf 1990867))) (node (node (lf 1237139) (lf 9371900831738748370960) (lf 1237139) (lf 1237139)) (node (lf 16577405111) (lf 7822338320538517733428) (lf 16577405111) (lf 16577405111)) (node (lf 14564384919) (lf 141298385141798) (lf 14564384919) (lf 14564384919)) (node (lf 1702429936701104186) (lf 7748398205363540017174) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 837756402579759250) (lf 6862900449926877265948) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685058205) (lf 9150666036628746534988) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 137449758998638) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 6272640672762163413028) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 6862963501421172195358) (lf 1368103) (lf 1368103)) (node (lf 14430101705) (lf 1157562552315494408) (lf 14430101705) (lf 14430101705)) (node (lf 1712289) (lf 7748326142271943819276) (lf 1712289) (lf 1712289)) (node (lf 3506497) (lf 9224480013630762303526) (lf 3506497) (lf 3506497)))) (node (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719377) (lf 8855355984270085161004) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 1157516374034399258) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 9076563774274997141518) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447000599) (lf 7527028270378879615000) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 9371846809433940754486) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 93469293789226) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501002938) (lf 7453223280784909303834) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 990895282853224588) (lf 7379472334386467536924) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 9371927890719907987540) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 9076437670186895654920) (lf 14832804045) (lf 14832804045)) (node (lf 3293461) (lf 9076680879959936892964) (lf 3293461) (lf 3293461))) (node (node (lf 11879653543) (lf 7822257243650597011486) (lf 11879653543) (lf 11879653543)) (node (lf 1777865) (lf 945844441829752844) (lf 1777865) (lf 1777865)) (node (lf 16175112361) (lf 9076545758776975998988) (lf 16175112361) (lf 16175112361)) (node (lf 3391821) (lf 9076743933653255077930) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 13221568645) (lf 3440993) (lf 9224480030123436720196) (lf 13221568645)) (node (lf 24741897609229) (lf 9150566932148176764958) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162635) (lf 1157518572252381198) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722466349) (lf 6272568603073497448462) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863667727) (lf 6198817656675055681552) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550840467) (lf 9372080991117006307372) (lf 12550840467) (lf 12550840467)) (node (lf 1089990970954113170) (lf 1157516374705487908) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775538391) (lf 1107963581578444814) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1253401) (lf 8043618169236979400728) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 8043744288718243676218) (lf 16845873339) (lf 16845873339)) (node (lf 52232909905995) (lf 111057922768929) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243729007) (lf 9002776804577094483994) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8191210140627843072142) (lf 7896044218846057807900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548449) (lf 141296371245064) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 7748398197666958622728) (lf 14967070879) (lf 14967070879)) (node (lf 3490079) (lf 9076563787469136674854) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110510650499205) (lf 3539313) (lf 1126015363751723090) (lf 110510650499205)) (node (lf 846773498580123812) (lf 9371864816135868874792) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 1157509776696098838) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13577380161132188794928) (lf 9002704740385986658318) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907356971112272592904) (lf 7527109330774125920272) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622757) (lf 9371927869829187059758) (lf 12416622757) (lf 12416622757)) (node (lf 1098999269653364932) (lf 1157562554194542628) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710125068344) (lf 7231862349700968775702) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 3959676955) (lf 8043744270026546003992) (lf 3959676955) (lf 3959676955)) (node (lf 4094124061) (lf 9298086866831360507980) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 1157560358258262098) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 945840591525789722) (lf 1056889) (lf 1056889))) (node (node (lf 160532187676709) (lf 8043735265026314502172) (lf 160532187676709) (lf 160532187676709)) (node (lf 125907840344261) (lf 882794046778015752) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827033) (lf 6051171644292049518604) (lf 1827033) (lf 1827033)) (node (lf 3391789) (lf 945847188595556390) (lf 3391789) (lf 3391789)))) (node (node (node (lf 221199) (lf 3219847) (lf 221199) (lf 221199)) (node (lf 105015105904807) (lf 8043591158634331406380) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965263) (lf 141297311383574) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 7748380186566983991310) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1728659) (lf 9372080975723843518480) (lf 1728659) (lf 1728659)) (node (lf 12819292311) (lf 8855392017465150701620) (lf 12819292311) (lf 12819292311)) (node (lf 16577650899) (lf 1157562554328760358) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140459) (lf 7453367393773962166294) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 981886983952621714) (lf 7822131141761518780444) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980091037) (lf 9372062994310682837068) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 1126035157578367094) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 747687705345048612) (lf 3211529) (lf 3211529))) (node (node (lf 100617059377319) (lf 9371720695450234617886) (lf 100617059377319) (lf 100617059377319)) (node (lf 1753294) (lf 725164211797442572) (lf 1753294) (lf 1753294)) (node (lf 1990891) (lf 9076491715581447454732) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 882798992835510314) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 8855364991469339918380) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 882790198017556506) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618513076) (lf 882783599672721422) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1252047979033067543) (lf 7822194189957278826520) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639145) (lf 7896161326730020814902) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 1107978974740693025) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 9076536759274302636058) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 9297933718055750565916) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 9298276022413756923988) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 6125012661583527231496) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 9076707901557701165092) (lf 3227927) (lf 3227927))) (node (node (lf 12416524453) (lf 9150422816960100646942) (lf 12416524453) (lf 12416524453)) (node (lf 13490495625) (lf 141296640311308) (lf 13490495625) (lf 13490495625)) (node (lf 16712081609) (lf 7748398199865981878284) (lf 16712081609) (lf 16712081609)) (node (lf 3539279) (lf 1125993373519167530) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 882795696314450053) (lf 3539297) (lf 9076743951245441122378) (lf 882795696314450053)) (node (lf 59926403915789) (lf 9298239963929923944478) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 945844441963970574) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441399271468) (lf 675618016813301774) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 113811198713999) (lf 8043492064049366286352) (lf 113811198713999) (lf 113811198713999)) (node (lf 16308986039) (lf 8043618181331607306286) (lf 16308986039) (lf 16308986039)) (node (lf 7852433491) (lf 882795697723179044) (lf 7852433491) (lf 7852433491)) (node (lf 140204310421719) (lf 9076897040647423164430) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 84628054252200188107210760) (lf 9298059816646293913624) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 9150566947541339553850) (lf 12819325083) (lf 12819325083)) (node (lf 50033349713947) (lf 141300801060938) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243663423) (lf 7748515301152875118618) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 270361) (lf 9297996768450533867548) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 141304022384673) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 7453367386077380771848) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 882796793678037030) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110511187435657) (lf 3309941) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 6641611587432091074604) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322920488879407095882) (lf 1157516373765963798) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16846332147) (lf 6272631653468280750094) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724190736521) (lf 7896107262643771342864) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443154597) (lf 9298276001523035996206) (lf 16443154597) (lf 16443154597)) (node (lf 48934106587159) (lf 882796797234806822) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114393) (lf 7231871356900223533078) (lf 16712114393) (lf 16712114393))) (node (node (lf 102815008792731) (lf 9372026936926361485336) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 9298113888429124780108) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356763) (lf 141303619682412) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105593) (lf 1098962979259252762) (lf 2105593) (lf 2105593))) (node (node (lf 99517145063557) (lf 9298140883638609985564) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 1157540562082611208) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810649) (lf 7748272099076415275020) (lf 1810649) (lf 1810649)) (node (lf 3359031) (lf 91266847965222) (lf 3359031) (lf 3359031)))) (node (node (node (lf 614427) (lf 3375485) (lf 614427) (lf 614427)) (node (lf 7010555477762724118670) (lf 9371765739143089799212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 1157559254720086038) (lf 5436448785) (lf 5436448785)) (node (lf 136905641320629) (lf 9076545759876487626766) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5704687645) (lf 7379400274593406222360) (lf 5704687645) (lf 5704687645)) (node (lf 16577388695) (lf 9150566944242804670516) (lf 16577388695) (lf 16577388695)) (node (lf 14967038103) (lf 909820594022334506) (lf 14967038103) (lf 14967038103)) (node (lf 139105067163835) (lf 7748542320551616135190) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 6241361947) (lf 9150296715071022415900) (lf 6241361947) (lf 6241361947)) (node (lf 8523341883) (lf 9150666037728258162766) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 6051171642093026263048) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 7231889378995314442276) (lf 3375377) (lf 3375377))) (node (node (lf 12215238823) (lf 7379508364282998194206) (lf 12215238823) (lf 12215238823)) (node (lf 12101460473106039078920) (lf 747686058225090572) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876133) (lf 9076536751577721241612) (lf 1876133) (lf 1876133)) (node (lf 3342661) (lf 7748542331546732412970) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112711552966797) (lf 7379382255796850196496) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702697) (lf 8855392013067104190508) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 945844442769276954) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040562678857908) (lf 909805197302775822) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118207768879251) (lf 7379481339386699038744) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 9150666024534118629430) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 1157562554597195818) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 7453232287984164061210) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86440483642843358226989070) (lf 6862999529118679597084) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516153) (lf 9150666042126304673878) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 7748326140072920563720) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 9076743930354720194596) (lf 3424537) (lf 3424537))) (node (node (lf 1400875) (lf 8043699237328807100446) (lf 1400875) (lf 1400875)) (node (lf 1486237360290627659) (lf 1157560353560641548) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136355549839560) (lf 7453367388276404027404) (lf 136355549839560) (lf 136355549839560)) (node (lf 3277139) (lf 909834884116725828) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 40134926016521) (lf 3309933) (lf 1098989367538335818) (lf 40134926016521)) (node (lf 97318390292645) (lf 6641602578033813061672) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 78073983516686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 6051225688587089690638) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113261375783055) (lf 9297933711458680799248) (lf 113261375783055) (lf 113261375783055)) (node (lf 133053390700724) (lf 9371864819434403758126) (lf 133053390700724) (lf 133053390700724)) (node (lf 134705007206611) (lf 945846092506480676) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371822262) (lf 7231817313704694988822) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7969822190145161576584) (lf 9150503878454858579992) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550758555) (lf 9372026955618059157562) (lf 12550758555) (lf 12550758555)) (node (lf 104576584825608357357961242) (lf 1157562556744679498) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711701987074490430) (lf 9224254827052323602458) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319065) (lf 8043681221830785957916) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 725157614459142152) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 909801898767892488) (lf 778329) (lf 778329)) (node (lf 3162407) (lf 9224254833649393369126) (lf 3162407) (lf 3162407)))) (node (node (node (lf 900803498022609028) (lf 3408249) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 25841409253391) (lf 9371729710346070769708) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448463) (lf 882794047717539862) (lf 14027448463) (lf 14027448463)) (node (lf 16577880275) (lf 738668411462385678) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252850316) (lf 8043699229632225706000) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437260579666835849238) (lf 9371765743541136310324) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12617996333166656897046) (lf 945847192018108454) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 69827377979483) (lf 9076545764274534137878) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073885339) (lf 6346391615862070296604) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 9298122895628379537484) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 134151224066158) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 1107970178648227866) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631073957) (lf 6862945487022662680606) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 954875284611965060) (lf 1157559253780561928) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1777873) (lf 6124994649384040972300) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 1098969576329035814) (lf 3350935) (lf 3350935)))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697969049742) (lf 9371783753541599313964) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 1157562553255018518) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 7748398200965493506062) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 151738242203676) (lf 6862900447727854010392) (lf 151738242203676) (lf 151738242203676)) (node (lf 3825655833) (lf 9298276004821570879540) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 945849391041364010) (lf 5973401685) (lf 5973401685)) (node (lf 138005018534075) (lf 945838392368316438) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 121508719730829) (lf 7379454319987958022172) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341855) (lf 8043744303011894837332) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 7453124191697502322696) (lf 14832853205) (lf 14832853205)) (node (lf 3490065) (lf 9076563786369625047076) (lf 3490065) (lf 3490065))) (node (node (lf 97318121824421) (lf 9371765731446508404766) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270277) (lf 882794047046451212) (lf 14564270277) (lf 14564270277)) (node (lf 974959) (lf 7748380185467472363532) (lf 974959) (lf 974959)) (node (lf 3162443) (lf 9076707904856236048426) (lf 3162443) (lf 3162443)))) (node (node (node (lf 918828892453732493) (lf 5829873768000938803216) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686289) (lf 8855419034664868462636) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 88521021702170) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511223) (lf 9224281842053018107918) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615985488019) (lf 7527082313574408159256) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622809) (lf 9372080996614564446262) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 1157540566109143108) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245757) (lf 9002758790178584969242) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614550765582) (lf 9297969746852769595420) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 9372081014206750490710) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 7453223270889304653832) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 1125990074984284196) (lf 3440925) (lf 3440925))) (node (node (lf 129204361732267) (lf 9371864810638310735902) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 725164211931660302) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549610152) (lf 9076707888363561631756) (lf 136355549610152) (lf 136355549610152)) (node (lf 3424599) (lf 945863681269973060) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1196164) (lf 3318163) (lf 1107993268392411204) (lf 1196164)) (node (lf 128655344107691) (lf 9298113863140357341214) (lf 128655344107691) (lf 128655344107691)) (node (lf 128657491869899) (lf 1157516373229092878) (lf 128657491869899) (lf 128657491869899)) (node (lf 137454725709994) (lf 1125976880844750860) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 25840603766799) (lf 7822122127965194256400) (lf 25840603766799) (lf 25840603766799)) (node (lf 12550856885) (lf 9372026947921477763116) (lf 12550856885) (lf 12550856885)) (node (lf 981902380739747986) (lf 1157560354500165658) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8523800631) (lf 9224317870850037137422) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870386017198226) (lf 9371765728147973521432) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11585104751533025091610) (lf 9371864826031473524794) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 51133398278219) (lf 1157560357318737988) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606779068) (lf 7748398207562563272730) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191075032088930599054) (lf 7379535384781250838556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105535) (lf 9372063014101892137072) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 9224119709167897591816) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 765703203366191142) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188989886728962057) (lf 3457393) (lf 1108000964973789266) (lf 1188989886728962057)) (node (lf 97318390243469) (lf 8043618178033072422952) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 1157560353694859278) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 7748326143371455447054) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 7379517363785671557136) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094074917) (lf 8043735274921919152174) (lf 4094074917) (lf 4094074917)) (node (lf 990910679573217476) (lf 1157559255659610148) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13872528070710259515480) (lf 9002704744784033169430) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 50029859676187) (lf 9150539907251877609496) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548349) (lf 9372081006510169096264) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 1098993768604794962) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 9076707896060143026202) (lf 2105473) (lf 2105473))) (node (node (lf 1315079681447624741) (lf 8855355975473992138780) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521434181) (lf 747686057956655112) (lf 178126521434181) (lf 178126521434181)) (node (lf 729121) (lf 1125974681821495304) (lf 729121) (lf 729121)) (node (lf 3244331) (lf 9076707902657212792870) (lf 3244331) (lf 3244331)))) (node (node (node (lf 221197) (lf 3539321) (lf 221197) (lf 221197)) (node (lf 97318524510375) (lf 7600869300864496861228) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 1157536164975558678) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 6272640660667535507470) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 9150666003643397701648) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 8855355988668131672116) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038163) (lf 1157559255793827878) (lf 14967038163) (lf 14967038163)) (node (lf 1702428837122097210) (lf 765694407273168918) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 981871590655615122) (lf 7379409283991684235292) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980091061) (lf 9298239989218691383372) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 141304022384750) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567))) (node (node (lf 3691323431) (lf 7527046288075924013086) (lf 3691323431) (lf 3691323431)) (node (lf 14362984648) (lf 725157614727577612) (lf 14362984648) (lf 14362984648)) (node (lf 9445732885817342951584) (lf 693631315676971020) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522881) (lf 7453367404769078444074) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703087) (lf 9150503889449974857772) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 765700457674129434) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 9224137726864941989902) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 6641602569237720039448) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 8855355989767643299894) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 141298653577258) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034554964132026) (lf 7748371185964799000602) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 7527046286976412385308) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 9150666041026793046100) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 9224011622776840503304) (lf 16980353237) (lf 16980353237)) (node (lf 3326229) (lf 9224254832549881741348) (lf 3326229) (lf 3326229))) (node (node (lf 12416524455) (lf 7896044219945569435678) (lf 12416524455) (lf 12416524455)) (node (lf 1646729) (lf 1157540562351046668) (lf 1646729) (lf 1646729)) (node (lf 16711983305) (lf 9224119711366920847372) (lf 16711983305) (lf 16711983305)) (node (lf 3457357) (lf 93465871220778) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 11074117765) (lf 3473761) (lf 945866979670638666) (lf 11074117765)) (node (lf 59926403964965) (lf 9298140884738121613342) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 882794047180668942) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 7453160223793056235534) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105864873607183) (lf 6641539514444890226704) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 16308986037) (lf 7379508373079091216430) (lf 16308986037) (lf 16308986037)) (node (lf 1744981) (lf 765702099425329185) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 1098956382189502478) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1677910025) (lf 7527172385566955733016) (lf 1677910025) (lf 1677910025)) (node (lf 103916399583387) (lf 9298122885732774887482) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909905947) (lf 111059332333642) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243728991) (lf 9076563780872066908186) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1318945) (lf 8043618171436002656284) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 17247862817) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 765686710691774472) (lf 14967038159) (lf 14967038159)) (node (lf 3522847) (lf 9224137740059081523238) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92919001325701) (lf 3178869) (lf 135247849963628) (lf 92919001325701)) (node (lf 792728653582860428) (lf 7896161319033439420456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989720716) (lf 738678859641421846) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16174948529) (lf 9076491716680959082510) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849072140) (lf 8043618164838932889616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 9150666020136072118318) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269854716100) (lf 765703198936973345) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16712130805) (lf 7453223278585886048278) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107160603) (lf 9298140881439586730008) (lf 6107160603) (lf 6107160603)) (node (lf 8389107771) (lf 8043735291414593568844) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 1126015366369067090) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 9002956948562189631514) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 9371900838335818137628) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 1157532865501102088) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827025) (lf 6124958620587021942796) (lf 1827025) (lf 1827025)) (node (lf 3457325) (lf 9002956955159259398182) (lf 3457325) (lf 3457325)))) (node (node (node (lf 352271) (lf 3244411) (lf 352271) (lf 352271)) (node (lf 96218744414351) (lf 8855247897879028072492) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 88520753266710) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768852) (lf 747675610717143054) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 3557007385) (lf 5829873772398985314328) (lf 3557007385) (lf 3557007385)) (node (lf 16577454263) (lf 9298113875234985246772) (lf 16577454263) (lf 16577454263)) (node (lf 14430134423) (lf 882798990016725025) (lf 14430134423) (lf 14430134423)) (node (lf 140204713140443) (lf 7748515298953851863062) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1286173) (lf 7895918118056491204636) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 9372081008709192351820) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 1157562559697469558) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 747687705479266340) (lf 3260681) (lf 3260681))) (node (node (lf 100067236446375) (lf 7600842271570151194654) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646665) (lf 1157509776025010188) (lf 1646665) (lf 1646665)) (node (lf 16242262244) (lf 6125057699778824273932) (lf 16242262244) (lf 16242262244)) (node (lf 3227973) (lf 9002893906963499352106) (lf 3227973) (lf 3227973)))) (node (node (node (lf 95118293049477) (lf 5756068777307456864272) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703081) (lf 9298086849239174463532) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 1157532866709061658) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618382004) (lf 9002893891570336563214) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1252047979033116695) (lf 8855211858086892765208) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639129) (lf 9371900852629469298742) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 1107978977626996778) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084845) (lf 9224110711864247484442) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 34636696870927) (lf 9371720694350722990108) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 9372081013107238862932) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 6272586614173472079880) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 9224281854147646013476) (lf 3277079) (lf 3277079))) (node (node (lf 11342749833) (lf 9297996769550045495326) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 1098966829160628236) (lf 1663051) (lf 1663051)) (node (lf 16712081577) (lf 765688909849247756) (lf 16712081577) (lf 16712081577)) (node (lf 3162451) (lf 9076897056040585953322) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1122313) (lf 3178861) (lf 9224317903835385970762) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 9372026940224896368670) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59929625468997) (lf 88520216379406) (lf 59929625468997) (lf 59929625468997)) (node (lf 8523751535) (lf 9002686725987477143566) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198828687) (lf 7527028265980833103888) (lf 113811198828687) (lf 113811198828687)) (node (lf 16308953235) (lf 8043699246124900122670) (lf 16308953235) (lf 16308953235)) (node (lf 7852433477) (lf 1157532867380150308) (lf 7852433477) (lf 7852433477)) (node (lf 135805995245751) (lf 9224480000436622770190) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 828750302635278472) (lf 9371846792941266337816) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845889723) (lf 9298140900131284402234) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694811) (lf 1157559258209747018) (lf 67626072694811) (lf 67626072694811)) (node (lf 69826975227999) (lf 882790196742488090) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270353) (lf 9371783744745506291740) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 137449759055994) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 7748515291257270468616) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 882796793812254758) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110512261177481) (lf 3342709) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 7600842279266732589100) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 765694402843910166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 7231862345302922264590) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059465) (lf 8043681215233716191248) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675520925860) (lf 9372062977818008420398) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426915254295) (lf 1157532867514368038) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712114361) (lf 7453232285785140805654) (lf 16712114361) (lf 16712114361))) (node (node (lf 120407194837147) (lf 9298275989428408090648) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 9371900864724097204300) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 141303753916524) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 1107970178648211482) (lf 2105585) (lf 2105585))) (node (node (lf 99517413499013) (lf 9371927859933582409756) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 141296371859464) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810641) (lf 639588120148426764) (lf 1810641) (lf 1810641)) (node (lf 3506487) (lf 1098969576329019430) (lf 3506487) (lf 3506487)))) (node (node (node (lf 614443) (lf 3391869) (lf 614443) (lf 614443)) (node (lf 855780697969082534) (lf 7527109346167288709164) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 7583965257) (lf 1107974029086474262) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576213) (lf 9224119712466432475150) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 151736094523416) (lf 8043483061248158040088) (lf 151736094523416) (lf 151736094523416)) (node (lf 135802505322663) (lf 9298140896832749518900) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650839) (lf 909820591874850858) (lf 16577650839) (lf 16577650839)) (node (lf 139105067032763) (lf 909809595349286934) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280076) (lf 9297870667660967264284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 9298239990318203011150) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 6124958618387998687240) (lf 8389369933) (lf 8389369933)) (node (lf 3408145) (lf 7453250307880231714852) (lf 3408145) (lf 3408145))) (node (node (lf 1384489) (lf 7822230222052832739358) (lf 1384489) (lf 1384489)) (node (lf 1477229061658451976) (lf 1157516373094875148) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16443547845) (lf 6272640659568023879692) (lf 16443547845) (lf 16443547845)) (node (lf 3424585) (lf 909820590465564714) (lf 3424585) (lf 3424585)))) (node (node (node (lf 774704907479523460) (lf 7822104113566684741648) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702673) (lf 9150539918246993887276) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 1157540563290570778) (lf 185823237144659) (lf 185823237144659)) (node (lf 2023543) (lf 909805197436993550) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 7822203197156533583896) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622837) (lf 9372026953419035902006) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 909834887673495620) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 7748380193164053757978) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664234464075638292494) (lf 7379508363183486566428) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516145) (lf 9298239994716249522262) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 693629116653715464) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 9224317882944665042980) (lf 3490073) (lf 3490073))) (node (node (lf 3959791659) (lf 8855355976573503766558) (lf 3959791659) (lf 3959791659)) (node (lf 120410416455883) (lf 1157562552583929868) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549839528) (lf 882782500161093644) (lf 136355549839528) (lf 136355549839528)) (node (lf 3293523) (lf 909834884250943556) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 40134926082057) (lf 3342701) (lf 1107996566927294538) (lf 40134926082057)) (node (lf 97318390292621) (lf 7379508369780556333096) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 141296774529038) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856700463) (lf 6125012664882062114830) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113261375897743) (lf 9371720687753653223440) (lf 113261375897743) (lf 113261375897743)) (node (lf 133053122248850) (lf 8043708253324154880046) (lf 133053122248850) (lf 133053122248850)) (node (lf 134704470319301) (lf 1157540563961659428) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117028513516011702) (lf 7453178242589612261398) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 972878685320454280) (lf 9298077831044803428376) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845856939) (lf 9298276008120105762874) (lf 16845856939) (lf 16845856939)) (node (lf 104576584825608357357895706) (lf 115459526328402) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118619870) (lf 7748542322750639390746) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1319057) (lf 9150485866255372320796) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 725162012505718792) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 909801898902110216) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 7748542329347709157414) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900812294115631236) (lf 3424633) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 61026049810471) (lf 6715425585324827770924) (lf 61026049810471) (lf 61026049810471)) (node (lf 14966972619) (lf 1157532866440626198) (lf 14966972619) (lf 14966972619)) (node (lf 2023667) (lf 738668411596603406) (lf 2023667) (lf 2023667))) (node (node (lf 7674638256168252850312) (lf 9298077826646756917264) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437512784544570728470) (lf 7822257255745224917044) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 12618104422856315822102) (lf 1157540564095877158) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69827377979451) (lf 9224119716864478986262) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102815008776339) (lf 6420178592157042720796) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107357) (lf 8855419052257054507084) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 141303619682414) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 1125984577426145306) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284316102788) (lf 7379454321087469649950) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1026932878649892996) (lf 1107974028146950152) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2105561) (lf 675616917301673996) (lf 2105561) (lf 2105561)) (node (lf 3375425) (lf 1125991174495911974) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780147877691534) (lf 7527172396562072010796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027448521) (lf 738678859909857306) (lf 14027448521) (lf 14027448521)) (node (lf 136905641205973) (lf 765690009226657806) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 7379409281792660979736) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 9372080995515052818484) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 1157540564364312618) (lf 5973401673) (lf 5973401673)) (node (lf 138004481663163) (lf 6125057707475405668378) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 846764701413228684) (lf 8043537106642709839900) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325111) (lf 9150548947436481200212) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 7748272096877392019464) (lf 14832853197) (lf 14832853197)) (node (lf 3522833) (lf 7453367401470543560740) (lf 3522833) (lf 3522833))) (node (node (lf 101716168335525) (lf 7379535385880762466334) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646789) (lf 882782501436162060) (lf 1646789) (lf 1646789)) (node (lf 909351) (lf 747674511205515276) (lf 909351) (lf 909351)) (node (lf 3244363) (lf 945849387484594218) (lf 3244363) (lf 3244363)))) (node (node (node (lf 918828892453707908) (lf 6198808649475800924176) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686381) (lf 9298140892434703007788) (lf 16174686381) (lf 16174686381)) (node (lf 118211795902611) (lf 141297579835418) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 945833994321805326) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782145171) (lf 7822230218754297856024) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 8043681238323460374586) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 141300398391364) (lf 16711885001) (lf 16711885001)) (node (lf 139105067049149) (lf 9076545766473557393434) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 87421577519247) (lf 6863008536317934354460) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 9298239996915272777818) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 6272640657369000624136) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 9224480012531250675748) (lf 3473693) (lf 3473693))) (node (node (lf 129205167038635) (lf 8043708244528061857822) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173398221003) (lf 738668406630522894) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1117024664285675688) (lf 945832894944395276) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3359067) (lf 9002956971651933814852) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 9463472261) (lf 3375457) (lf 1126007667170328644) (lf 9463472261)) (node (lf 128655344124075) (lf 8043744273325080887326) (lf 128655344124075) (lf 128655344124075)) (node (lf 1679437) (lf 765690004797399054) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 6051207674188580175886) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789811215) (lf 8043483056850111528976) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282405011) (lf 9298276000423524368428) (lf 12282405011) (lf 12282405011)) (node (lf 1089988771796639890) (lf 1125988427864424474) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69826975031351) (lf 78072708431886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419859607) (lf 7379535382582227583000) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107371) (lf 8043708259921224646714) (lf 12685107371) (lf 12685107371)) (node (lf 67626206978131) (lf 1157562556342026308) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153060609204125884) (lf 765696606296424474) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8191210140627843104918) (lf 7527109337371195686940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548473) (lf 9372081028500401651824) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 7231889363602151653384) (lf 14967070927) (lf 14967070927)) (node (lf 3440927) (lf 765703203500408870) (lf 3440927) (lf 3440927)))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 1098993765584846930) (lf 84122371432581)) (node (lf 103915460010125) (lf 7822320299542938452008) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769924) (lf 1157562552718147598) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856946257) (lf 693632415188598798) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 26939175854089) (lf 9371765723749927010320) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852171301) (lf 8855419035764380090414) (lf 7852171301) (lf 7852171301)) (node (lf 1098999269854716114) (lf 1157560355171254308) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950812216) (lf 9076491721079005593622) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107144219) (lf 9298113859841822457880) (lf 6107144219) (lf 6107144219)) (node (lf 4094124085) (lf 8855365009061525962828) (lf 4094124085) (lf 4094124085)) (node (lf 121510733373595) (lf 1157559258746617938) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056895) (lf 9224281848650087874586) (lf 1056895) (lf 1056895))) (node (node (lf 160531650773029) (lf 9298077833243826683932) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 765686706262515720) (lf 178126521466949) (lf 178126521466949)) (node (lf 106390194915959185433296928) (lf 5534662810227242549260) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326251) (lf 9224281855247157641254) (lf 3326251) (lf 3326251)))) (node (node (node (lf 352269) (lf 3162491) (lf 352269) (lf 352269)) (node (lf 97318524510351) (lf 7822230229749414133804) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465229) (lf 945844442500841494) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 7231871352502177021966) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269907) (lf 9372026932528314974224) (lf 1269907) (lf 1269907)) (node (lf 135802102669479) (lf 9371864822732938641460) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068499) (lf 1107976778603741222) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702429936633724986) (lf 765694407407386646) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 981886983952629915) (lf 7526983236581629083676) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12684992669) (lf 9372026965513663807564) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 1157560360539963508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 7453232293481722200100) (lf 3383707) (lf 3383707))) (node (node (lf 3691372583) (lf 8043555122140730982430) (lf 3691372583) (lf 3691372583)) (node (lf 1687752) (lf 725162012774154252) (lf 1687752) (lf 1687752)) (node (lf 1925349) (lf 693631315811188748) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 7748515309948968140842) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112709673787525) (lf 3473791) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288702993) (lf 9298077842039919706156) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 1157518573057687578) (lf 14027432081) (lf 14027432081)) (node (lf 134705544077493) (lf 7453367389375915655182) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1252030385236410391) (lf 7379472332187444281368) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639513) (lf 9298077847537477845046) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 1098971778372239402) (lf 5973385241) (lf 5973385241)) (node (lf 9298289549712696230074) (lf 738675008532152346) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 17044242358287) (lf 8043555121041219354652) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 9298239993616737894484) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 6272568599774962565128) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 7748542328248197529636) (lf 3162391) (lf 3162391))) (node (node (lf 11342766217) (lf 8043618172535514284062) (lf 11342766217) (lf 11342766217)) (node (lf 14027399365) (lf 141296640294924) (lf 14027399365) (lf 14027399365)) (node (lf 16711983273) (lf 7231889365801174908940) (lf 16711983273) (lf 16711983273)) (node (lf 3490125) (lf 1098971775352291370) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13221601413) (lf 3490145) (lf 945866979804856394) (lf 13221601413)) (node (lf 59926403964941) (lf 9371927861033094037534) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 1157532865903755278) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441600868396) (lf 7748308128972945932302) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 96217938927759) (lf 6862900443329807499280) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936851) (lf 8043591159733843034158) (lf 16308936851) (lf 16308936851)) (node (lf 64327135158341) (lf 765702107411333156) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 1107963581578461198) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5972893719) (lf 7822320290746845429784) (lf 5972893719) (lf 5972893719)) (node (lf 138001394393243) (lf 9371909862027747311674) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909840411) (lf 141300801044554) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243728959) (lf 9224137733462011756570) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 270367) (lf 8855274910680699322396) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 17247879201) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 765686710825992200) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 7453367402570055188518) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110511187370117) (lf 3228021) (lf 1108019656671527022) (lf 110511187370117)) (node (lf 846773498580123788) (lf 9372026945722454507560) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 1157515274254319638) (lf 1695823) (lf 1695823)) (node (lf 140753663295664) (lf 9224065669270903930894) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 82209907429036952849072136) (lf 7527172381168909221904) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 9298239972726016966702) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 765703206922960934) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 738672809643114518) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738740763) (lf 9150666008041444212760) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 8855392030659290234956) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 1157562557281550418) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105599) (lf 9076743924857162055706) (lf 2105599) (lf 2105599))) (node (node (lf 95119098552453) (lf 8855419025868775440412) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 909815644542287880) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105567) (lf 6272532573176966791180) (lf 2105567) (lf 2105567)) (node (lf 3506477) (lf 9076743931454231822374) (lf 3506477) (lf 3506477)))) (node (node (node (lf 614415) (lf 3309947) (lf 614415) (lf 614415)) (node (lf 105015105904783) (lf 9150395803058917769260) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436448841) (lf 141297311399958) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 747675610851360782) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 5704491033) (lf 6198808653873847435288) (lf 5704491033) (lf 5704491033)) (node (lf 12282290327) (lf 9371900851529957670964) (lf 12282290327) (lf 12282290327)) (node (lf 135804116164759) (lf 882798996258062378) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067229403) (lf 882787997719232534) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1946378253) (lf 8043492070646436053020) (lf 1946378253) (lf 1946378253)) (node (lf 4228341807) (lf 8855392031758801862734) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 6124949611188743929864) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 9076545771971115532324) (lf 3326217) (lf 3326217))) (node (node (lf 11678318759) (lf 8043564129339985739806) (lf 11678318759) (lf 11678318759)) (node (lf 44535120437257) (lf 738678858970333196) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007269) (lf 6272631652368769122316) (lf 2007269) (lf 2007269)) (node (lf 3260741) (lf 9076680883258471776298) (lf 3260741) (lf 3260741)))) (node (node (node (lf 112710479093893) (lf 5829855753602429288464) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703057) (lf 9371873825534146887724) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 909815645750247450) (lf 1728595) (lf 1728595)) (node (lf 9150688575524852891828) (lf 9076680867865308987406) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 87421443301523) (lf 9297933715856727310360) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622839) (lf 9371909859828724056118) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 1157560355573907498) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366109) (lf 6272640667264605274138) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882915343) (lf 6862972507520915324956) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 9298140915524447191126) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 7231817306008113594376) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 945846088949710884) (lf 3326231) (lf 3326231))) (node (node (lf 11879653513) (lf 9371783745845017919518) (lf 11879653513) (lf 11879653513)) (node (lf 50033081294923) (lf 1157559254048997388) (lf 50033081294923) (lf 50033081294923)) (node (lf 16174882985) (lf 9002776796880513089548) (lf 16174882985) (lf 16174882985)) (node (lf 3195219) (lf 9224480015829785559082) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 22541666230281) (lf 3244397) (lf 111058057265226) (lf 22541666230281)) (node (lf 90673421238059478307651596) (lf 9298275992726942973982) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 141296774512654) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 9076473702282449567758) (lf 7584210991) (lf 7584210991))) (node (node (lf 95668115996815) (lf 6641602564839673528336) (lf 95668115996815) (lf 95668115996815)) (node (lf 16308986003) (lf 8855355985369596788782) (lf 16308986003) (lf 16308986003)) (node (lf 119311307530437) (lf 909817295487451172) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310192311) (lf 6051225692985136201750) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972865490711134344) (lf 7822338305145354944536) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001528610987) (lf 9371927876426256826426) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072629275) (lf 1107996569813041226) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634616894) (lf 9002893898167406329882) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319071) (lf 7527172387765978988572) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 725156514947497992) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 882780301137838088) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 9002893904764476096550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349415) (lf 8855220876281263800364) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448523) (lf 765700457405693974) (lf 14027448523) (lf 14027448523)) (node (lf 2007283) (lf 7453223274187839537166) (lf 2007283) (lf 2007283))) (node (node (lf 97316510998665) (lf 9150485859658302554128) (lf 97316510998665) (lf 97316510998665)) (node (lf 1499191) (lf 9372080992216517935150) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 909818394999078950) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 7748380190965030502422) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102814874558611) (lf 9372080980121890029592) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107741) (lf 8855401037858544992332) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 137449758998636) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 1125984577426128922) (lf 3187075) (lf 3187075))) (node (node (lf 125906229502117) (lf 9372026939125384740892) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 88519813742600) (lf 125908377182341) (lf 125908377182341)) (node (lf 2105565) (lf 639588120282644492) (lf 2105565) (lf 2105565)) (node (lf 3359035) (lf 1107976775717978150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 792729753094504590) (lf 8043618180232095678508) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5436416017) (lf 1157560354231730198) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028069) (lf 7231889366900686536718) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 151738242007064) (lf 9297861658262689251352) (lf 151738242007064) (lf 151738242007064)) (node (lf 135801968320663) (lf 9298239976024551850036) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1157536166317735978) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578791611) (lf 909809595483504662) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 121506572230797) (lf 9371657643955939688476) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 9372062995410194464846) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 6272532570977943535624) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 7748398213060121411620) (lf 3440913) (lf 3440913))) (node (node (lf 22542605918217) (lf 8043591150937750011934) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039078920) (lf 765700456734605324) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16443547813) (lf 7231871351402665394188) (lf 16443547813) (lf 16443547813)) (node (lf 3457353) (lf 909820590599782442) (lf 3457353) (lf 3457353)))) (node (node (node (lf 918820095555379332) (lf 8043465042451602014224) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686383) (lf 9298113870836938735660) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 88521021685786) (lf 185823505580115) (lf 185823505580115)) (node (lf 8523817079) (lf 9002920913168100835342) (lf 8523817079) (lf 8523817079))) (node (node (lf 118208171548823) (lf 8043564126041450856472) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 9298276005921082507318) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 1157536168062566468) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672121417788) (lf 747682207786909722) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614550798358) (lf 7527082315773431414812) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499761) (lf 9372026971011221946454) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 693629116787933192) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 90167336337444) (lf 3375389) (lf 3375389))) (node (node (lf 1342104577880981547) (lf 9150503881753393463326) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 129206509478091) (lf 725162012908371982) (lf 129206509478091) (lf 129206509478091)) (node (lf 131956697792680) (lf 7748542315054057996300) (lf 131956697792680) (lf 131956697792680)) (node (lf 3342675) (lf 9076707919149887209540) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1188972293469110281) (lf 3285391) (lf 1126010965705211978) (lf 1188972293469110281)) (node (lf 103915460059301) (lf 7379517376979811090472) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 1098966829294845966) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 6272586617472006963214) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 8043564121643404345360) (lf 1187857) (lf 1187857)) (node (lf 133053390684306) (lf 9150512897748741242926) (lf 133053390684306) (lf 133053390684306)) (node (lf 134704738771141) (lf 141298250907684) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371592886) (lf 7748326147769501958166) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1269787) (lf 9371864807339775852568) (lf 1269787) (lf 1269787)) (node (lf 16845856923) (lf 9372080998813587701818) (lf 16845856923) (lf 16845856923)) (node (lf 121510733439179) (lf 141301337915474) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099733975230) (lf 909811794372542490) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 7822338307344378200092) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1157507576733286408) (lf 46734412161093) (lf 46734412161093)) (node (lf 761945) (lf 9076707886164538376200) (lf 761945) (lf 761945)) (node (lf 3309863) (lf 909818391442309158) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900812294652502148) (lf 3449251) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049810447) (lf 6862999537914772619308) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197967) (lf 909809593067249686) (lf 13893197967) (lf 13893197967)) (node (lf 16846315731) (lf 9002749776382260445198) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252833928) (lf 9371864802941729341456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 8043618184630142189620) (lf 12416639143) (lf 12416639143)) (node (lf 14564384979) (lf 141298385125414) (lf 14564384979) (lf 14564384979)) (node (lf 68727731871803) (lf 7231889371298733047830) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120407194820755) (lf 6641539521041959993372) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091067) (lf 9298140910026889052236) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 135250735710318) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3449251) (lf 9076897047244492931098) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682362613892) (lf 8043537107742221467678) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1026937276696404100) (lf 1157560353292206088) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1777825) (lf 6125012663782550487052) (lf 1777825) (lf 1777825)) (node (lf 3408193) (lf 9076897053841562697766) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 7822338316140471222316) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 1157515274522755098) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 765690009360875534) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 30238650343447) (lf 8043492068447412797464) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 8043618185729653817398) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 141298653560874) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501134042) (lf 6272631660065350516762) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 990895282853224602) (lf 6641602571436743295004) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 8855419056655101018196) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 639585921125171208) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 7748515306650433257508) (lf 3178773) (lf 3178773))) (node (node (lf 92919941079177) (lf 7527109338470707314718) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 1157532865769537548) (lf 13490495625) (lf 13490495625)) (node (lf 974887) (lf 747674511339733004) (lf 974887) (lf 974887)) (node (lf 3260747) (lf 945849387618811946) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7527046286980976582788) (lf 6862891436130552741904) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879653521) (lf 9371927868729675431980) (lf 11879653521) (lf 11879653521)) (node (lf 120410819158163) (lf 1098966830100152346) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 945833994456023054) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782210711) (lf 8043591147639215128600) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624059232299) (lf 8043699252721969889338) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564270233) (lf 141300398407748) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975708) (lf 9224119719063502241818) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 105014032031887) (lf 7379517370382741323804) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564857) (lf 9372026973210245202010) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 7231871349203642138632) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 7231889380094826070054) (lf 3490077) (lf 3490077))) (node (node (lf 129205167055019) (lf 8855364983772758523934) (lf 129205167055019) (lf 129205167055019)) (node (lf 119860593524939) (lf 738678859104550926) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846250187) (lf 76973196804108) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 9224317900536851087428) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 11074084997) (lf 3408225) (lf 9076897070334237114436) (lf 11074084997)) (node (lf 1417261) (lf 8855419026968287068190) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 765700456868823054) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930605) (lf 6124994650483552600078) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863553039) (lf 9371648630159615164432) (lf 43433863553039) (lf 43433863553039)) (node (lf 16308953269) (lf 9372062976718496792620) (lf 16308953269) (lf 16308953269)) (node (lf 1089990970819895442) (lf 1157562553523453978) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672243) (lf 1098956382189486094) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 963870386419851410) (lf 7822257240352062128152) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107355) (lf 8043735281518988918842) (lf 12685107355) (lf 12685107355)) (node (lf 67626206978123) (lf 945866983227408458) (lf 67626206978123) (lf 67626206978123)) (node (lf 2089087) (lf 765696606430642202) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 7822257242551085383708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 9372081032898448162936) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 7453250292487068925960) (lf 17114587355) (lf 17114587355)) (node (lf 3473695) (lf 9002776811174164250662) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92918464454789) (lf 3506545) (lf 1108000964973805650) (lf 92918464454789)) (node (lf 6936768500368374268044) (lf 8855355982071061905448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 725164212468531222) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577380161132323012656) (lf 693632415322816526) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82208726765350394861289480) (lf 7379535378184181071888) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11363716799950966136868) (lf 9298140893534214635566) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1098997070630109380) (lf 1125990077601628196) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872528070710259286072) (lf 9224065673668950442006) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50031738724379) (lf 9371900836136794882072) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 9150512914241415659596) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139035) (lf 1108000967859552338) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 945840591391571994) (lf 1056893) (lf 1056893))) (node (node (lf 160532187643941) (lf 9371864809538799108124) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 765700456466169864) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 5682236762817187397644) (lf 1827037) (lf 1827037)) (node (lf 3375405) (lf 945847188461338662) (lf 3375405) (lf 3375405)))) (node (node (node (lf 614413) (lf 3187075) (lf 614413) (lf 614413)) (node (lf 97318524477583) (lf 7896017206044386557996) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465225) (lf 88520753250326) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 7453232281387094294542) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 9298275985030361579536) (lf 14161240211) (lf 14161240211)) (node (lf 12819292327) (lf 8043735278220454035508) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631447) (lf 1157560355305472038) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140467) (lf 9076563778673043652630) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 981886983818403986) (lf 7600770212876601507868) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091053) (lf 9298276018015710412876) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1157562559563251828) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7748380198661611896868) (lf 3178761) (lf 3178761))) (node (node (lf 1324087980348211239) (lf 9297933719155262193694) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1753288) (lf 1157507577001721868) (lf 1753288) (lf 1753288)) (node (lf 1990885) (lf 9002704739286475030540) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 882798992701292586) (lf 3178821) (lf 3178821)))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 9371864818334892130348) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 882794047985975322) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513108) (lf 7748515294555805351950) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1252047977422454807) (lf 7527046284777389129752) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639157) (lf 9371864823832450269238) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 1157559256062263338) (lf 8120901705) (lf 8120901705)) (node (lf 9372076526007534436538) (lf 738675008666370074) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 34636696870935) (lf 8855211860285916020764) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 9372026969911710318676) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 7453160220494521352200) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 909817292064899108) (lf 3211543) (lf 3211543))) (node (node (lf 11879653541) (lf 8855274911780210950174) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 88520082178060) (lf 14564270277) (lf 14564270277)) (node (lf 15369576617) (lf 7453250294686092181516) (lf 15369576617) (lf 15369576617)) (node (lf 3457359) (lf 1107978974741250090) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 13221798021) (lf 3514795) (lf 9002956974950468698186) (lf 13221798021)) (node (lf 33538124849165) (lf 9150666011339979096094) (lf 33538124849165) (lf 33538124849165)) (node (lf 59929625469003) (lf 909815644944941070) (lf 59929625469003) (lf 59929625469003)) (node (lf 1639371844329504812) (lf 675618016679084046) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 113810124972175) (lf 7379409277394614468624) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550856851) (lf 7600896323561772761134) (lf 12550856851) (lf 12550856851)) (node (lf 5704933445) (lf 1157518573728776228) (lf 5704933445) (lf 5704933445)) (node (lf 136905775308983) (lf 1125977980356378638) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5973155865) (lf 8043681219631762702360) (lf 5973155865) (lf 5973155865)) (node (lf 12819325099) (lf 8855419042361449857082) (lf 12819325099) (lf 12819325099)) (node (lf 67626072694859) (lf 111061479833674) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243663455) (lf 7453367395972985421850) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 270365) (lf 9150422815860589019164) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 141303753916449) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 9076563770976462258184) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 7748515307749944885286) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92919001391241) (lf 3277173) (lf 1126035154961088622) (lf 92919001391241)) (node (lf 846771849111306380) (lf 9372080988917983051816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556239) (lf 747686058896179222) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577896691) (lf 6125057700878335901710) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849055752) (lf 7822320286348798918672) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 9372026949020989390894) (lf 16443220149) (lf 16443220149)) (node (lf 65426915254355) (lf 1157518573862993958) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130745) (lf 6272640665065582018582) (lf 16712130745) (lf 16712130745))) (node (node (lf 87421711769747) (lf 9298239960631389061144) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389107765) (lf 9150539935839179931724) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 17247879276) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105597) (lf 84669778198554) (lf 2105597) (lf 2105597))) (node (node (lf 125905692598437) (lf 9150566931048665137180) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 945844441561317384) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 7453124193896525578252) (lf 1826977) (lf 1826977)) (node (lf 3391797) (lf 9224317884044176670758) (lf 3391797) (lf 3391797)))) (node (node (node (lf 352283) (lf 3342715) (lf 352283) (lf 352283)) (node (lf 105015105872015) (lf 9371756731943835041836) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 1098966829831716886) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 9002758783581515202574) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 5704687641) (lf 6862891440528599253016) (lf 5704687641) (lf 5704687641)) (node (lf 16577388711) (lf 8043744285419708792884) (lf 16577388711) (lf 16577388711)) (node (lf 16577716439) (lf 1157532867782803498) (lf 16577716439) (lf 16577716439)) (node (lf 139105067163867) (lf 9002893895968383074326) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 4093878299) (lf 8855148809891132719132) (lf 4093878299) (lf 4093878299)) (node (lf 4228341791) (lf 9371927887421373104206) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 630578722004631560) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 9224119724561060380708) (lf 3244303) (lf 3244303))) (node (node (lf 12215189671) (lf 6862999530218191224862) (lf 12215189671) (lf 12215189671)) (node (lf 48933166948361) (lf 1157515273583230988) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876165) (lf 738667312084975628) (lf 1876165) (lf 1876165)) (node (lf 3293509) (lf 9224254835848416624682) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112711552835717) (lf 6862873421732043227152) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702701) (lf 8043735273822407524396) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 1157536165243994138) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298262528114529304756) (lf 7748542316153569624078) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100615582834835) (lf 9371720692151699734552) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622761) (lf 9298140897932261146678) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 1125993376136511530) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366077) (lf 7231871359099246788634) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52231030431771) (lf 7379481341585722294300) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 9371927891819419615318) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 7453178234893030866952) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 945846089083928612) (lf 3408153) (lf 3408153))) (node (node (lf 6789194545579406164104) (lf 8043681222930297585694) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6107537483) (lf 1107974028415385612) (lf 6107537483) (lf 6107537483)) (node (lf 16711753897) (lf 9076563773175485513740) (lf 16711753897) (lf 16711753897)) (node (lf 3227987) (lf 7748542345840383574084) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 40133852274697) (lf 3260781) (lf 1107996566927278154) (lf 40133852274697)) (node (lf 90673421238059478307602444) (lf 9372080983420424912926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 88520216395790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574799) (lf 9224047654872394416142) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113260302041231) (lf 7379472327789397770256) (lf 113260302041231) (lf 113260302041231)) (node (lf 102266796671122) (lf 9298077843139431333934) (lf 102266796671122) (lf 102266796671122)) (node (lf 121510330785989) (lf 1157536165915082788) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371822294) (lf 6272586621870053474326) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 972878685320454294) (lf 8855355973274968883224) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001528610971) (lf 9298239979323086733370) (lf 138001528610971) (lf 138001528610971)) (node (lf 104575551798932480008470554) (lf 1157560357721391178) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138711704186097745982) (lf 9076680874462378754074) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319069) (lf 7896107269240841109532) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 1157502079175065608) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 7748542312855034740744) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 9076680881059448520742) (lf 3326245) (lf 3326245)))) (node (node (node (lf 756688309946753156) (lf 3375481) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 61026184060967) (lf 9297942734051098345516) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300559) (lf 1157518572789252118) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846348531) (lf 7748371179367729233934) (lf 16846348531) (lf 16846348531))) (node (node (lf 114908697043081) (lf 9298059812248247402512) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 7822239241346715402292) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856315822162) (lf 1157536166049300518) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056315) (lf 747680008897871894) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603027) (lf 6198817663272125448220) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107381) (lf 9150548943038434689100) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 141304022384748) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 1098962979259269146) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565637) (lf 9372080982320913285148) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964864197) (lf 141296371875848) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810593) (lf 9076437672385918910476) (lf 1810593) (lf 1810593)) (node (lf 3522875) (lf 1125991174495895590) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1946296333) (lf 3473789) (lf 1946296333) (lf 1946296333)) (node (lf 855780697969082510) (lf 9297996777246626889772) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 7583965201) (lf 1125988427595989014) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 7453250295785603809294) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 151738242203672) (lf 6198817661073102192664) (lf 151738242203672) (lf 151738242203672)) (node (lf 9076653869361651826838) (lf 9372026952319524274228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 945849385739436065) (lf 1777753) (lf 1777753)) (node (lf 140204578660539) (lf 9076707893861119770646) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 121508719730843) (lf 6862945485923151052828) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341871) (lf 9372081009808703979598) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 7231763262812585050120) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 765702103988781092) (lf 3457297) (lf 3457297))) (node (node (lf 10920724719606218129416) (lf 8043600158137004769310) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399365) (lf 1157518572118163468) (lf 14027399365) (lf 14027399365)) (node (lf 15369543845) (lf 7453232280287582666764) (lf 15369543845) (lf 15369543845)) (node (lf 3539273) (lf 9002920928561263624234) (lf 3539273) (lf 3539273)))) (node (node (node (lf 918828891648401540) (lf 9371630615761105649680) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686313) (lf 9371900847131911159852) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 141297579819034) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827109511255) (lf 9076707889463073259534) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782161559) (lf 7379508360984463310872) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622825) (lf 9372062982216054931510) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 945863684692525124) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 747682207921127450) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614550798350) (lf 8043591149838238384156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056817) (lf 9298276023513268551766) (lf 1056817) (lf 1056817)) (node (lf 6376054863) (lf 9224065665972369047560) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 1107975676206366756) (lf 3391773) (lf 3391773))) (node (node (lf 102816082665643) (lf 9298077834343338311710) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314784459) (lf 1157507577135939598) (lf 129207314784459) (lf 129207314784459)) (node (lf 136354744303784) (lf 909804097925365772) (lf 136354744303784) (lf 136354744303784)) (node (lf 3359063) (lf 9224281871739832057924) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1188989885655154697) (lf 3408241) (lf 9076897073632771997770) (lf 1188989885655154697)) (node (lf 95119232770189) (lf 9371765736944066543656) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 1157559254183215118) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735087) (lf 7231817309306648477710) (lf 8523735087) (lf 8523735087))) (node (node (lf 9346855575561) (lf 7379508356586416799760) (lf 9346855575561) (lf 9346855575561)) (node (lf 133053390700690) (lf 9298086850338686091310) (lf 133053390700690) (lf 133053390700690)) (node (lf 134705007206597) (lf 90170758905892) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050111280234678) (lf 693636813235109910) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 2080612379) (lf 7896161310237346398232) (lf 2080612379) (lf 2080612379)) (node (lf 138001260044443) (lf 9371864833728054919240) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139091) (lf 115459526344786) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061709118423230) (lf 909811794506760218) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 29140078370853) (lf 7896125283639350624284) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 725164211529007112) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761937) (lf 945830695921139720) (lf 761937) (lf 761937)) (node (lf 3424553) (lf 909818391576526886) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900812294652559497) (lf 3473785) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 61027123585063) (lf 7379508371979579588652) (lf 61027123585063) (lf 61027123585063)) (node (lf 14966972559) (lf 909815645481811990) (lf 14966972559) (lf 14966972559)) (node (lf 2056435) (lf 9076536752677232869390) (lf 2056435) (lf 2056435))) (node (node (lf 10403111059) (lf 8043708236831480463376) (lf 10403111059) (lf 10403111059)) (node (lf 12416639127) (lf 7822320306140008218676) (lf 12416639127) (lf 12416639127)) (node (lf 16577667287) (lf 91270270533670) (lf 16577667287) (lf 16577667287)) (node (lf 69827243499579) (lf 7453250300183650320406) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120409073901723) (lf 6715326497336932417564) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 9371927886321861476428) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 141303753916526) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 9224480007033692536858) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049348) (lf 6641602572536254922782) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276964839556) (lf 1125988426656464904) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2105553) (lf 6272586616372495335436) (lf 2105553) (lf 2105553)) (node (lf 3440961) (lf 9224471006431507546150) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719401) (lf 8043699245025388494892) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 747686059164614682) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 9002776797980024717326) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836387863) (lf 7379454317788934766616) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 9297996782744185028662) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 93465870680097) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134010) (lf 7231862351899992031258) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8117414157133615939724) (lf 6862963500321660567580) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 9298140914424935563348) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 639585921259388936) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 882795694300626980) (lf 3277077) (lf 3277077))) (node (node (lf 11342766245) (lf 7600896314765679738910) (lf 11342766245) (lf 11342766245)) (node (lf 1712329) (lf 909815644810723340) (lf 1712329) (lf 1712329)) (node (lf 16712081637) (lf 9002758782482003574796) (lf 16712081637) (lf 16712081637)) (node (lf 3293515) (lf 9002956957358282653738) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1171471) (lf 7379400270195359711248) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 9150666019036560490540) (lf 16174686377) (lf 16174686377)) (node (lf 133605361377491) (lf 1157559254988521498) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 9002956941965119864846) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 819742003801809042) (lf 9297969744653746339864) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 67623924883483) (lf 8855355991966666555450) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711884953) (lf 1098986072023400516) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606975676) (lf 7231889373497756303386) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 122606218076303) (lf 8043600157037493141532) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 9372081016405773746266) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 7453232278088559411208) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 7453250308979743342630) (lf 3522845) (lf 3522845))) (node (node (lf 102266259734699) (lf 9371873817837565493278) (lf 102266259734699) (lf 102266259734699)) (node (lf 128656686547147) (lf 738668412871671822) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846250155) (lf 1098955282677874700) (lf 16846250155) (lf 16846250155)) (node (lf 3490139) (lf 107759522381892) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p35136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc894c6350ccd448e88a85e7224234c457680130e5a16fc2dd85b5072e0e441d384250236128c48186330216172c62483f521d94486396873115ee1cbc57c85bb0b6a190c3228aeb074e12aa88acaed00261cb43998af30e5e2be42df85bb0b6a181c8968a51221a229488a842b00aa01c44c0911d15d6448489489d8a2432bb4009872d0e622bdc2dd8397072213ac89349d98e5e1cb457c83350aae1ccc579845704da064c3988af70e460e5c4ec511d8e5e1cb457c83350aae1ccc579845704da064c3988af70e460e5c32284e313b31aa441c883b0e761cf43bb87551012054c05585a5023a05b403f90df13b14456396873315e61cbc57c860714a22bb400985bb0b6a0e5c1c8838b074e2bac08d8903019a44525dcc72d0e662bcc3978af90c0a2f9402d8ca313012bb6396873115ee1ccc579872f15f216fc2dd85b5225e181c3028a5115ce44b45dc9123085601540348071114a26040c9826d0aae0cd488e87530e761ddc0a99121094613742758aed120611ec8359124a25b1cb43988af70b760e5c1c882e5225a449e08d890297731cb43988af715d6138c3978af90c8a1ccc579912f0c0a2b9c3038a510e460e541c586a910761cf43aa9127221a2ee445285cd04da19c488e9131a1fa08c2893c72d0e622bdc57584e30e5e2be432287230d5220ec39e87550e662bcc897860515ce181c52885bf0b6a449c88e83e90855447602a8069114a064c88e512f87c62eca896c2e305ca287c01a8902a2571aa4894c6430955449e135826d143e00cc45251258b760e5c1c8811aa2471cb43998af30e5e2be41d38ae70c0a0fa45d95121823a1cb43988af70e662bcc3978af90e4616fc2dd85b5072e0e2c255815d0c8626043549113029a20ec30386050e7a29445738755085601a4452911f84da447622b80aea2370e9c251511984da115c3145117865e1bda88ac98100e20582889c3350aae1aa437b91119072443e42a8852a21b16fc1cb839500d202f2885d1070749442639887330be50e7e1cf91078fa244163cb81a8a2071e54880c8030f9d43fe2ab833502a543f60d585f2a1f7031419050f982ba43de0628002a1e733745f282091939328e2da8397071605825f6cca318fe2fb439685b507160e5c0af814d1301328e39685b5072e0e441c581611302000c87982b3194643d618c8296a1e71cb42dd8397072241440038aeb023603344814ca399ce2fb439683950716328c113820914a143c631f831d018a0a7a823c5d50c6a411a877c7990e8f211c3a350ed89960f22875c0c7000543a60ee81cca1cf0a940d450e58a1e11d2871c1d30be5438639685910b8542ae13b81ab2155437e1c185ad030d43760cb815ca1b7065c0ae8135826a000a86cc5d1037543462d290d1101143562d290d50e29435e2d2908521ab217440250d38682065c09b815ca193065c2af90c8a1a31cf441d86a6a19f065c19d835b073142ee85d853ca19b17440de50cb84de08b2864c5850b85431e27a84a4a17b161486190bc97bb2f645ee8398a18b0e9c2b08426a18715642ad83bea1831ef41bc50bf853a190431a84a4a17b116c1ec85c2a177120c242863d0a8142e60f082d6a16f0b5c85ac63b053942ce31b8696901b137440650b18e862042857c73d107520362d2877710aa201a109c37904261ef43f2c8550f511d063a0880d0b491eb62a9860b042e10643d6880f0fc942b61bc90850f76217642f885c8ecf21243b350ab83a207ba7b9cf730a223daa854cc9319220e62853c5cf07794296189863f058e0a62851c313058e18fc14f4bcd979e2f341cc4ca7994e32a41cc50a1833242442dd8398a13f18dc2e5509d867e09dc1cc41138332044a0c0c1950301426e2b38704a13306540cc88d6a12f32b46578398a12b0fd42e55045a08a1d9a849cf690bb23d9a08cc19909fa0462848c1990231423e0ca835f030142362ff85caa11718042e5474f906a1d3a844c6010805421e2ff90868f6b217c3da50878636081238cc7250afa1c62842c7250e31420e42a8776a1031c9c395860ca0ff215440f507d8fde212e41a884aa0f70f6c1e15079843e01ca83bc5d50b9541d631d85ca8fef217c3fb47f388ea1fcc32787371061204e42388128ed720743b550738e661cbc3968b570c322d4a838c72f146e2a5a604c23b04823022837c7330e5e1cb455a8aaf0c0a2a62836c5b50b5a0324062853ea0d716fc2da8003001241a6002842a8f4b0e541c5800f001a08c239cc7390f49419e3188666a0b70024001504590921fb23edc8350fb540ee822872f0e5a416c2e386df063640ea832c1a70f2f1ce43cb505ba08a416a831c63f0b95416e82d85caa0c3003421083bea0bf413c3f5475d908e1d7282ec8030fe51fc640e87f0a0b718dc81a505987b617c282bcd45091a340a82ac00d0005414e0a680d8a0a316ec2da800f09551e36423878ca08f1cc439782b10cd128de399872f208e28da3efc8030fbd413e42387c6a09b1cc439684c90d2d412e064829ea0930e9c21250478e661cbc304860b155928de51b8605146941162ff903aa08703040015041800a000a81fc20b194140f62f885f307d207ba81dd03b0bb631ea81dc04f0bb6338a3d1c8350f4540e62e490378996122281ac5dd0bb634fa819c6090c162dea3cdc8490f3540c6626823b186d) (ReplayFast.packedGroup 6 0x2ecc0b089a700b222f401380290bf119ae03e80670e621cb45a4872f16961ccc5a287230b760e5c1c88055000a2ae45d98b890236181c48e8a6709d60b9403186a9117a210c1368457015e06d63a1875a80fb019c398872d16921cbc5a58733168a1c8c2dd839707220e2c00981b50236247427582e500fa22f4031806114ce269c30391130196190c528407d8e621cb45a483970722004c2dd81b50236247417284eb0322003402a807d14521cbc5a58733168a09b422b8017163e179c3358a6700d6269c19a873701962b1239bc38b072a019c114872d0e622d2439183910566190c31a86a90b9620ec0fc81fb0e7a2a6458187bf069a0de2335c7230c0e085c3148cfb10420e8439e87cf10761cdc35487950c8e069a0dac01307220e54033872d00fa28a40f7872f16961ccc5a285bf0b6a0e5c1c58231017a299c45e860721e62f9402c809f134e30540af824b03fe04c404a407d80261cb42df85bb072e0e541c8807d017a22f400a8ae680fb1cc43968b4905c6074c00980670e5e2d2c3998b450e4616ec1cb83910716046c48e85f309d600542e688bd0566018c0308ac514ce269c32386072225019e03e800b00ce436433580670e621ccc0da466b80ce01f400590cc80cf01f402a819d0e5a1cc43978b4b0e662d143918067163e114c10b8a67035e17c2153c7310e5e16ec2da86690cd618cc251421784ce181c19982170c5241fc3d4406780fa01540ce872d0e5e2d2c3998b4500ce004c01988bd032609b422b80af0ea61cec3d482a7158a06ac53386070666085a153c72d00ce00d448e8033117a1cc45a4872f1696191c153406780fa002c396873116921cbc5a585bb0b6a019c3218645166612940b9c0c90005019e03e800b0e5a16ec1cb83910f5e22f403389a700f606ac56280cb15cd019e2df8395072e02ec03f807d00aa0674396872f16961ccc5a287230b7616d41c8838b00ce299c133860706662e2c5d982170f4e1eac3a2873f0f02215c08d815d0dee2474085811d0b2e31240b9817b13f11ebe03e800b013a1ebc0d580768f5f1cb42dd839707222b1457382a78e621cb45a482df0e5e2d2c197807d001606742da83970716032c4d3815d15ee1cec3d782a695ef1cc43968b4905be1cbc5a5832f0e662d1413681930e461ef41bc813500062c0c097834f13f12bce2df8397072a00cc05e407d8e5a174439887330b6a0e5c1c58161134e01f42f94ae78236247203ec72d15ce2b143978b4b0e662d142df8397072a06ac0d881eb14ce02f403e88bc95db1744399873103be17ca573d0470e5a1cbc5a587311692191c2e887330e6217cc0ef8cc30bb634ea0dac1b50be52b861d0910303492ae6398872d16921cbc5a583910716190c3238a5185662b12411c73f1045276658186bd167d260600582b292070e541c5800303662296002823080fb052c103860700b201f45f247d58e661cc42f980350be119c641287d48cd719c42e3866a883318ec34c40718016000a034c7330e621cbc39687230b7616d457c8af315ee1064570845309ce01c44c0806914a2099c303862910421cf43e988a515ce0f52452cab900aa1cb44ec890308322b842df8397072a004c00b80bd11492ae6396873315e6106457084530e622bdc3978af900d22944303872304ce18a440f873b0f522604698864715720ccc1c8838b042e17ee0ce82b280d31cb44c0873115ee10643978af907220e2c034864715720acc3998731036a06ac2fd4ae7873612aa034c72d0e622bdc4ec890305ca26043998af308322b8427384530e5e2be439185bf0b6a34c43548605107e2b9c39f87d515da0f54034839b08552bb639689d9120610645708013002e44344524aeb8186000a4ecc9d9130201c42dd85b509561e9450f49d9930201c4396873315e61cc457b872f15f216ec2da839707220e2c52886071a62191c55c84ab0566046c2e7800903d606ea4c0c7330e62106488a406980aa1cb43998af30e622bdc20c8ae109ce114c39182e50d5220ec39e806903221d544c08067114a09b4057406980aa1cb43998af30e622bdc20c8ae109ce1cbc57c87232226276430288a500d22b9a50fc5bb072e0e44821811680e31cb43988af708321cbc57c8aeb0c8a01c48538001001a449c5f640718e5e1cb457c873115ee2bac322873315e6106457085bf0b6a0e441c58aed15ce10ac02a91271a62181c528806900e222944c0911d05c60b7c5dc8a1ea24f1ccc39891158b9a17c2576c605073a33ea20cc72d0e622bdc3998af30e5e2be488a8ae70c0a106457586451a621f8c67d85cd0cce18cc2478d1c8fc71cc439785d322511066893839b0e5a1ccc579911515ce113c3978af90c0a154c3988af70e460e441c58aed00aa10643f087e30e761cfc40f88570c520dd4133826b0dee294450f86430c8e2ee655c81ab05652bb6396911515ce2bb400985bf072e0e5405e8bb91149449e57680130b761cb43998af30e5e2be488a8ae70c0a16d41cb83910236128c481810b1892030c891c4cb0205445639987310b7616d488a9123074e17cc2e684aaa2471cb43998af3222a287c57680130e5e2be42dd83970722448c3038a51221a229400a9126a25b01bc00151238e5e1cb457c873115ee2bac3228d310b9a44b2890c0bf0005445688a91211a62179c891912d8e62)) (q (ReplayFast.packedGroup 6 0x6ac02c8a8284bb1ccc39685bb072e0e44066825c84c31cb439985bf072a0e5c09b80bd118a16ec1c88b97002e097608d8930846f2bb439687330b7e0e541cb8137017a2314052873b0fc21ddc3978b85066a155c0c785b50b5a08dc1cd83a700ce016c228815317a6105c08e903b07d62fcc2a08b02846f16ec2da904709550296397872d0e662e1419a818f026e1cc45c187230b7e16ec2da8397072a1dbc41c80a515ae08dc49884eb05ca044400980cd017a2d9c4628015002e28b4590825d033a06ac5418059225609941cd83a700ce11443d6425d8e460e441c58260846f16ec1cb8391022e04dc39687310e6616fc1cb8395046e231405e802f006217e211bc72d0e621ccc5c1823716ea0b6c171825d14590b6e3968733014a2b5c11b8b750e5a1ccc39188390e622e0c26e85bb072e0e441c5811b143e001c130c2b30c861aa212ec397072216ec08d872d0e621ccc5c184dd100e1cbc5c28557031e1c8c01a802b164211542d2857b142603b400142378e5a1ccc3de872f170a0cd40c7873117061c8c07a80f101ee284c03482db06a60de439687330e6216ec1cb8391023608dc12e88c5005e17e212ec7330e5a09a4516802b000508de399872d006200d44628269145902963de87830e5e1cb43998b85066a063c09b873117061c8c2df8397072a0b7c0658931046e166426e84e716ea2c8454c80f501ee284c034835306f205e403f80b9118a0294399872d0b760e441b98269014228b40bc8035142603d484840a58e5a1ccc3988b83046e139c59084dd16ea1664065893105be1ef43c1872f170a0cd40c781370e462f1c07a80f7142601a41a9837902f209a40528a2d006a2e5a11bc72d0e661cc45c182df0e5e2e14323883904271c8c35441378e5a1ccc57b89310f622b5c11b821304ba1cb4399826114262bdc49881910b6a0e5c1c5815d023a04d455780031632214409b834f0e8a2df43c0857502e92abe397872d0e662e143988b830f622b5c323832f04ba1c8c09a8003163204dc5be854d0d7a1bca109c7330e5a2bdc49882611426037c5ba80db04ba084c2dd85ad106e05cc26a48378e621cb416784188f63084c1c8838b15da0acc39887330e5e18d42e686670be20f6c12e85bb0b6a1e9e0b984a28ee31cc4397849b0c66199a39ec83d0ee1097639687310e662e0c57b893100160034557864305ca13ac39187a70d5220ec39e87bf106e1d143d885cd054e098450982130382097403480dd06a60ae2557c72d0e6616ec2da839107162e22130c72d0e66269c001800d00162bdc49885bb0b6a0e441c582611711269e2d6839707060304062818484c3269c31a86430e5a1cc43998b8315ee24c417284eb0e5e1c8c2dd85b50b5a0e5c1c18001001a1e9c2e686a90cce20e441d84a30e761cf43bb87bf04ba0a7c130912303090986396873315ee24c40c880550e5e2e1408e813121fe26d212ec2130e5a1cc43998b8315ee24c417281910e5e2e14391828303922c64557832b069a0de4130825d118a018c54149a78c6a1cc439789a6971717341534b458f7e0de2109cb8b20861cb43998af71262084c5c580030b6a0e5c1c58b450e661cb42d6839707060a140628069030a03745094b9d87220e2c1594b8b8e5a1ccc57b89310e6216ec2da839507220e2c0058005001a07bc2f985cd171312ac1598b67019e2b5a5a2c0c515ae057411bc0cb1369084e1ca8383042608dc12c4b3f8b9e17c211bcaf7046e00140588b3387c600e211bcb891666002c10f8003046e17442e5823f851a06fa11bc7330e62171430090591689084e5c481f118621cb4398873317062bdc49882e5032201543978b850e462abc6268241047e08dc5fb8b3f1666067410f8a830666084a5c4cc310e661cb45a49031155d2d261ca838304a52d166218c490b7e16d461d84250816019a59fc07f0e5a1cc43998b8315ee24c417284eb0322015400980b1022223143b882610e7a1d540534b33973a30c4399872d072a0e440f78c2d03aa28b258fc771107a1d52581c51516f92bde54c80c11572000a573c23d19812b1642f87b0957316ec1cb8391000a046a54cc397072216ec08b4a6781ee4242528c647222d28a62d280ab0e7e202a3abc9f910091cfe39f875693f3217c3c049a78b9a19a23d4c7310e5a134c34b407d8e661cbc396807d0f522e120d0c1a1123b440c1d148bd8baa06f2410cd030816345a33fc7310e5e1cb45c3867f16f11ea63048a8880fb1ccc396807c8eb71ccc39885f880fb18143058a8280cf1ea42e687330e6217cc03e80670e5a1ccc5a2872f16961d6c3038a6700061ea42e6838b072a08a433587310b7e16ec2da8397072218d406280c90cd2199c0ae8285094601d41dd83e9017607bc12590aa8f531ea4033872d00fa16ec2da839107160acc50f84a5158a24740678b328f5301f40b9475b80ce327403e87310e5e1d6c55c8d310b9a18d433486670542122c3d481d30f5e33ec3e7c3e907751ebe1d287aba206069a3d4c067157234c43d3c5cd22111d6e03e904317661cb41ca839107160e0c62490a102162472335c07d0cd6000a39bc24b039919ae3968ca3134e1ccc5a2872f16960e2c1ca80670462299c3038be5029a031463b407d80ce1cb43978b4b0e662d1439885b5072e0e541c5807d0cd608c4533860717ca) (q (ReplayFast.packedGroup 6 0x16d40b0872d0b7e0e54033807d18922f9409b86f10ba61bdc05e8bb3021621da37bc0090f9d1bc603e8d1d0e5a16ec2da84a319f6123c4d5805f14ed19fe3de815f0b5a0e5c1c180c70aa618a4033807d17ca33ec2068d0d0a6a050c42981888c5316fc2da842a8aa7174c3b840e18e5e1cb433f80e116f1089e407877c81c3038462a420f8c6a172a0afc38b0706089c3788321208e18d42da838b072e057c32180a50e5e1cb4391875b0f62019c227807d0e762f9464e89b712d6083c2a982670c521bda378c5bf0b6a18c437887350bfa10a239ac5bf0b6a1cd42e546f18d6e190c3de80a500ce113c2da838b072e057c397872d0e4601f439d89b712d6154c37882670c511ec62df85b5085210ac30087778ba6172a3adc89b03f6172a130c7b11366264c0968954844f089c443877704c217243ad8205040616fc2da839507160e0c214823110a62bb412c47b18f6227b40918b148eb716d41c5839702be0294397872d00ce1004498873b0c0a23143ad4931814a1cbc39689b71366264c35e86051a6d098611388870eee16d41c5839702be1cb42df82610c0210a4033893100fa31dc39d8d371a1a14544d9493184c21cc439785c50cd20e2c3998395226109861308226918b2dfc0938b1c91370e541c585d50461221e397872d0c6217fc36f4777844e16d42d685410a7e1804319826184c2080a39ac5d30855098683b8776844f221c2da838b072e057c398872f0e5a16fc2d68395208e18d411382610dbe17142fe86670a7a10a423c847d0e6a0f1c0018029017909861c58395208e089c2da839702be1cb42d6853f20da000c44d806704c201f439d896a913716fc2da842b07661dc2443c38b014a1cbc3968395110e411c113889b118a2c744988a58918b0e2c1ca9047044e16d41cb815f014a1cbc39688c516fe29f4498c60721e523161c58395044e1cbc39683910706049c4db896b0d7a33c45f98209194d226e1c58395044e1cbc3968bcb18ca321c62e8209151229f435e8a58910f1cbc39686310dc1214e398872f0b7e16d421e83fd080617142e483c50cce1f1e1d3842a8f1704b464347438e861e2a39ac06700fa1cd239dcc77029a2f92314c8530e76207c31447bd872a0e2c3de47b1824e04845064777872a0e2c11847358e5a0e541c58be5045a1a4e09b888700be226a09bc05b00ba25aa052c7330e5a16d41cb838b026e02940b089b484270f7401c40a5826e1cb439985bf072e0e541c8838b0706029406d8213017a428446289310eee019c02d810b172d19ae03e8be484bb0e541c581ab0461084e12e81370b7e16d433587b1031e1cbc3968733170a155c19a869316ce1cd41098153026e0e541c5805f15061ef682382308f631cb4399869316ce294449880cb15ae16ec2da8391071612ac15980090bae1f3c3bbc5b504ba04dc2df84288427097409b85bf0b6a084c335c4290cd5084e39687330d262d9c52889310b7616d4109864301962b5c1c8838b056612ac2eb8009080a1f3a109c7770e7620e4396873314a224c43988b8309d60b94109475b98de10445e54735814a036c399872d0b7616b41cb8391070604740c28a130242048c58c8a2d16f91a4e39687331531097605280db0e5a1ccc2dd8397072209745b380cd0f79097612e86930e661cb43d88b7d0a6a16ec2da873520b6128a39ac53920d9097634987330e5a1ec45be853920da1ccc396825d16ce000c245872d0e660e541c1838b0722029406d90a1126216fc1cb8137017a231434987b116fa14d45758b21002e2e5c5d8805b08ea19ac3f5875b0e6a2eac3e383a495d716ec2da83ad09452abe06281468f63140434980a501b6052c09b87330e5a16ec2d6839707220e0c06281430312045c49880cd16ce16fc2da843d07fa0f1400183ad08551a4e05280db0e661cbc39685ad072e0e0c0c28a130d262df40918a511262037403480cb15ae1ec464385fd05061b8a3d8c72f0e5a1ccc5c286bd05062c62349c0a501b61cb439985bb072e0e443de872d0e660e0c2d680a501b60e5c0c28a130e5e16ec2da80df01ba2dd403487b1019a2d9c23c853f09aa17f434986de8f631cb439987b1019a2d9a54cca51019a24c2528c0a501b62a62516c7b10f7b045c49847b18e5a1ccc1c185ad014a036c1cb818514261cbc5c2873117061c8c2dd85b509d60b9406f80dd16ea01a423c84d50a7e19cc35b87b10c8e0a0c56b47b1866a155c37991110d491eb623c84a28eb71ccc3968009076209745b3426187160e54113806700fa43ca11bc38b070618042fe8320814b1d6c09b87330e5a16fc2da842b014a08dc835825d04c22d9c1d38b20846f04dc0608bc6814b02943968733026e0e2c1ca823704622a0c2df875b072e016410888c5185a02f4060906a814b1cb43998237014a1cec429872f170a0cd42ab873117061c8c52886f715ae190c5ce475b846e04dc399872d072a0e2c0338231150601f402f8be485b70f742554237846e001c2dd85b50eb60b6c3d680030946030c063814d18511eb616d82370eb6001c09b85bb0b6a2f1c3b7caeb09450b6e11b83e905b51d6e003872d0e662d9c399872d019a287c49847458bae0ef216dc23703d61d6a11bc7330e5a09745b382370e5a1ccc1cb83910b76046c49880cb15ae16fc1ca8137017a2314590875b04c2) (ReplayFast.packedGroup 6 0x2ea05cc19b0171056e0cb815a831306540c44185832a0612316c7330c59046e0cc811a822b066408a41178332045a382c72f0e091c8639687208d6b1cc435a4aef818640e20c1c1950305061e0ca81868e3f1cb438f471d8e5a1c7238dc72d0e351c0e39787028e031cbc38046ff8e5e1bfa37ec72f0df91e060cd87808ee706643b94aeb8abe434a3cfc83d0f3d1f0e1bc85a521621f0a3ddc7bb06f12b9e1bc87c50f852b7e0bd809695b702c403b425b817e05ec0a4425584aa0dfc12d4ad78e5e350c6508d2f19fa34ec3758493054a2b2a55ac1c90be528be2ff8a2e9543092c0e84a2f8e5e1cb431f8a2e953b40fc6714a99872e16fc1ca80bb000a02e2547c53508052a262df85b51507087c2154a598e5e1cb429986dc94a314e481d4a358a721b72120ca35047209046714a3595ce32ba519c6eb004d28be18d86de919316d42d68541018e14ea034c8c9118a1cbc03488c90d762bba516c7330e5e02945bd86bb161d284e399872f014a1ae45a949038e5e1cb448188c5161a1ae458549ff98f6010c5f449fd8c0a019a481c72f0e5a240c58449cb9572328a4dacb55153a18645a849b38946199a4d5c2cd020d264e362907d08ed255605f817b020d24c60bd809a92072db435d8b6e91931cbc0348add0d722b7a462c6bf0d7a009a443c72f00ce2c0435c8afc90a7102c635478b946a185c5194089872a01fc1c1825707d616d42d6838b064215043c58089151e2c1411e888681130fac2da85ad0a820e5c03f90df085e221c4f2808915211e2e1f585b50b5a15041cb807f21be1cbc3968877047a10bc4298aa1153e2a6c35d878a913b2fa41068d2e9137295435d8a7a8c432fcc2088d368c37188430d80a4910f31ec28a8d4290ef31ec17f8d42810f021c44880891139021e04280871399214e399872d13fe27f430c89ca90772cf459d860714bd194e329865f0b9520e62c387208fc70524244858f03111e06235828101751d461a4870286eb05dc3c0885f0ea21dd4055837502a51f86230855b0b85189e39586268fab066407a81888f9f1cbc17986590d6905860cb81608f7f07dc86547bd8c761ec606484888f4f0cd437a477d8012173c3e7477381ee0bac20b47598b4e16ac214475789de162c22d85c282f316943ab8178882f13cc08b402787160e442da85bb072e1cb439780270eb61dcc20b893509561d645b58161136e034456d82b3000e287a20bc75b004e1cbc39683970b7616d41c584ab0eb2105a3b9c75b004e1cbc39683970b7616d41c58759224a24d4255841782c2105a3acc72f0e5a1d643b9838b0b6a0e5c87c87598eb6001400587588ee726dc3ad80270e5e1cb42dd85b509562dac0668a1f12691dc600780028edf092c1024417882e2daa3adc7330e620f6c59f4759804e1cbc39683970b7616d41c8838b0566046c2558adb126a033c5b5473b85c6075a39ac639209919ae21080748a130e5c2da838b21f1105e06689b682bb16ec2da84aa826f34c41528c9c81c3203c3ac407d84da115c05540278b9a190c397872d0e622e1c3998723072e16d41c5807d004e449c09b8161136e057449a82e509d61aa441d883d0eaa038457985f281c3063c00980a50e5e1cb41ca838b119200dc136845703d603820aec07d0b9a1f5209bc07d0b9a1cbc39681370faa24d209bc05500fa004c321872f0e5a1cc45c380a50e46064417284eb0d5220ec41e8755026e447c46441378e6201f489385cd0e6600cc2f9402780fa004c2e686430e5e1cb43988b87014a1ccc39183970b6a0e2c0008009000a0a9c0b089b7031e04dc59185f908a6139c0158027126a2324172826d0d5220ec41e8755015e01644818a88826f1cbc396838b0b6a0e5c0028161136e063c00380130c861cc45c380a50e460e540168029126a232417284eb04da115c354883b107a1d54070c0af00b208c4544407d8b9a1cbc39883970b7616d41ca83910236038409b807d22120574000800b03de18d416686670206097626584a282bb1cb43978935072e16ec2da838b224205744db80cd0ede2daa09bc72f0e5a1cc45c38397072216ec08d893509d60b9432187230d52210440787730322038406d8111224e20ec41e8809107221543f085bf0b6a0e541c5839b0aa61cd409b83a71696105c0b080bd136e2324065801500b62b6c517825d0cd5105e052844f0e5e1cb439183970b6a16b41c58055224205744db85550b4a105c1f5853d16fe14242868c72826f1cbc39691270e6a0e5c1c885bb023624d42e685b507162dac1df80cd136e04dc0ae4735875a1f8a070c735224e1cbc3968731170e190c1cb83910b76046c49a82e50e4613ac354883b107a1efc40481910b9a02941ca807d07b6442400582a703de18d441b866715d61cec0708af90506072458e8ab504c60d341bc8329064e26dc0358a888e770294397872d0e460f0423c8b5716fe11242b885a50a9e152c4db806d16951cd689383db0e5e16ec2e687310b6a18d43d386668de318bc314c5cd0b95057e125809a80fb1ef40af872d0b7e16d41cb83950716058403e80bf0c52019c3358693017202f40bd80030e5a1a4c00480250de219fe26581008cd719ac033407d8b6a1ef41c5839702c219fc03e815f0c5318a409bc5d30e621cbc31a80c50cce0ec4001407d872e0e442dd81170716)))) (q (q (ReplayFast.packedGroup 6 0x46dc05280270d8a25ac426860722020e8467d51b78e1246da8dccc250092321a8dbcc830092308a4b5c72d149e25ac0688a76a35f171c1c8838b235e175c2e982b3195d46be2e391af195d46d603280bca35f03242e285bf0b6a46bc21583fea35f0e441c58003001646ba519ccf122c628cc67351b3a25a08c2580c42107fd0576265815c876b18243038b0082bb030c2e3848500060ed42e680c30b8e057424251b1885610028d7c5cd056546b63ad8424a35734fc39a8d20a31f18fc397872d0b6a16b48c744198e621cb420c51a9843e002c0dd42418482306a8d3c4050dee31ba653c39507220e2c1c18d37194e082c67850f38c6e13525e7d0f3234e323c1068bcea34f082c1088bd6a34b16fc2d6824b088146660039198a347352c8468cec98df34642058d0490a7214c63751a182ea467e3a185a4a33b32cc81d8d04a33733246a1519983ba06ea8cbc2a5034d46568b58d012327124c2488cf8a32316d42d684790a75463e36f86dd063a14f286dc0010b6a0e2c86d518d8b7616b406480c109a943ee1c5838321f5458e8b18ce2a3172bb41294a598c7a2962883d107074146260e99187840e06928c2c5db1985460e21e825697132e243e64cbb906e32ea8bfd05d220245fa8c0c48d08e145fe24683a3219a11c207cc0f9030933262ed8aed19912a468be800294db1cbc516861914da2a428bec00103660a728bdc029017945e68878804a2df176c84b4a6d8c3245ba4daca6d0e661cc439689b4a2ef143c23b461f8c2e2ab230ac61f0c2a02928bac5d91a8945ce2ed8cc6a2e3176c659516f8d762a9a8b6c5db199145ae249848f1a4945a61e585f0a2cf176469451659a521c246964c09872a0e441c58383181208ec84b516399e21c2467651618bb2352a8afc3190409457604a8440847b269c001423b847a08ec601408999e202246124ab3818a43723c5c7330e5a1e2a555c82310c929b630d87330e621cb45558617156528e636e8d428f1729a43c58a3894d3186c399872d14d21864536515b8ab215028acc00f0775455e2e283e1078e13c42f8515587320af48a9c1e3039d454613a862ca29f27dc09089a4a29b095412b8271039d452e1b48186806b00d48a4c2f50235451e27a84ed078530366058c0d0b85451631e8537018e121a8a1c09b012e450613980bca27f417423b513d81820a7289dc109007944e61e583c6a26f03fc279811aa26b1bcc88790c0a26712d4239512f83be073a895c5d103d60f8c86c81bb078a09ec61851278ba2172a892c537018e3172891c0bb00ed447e0ed82bd039d44760c2809a97c70cfc137839897c32f8c5f0839898e731cc6388398a233123432751178822102c6ea43178c7e0ab418b511589f2045a889c27b0c59444685786a8a21b1bbc2a687c2a21311741e24ecd81823b3287fc2b1053543e62568854a1bf124c84e50d98ba207ac1f185f4a1a711cc866c3cb218b12b41e350b183be0732855c45908812e5e1f48b96a14309d4618509b899643b41e3845b2135427620583a4a1370f1c62e83e10a5541fe31e8487090a12f429550798b1a1c8283bc6e50dbe0d9c41c50738dce1b7419e8704a0d707242fc504d8bce073281fc3430e0940e617686b4a0630f7c1e24caf81920a72651c5cf07b60eea64ec00d0012353a295c51f0a56170a63bc6e50e0a0dec3904c6b890a0efe00083be98bb18f42444c4383c60732161c1e30586073a61dc4630c5930c622e862c985b16e426a4c29881621525fbc1e1039905560a1819702aa170a5f6c6b50bf12f4e2488472978f18c43144bb98bce073a5d9c00907ba0ef25d8c3d707891b8e1ed83c48dc31b8c2e486e0973b07540d24b978012429a5c4c7f108ed2e1e3c48378970718fc5b647e78fce20225bec3db078d2de62fa85f116eb0bdc5b7c4f10d692db62e785ca96d70bec15a829e96cf082c0d44b57854206fa5aac2b51697074c0e7431786120a72186c30d062d2cfe404867107a52c8e2eb880e9643119405d4317862e0e6258ec1d903992c661b28188961b102c1d04b0b8816123c1d24b09895a10b41e4485fa0ba1e5242ac48f1005212616681d0908f18fc06082cd053d20f63e588110c211dde3188776906b0ce4116482f891a11ca415c74110cd209631f831d103b031414e480f801e06fa401c47320be0e923ffc63120ed0dd60c783748fc7031c3f1408983e2022210bc727042d1e9e39387a68f8b0bbc84e46a98e521aa2353c7290d4d1a8e39486a282a7063c0a947158e4a1c5238bc7250e2d029e0c980a68153064c05446a58e521a92057c193015d02ae0c980aa8223064408846f38e4e1bca37ac7270de91ede3e287b68eff1f143bf47b9901e1ffa3c4c80f0f111db63dc876c8ec71ee43b1474d8f721d323b0c8030ec11f9e41287e68ff320f43fc47d3907a1f4a3fec8550ff91fee42f87fa902b2074417475f903a1d7a408c83510291d2642487489017211c41545a590221692404c80b0b49201e40485a4900b201c2d247c1900a16921bcc7c106f105d60c6817482ef06340bb4171831a05c2056c19301591f562c787d490731cb441c47518e5e1d42335c00d0cd5105e0cc84168e8b003c3a247bf86721efa03ec19300f92c163959118960711848624af9801641e257bc72f21352bce30d9072817b066c05e40bb8336) (ReplayFast.packedGroup 6 0x1f343f885cd1a7616fc2da84250b8e1a0425689ed142319cc41791aa93db171c2e787330e6216fc09a85b5084a34446978cfd0816019c2e68d3b0ba21714397872d072a0e2c69f90350cea33045a38b41039a1bac3038d4314c61b7c0fb82288d03019c398872d0d2e34fc33a8681166d04d650885d1145a29446a18d2f026a1cc439785bb0b6a27b469f85cf0b9a33f42508d3b091a1bac013867516d127b62e285c70e5a1cc434b8a3514a204d439985b50b5a27b429f840313ff0f042fc49ed87160e544f682310b8a27fc58a80c5087a000c03783fe946b17144ff8a1113da081c2e387310e5a074c0d78ca114e628d434c82b5034a1e3c3cd883722be330411981c6946b2a1c2808a1113da06bc65081d3145a081c0d2879520ba11dc2568a34950f29cc1c5839513da06bc11885c5142232840e98207026a16ec2d68401080a01bc210912119fa135489c8ae094e7171450889ed035e32841c583950462074c5168a511a86081c09a85b50b5a14fc63d84010a2610142108cfd034a2b843ca83cb20ba431423b4a51945e27fe4f6839507162a224f6ca87142204d42e285b50b5a34bc67182030b9e33f44f689ff14a2101420a83ff08022fa421e853f153204e403c49ff9422173c67e8a8719c61714101800321b627fc528ca2d1422173c67e81350b8e1cc43968a7310aa12b434b867b1a7d27fe6978405082a01ec5f449ed9422173c67e85c5150e338c1008a2d0b8e1cbc39685b507161b7452889ed0a0233041258b6321ba123c23a87eb209e27fc1d2840500f52d8e2da838b1532437424784750fd6413c4ff83a5080a01e2539ccfd1a5e1cc42dd85b50946123c5b18a72950f2a1c60a8a2d142204d439885bb0b6a173c2e68cfd094234ec2468a72950f28b45088a87182a04d439785bb0b6a173c2e685d119fa128469d8ca1091a11cc53a87eb0c8e059260aca11182a34ba5b1c7330e621cbc5b4860716c52a1e5088d2f150e305610585d119412a1e50884ad0b8e1cb439886971a7e19ec2568a110b8e1cb439886971a7e1a045434c099a66082c6524a2d942204d46904a11826a27245088a2d183e284451681350d6e009c5a49164946f080c20082fb0a021b0a516ca11145a27242e387310e5a173c2e68a370c0e1bac30580a51a021c246a290f90d2d28de2da85cd0b7604d42e784a11422171c39987310e5e1cb401387090bb61854309861d155a2d945a990570d2e1a6451b8c15078241aa51bc48d106e32ca30fc0270e661cbc30f8a9e945b284409a89c9146e009c3758c0914b2171c3968731145a1a5c25685cf0b9a21546804c098b9a349251bca2d146e302260fc5cd0dd63492604c1351693176c65d4a37945a28444e487330e5e0e541c18a371692302435c86150c26187450991831559302641b85db0e621cb42e38697095a302430886eb18292d2651b87310e5a171c5168697095a27245a48c090c26183a60ac5cd1985302689f8818969328b441b8a110b8a14042899089087a2c542ed8c60946f284451686b7026a17142da85ad080a100429f83ff146e10f458a460d8c26183258ac395070620dc12c915e946f0e541c58a890b8a10141ff8a2d139220dc5a4843d181228da538c613150128b650889c9026a1adc5168a5922ca1c24399872f0b7616d42e68d450dd6173c68184a1091a184c5b24a59814a18140134a2d8bb234a451685cd1a8928b63758611103244042e78d03091a0e92508ca11145a0e541c58a590b9e08a4396872f0b8e171450886dd145a04d452c8ca70b9a341469687330e5a16ec2da8d470942123453b861314e12966396872f0b8e171436e8cc8945b174450885c50802101409a872d0e5e171c36e8d2d0e620e541c58a2d0d2e12b452c8231084221546824a598e5a171c2e28a110e621a648448697078210f43998395070608048358258945b28442e2872d0e5e171c36e9160942328445168a11026a16d42d6853f145e1764641804f19d928d62f383c6945b27b48b04a11942220dc8b64a118b5a0e0c52889ed142206145178837169231840248c03087a026a508c5c70f5127b62e385c50e5e1cb451a49c982ba20dc2ed8cbc92d71c244c946c5906e05721cbc1f1023a1cb42da85ad07160e0c35b851305fe14fc1908b150c2628b20b2c78d035104d61cb85c514b21cd48b083970e6a04d40aec5d91a6504d6362843d026a171452c83970e6a30540ae85ad070606243968a110e12029401386050c0e1bac2e6806718a231fc1f98165141a2724462896b13d92846362843d026a171452c83970e6a30540ae85ad07060624399872f18aa320c0b285cd1a8a1bac0138613142104d62e281350fc5305660a8c2518461c2401386eb0b9a307a8d9c5b5072a0e2c0058a9921ba08a403c4397a36617141cb87e3009231ea8d9c6c5087a306a3f1c53508010e5e36291b3087a04d62df85b50b8e1b141f980c7090e0ebc215815d072e16b41c181890fc6050c0368134a36f082c57051b38d8a10f463d8049183546be35c89ec95131744114496b872a0e2c1c1832112d603248d946c582ba171452c839507160e0c54791af05f60c8484480c907fe1b148d9896b8bae2a22362c4050a021cd406485ad070606142df85b507220e2c1e48003078a11e41d983cb08560194005806d0b9a025c1598ad72372)) (q (ReplayFast.packedGroup 6 0x101c01085bf0b6a1d6c21287df0e221c3c09a87330e6217c451c872f0e460e541c185070a2a1ae45a18b470c32189430b8a971652096404983c100fe27dc59c818d02ee13748cf460d8fbe1ccc1ca83831676183430c82531525101e01085bf0b6a1d6c21287df0e121ccc35b8a390b5a2bb42038ca519261cd4205853b193620fe287861316751f7e52c8066880f2bb42df85b50eb6109409a87330e6217c41e585f303a61adc2d68395071620fc2038229048214ec39a88211a0646dc67642418e661cbc1208a5f14f6181453c4407907e00842df85b50eb61094203860d106e2082306c73300ce18343ef8b3b03ee1864549483f804216fc2da875b084a1ccc51c872f0a1e29bc39a8aad107d29be01085bf0b6a1d6c21287330e5e208441fc0670d72184c5a144078b6a1d6c09a87330e6217c41e585f303a61adc2d6853b0e6a208468183a10fa21e5c0d3919705422e2c6a24241840e1ccc39790330c1900862df85b50eb6109409a87330e6217c41e585f303a61adc51c85ad1a5e00841208407081632848d58ae108da143c103853b0c19101e3ad8cfc84831d6c67e87311a5e16fc2da875b084a28e4397840b00ce09042df85b50eb6109451c8d2f0816019c3988733026a17cc2f880210796074c6508ae10c0e19d45a0402194721d6c09a87330e6217c41f185f303a60f2c2df85b5084a34bc57690470e661cc43978d3b19fa2edc66086eb08162c345a18b470f921d2401180210bba0b94275845704da1a9c3138823107d085e0ce8a391a3a143c2da86b70b5a14ec3ad8cfb0b7e1094399872f0e5a16ec69884a1091a2cac5b08b5f16ba103420383a90d76085c0058b0714de087c5524adb801e06ea556cd1d081633e2552d0fb000511c65848470848319d45a3423b83e208ec1204a959a6608345f84a89a2020e8a51ccd111472176441b8d16950f1ccc39780a5155a1ae45524a39947232da538c5bf0b6a01b42144a5d962604844d84a398bb63442516c0c5029127f66378d36910f27fc5a0483b999e3374399872f0b7616d466d84a3091e29745988607165920be3038a448fbf1cbc0338b3d0d76221a340c12313851836399872f10750ea61ca839107160e0c306841117ba102c30641358752179c09a460d99f610345f241af859a03fa09ac3a903a604d43068d110d02081c0d787df192d1a0641781350c1a34442e28681026a176c65b482f8ba204d4306882f19a927b60028ada905f04d43068d0d192e082c68883a903a61f7e2e785cd19ea344c0d2879520ba0f1c25685d91a2e1cd44178b488c1b0ea40e981350b7e16d42e785cd0ba210944e4860d0fbe0e2c1ca82290e621cbc69d8ca119fa338c205820b14ca28b453147df8c1a27242e687df078a27b40298ce693db102c2e8838b072a08a42df81350b6a173c2128a270b7e04d42d684410b6a173c21280670ba20e2c1ca82290752171c398872f0e5a0e0c5e789fd0c3227fc303907104a6024c04881c913ee01e403b869915ca272c000867901fe246c06e8c548fbf17441c583950c1a08a44e485bf026a16d42e784250b9a0e441c190a9199e082c5138a5907220e2c1ca83832152082c68087330e5e27b4538460d9392173c09a85c50b7e16b41e284410c1a080412587df22e217348c285bf026a16d42e784250816019c30989fc8fbf17441d485bf026a16d42e784250b9a074c39785bb1a76328467e8cc1081627f42ee903513fe46ac39a8a2d091a1284598460d8b7e04d42d685d107520f14220842d078e27242e785cd03a6171c2e2872f0e5a0e541c88207150e07bc3068d3b194233f40d2840b0f2a1e443ef881107e2184428086eb14712a1e1c58395046216ec1c880b1000a000c01c80f1022d18362df81350b6a173c21285cd03a646943068a871a0118362e885cf151218541c8838b072a0e0c85481a50f2220442df81350b6a10948378a730c1a27b63758b4d13da3412544c5bf026a16d42e78425150f102c53949fd8b7e04d42da85cf084a17442e6839107160acc4fe4a7380ce1ccc30a8613152927264e48d2e94c320dc6994a2d8c8e19143d74a2780ce1ccc3098a6093ff1cc43978b470c0e298a4fec7330e621cbc5a18b410c8e2b0a340c3c5234a08021d4c681144e009c3098a2713fa171c39987310e5e1cb45a983a913fe1a5a1d4c72f0e66289c4fe8b53145a1ccc39783a91686173c39787310e662e040138135104217e433b83c116e50ea609a85bf0b6a0ea2513c9fd145a174434081350b8e1ccc39885bf0b6a173c2128a870b9a17e41f18a89014a2c545a68b41144e2c941e08b350cee32945de81d500a6331c5398cec969b04d42ec8820962b1ccc398872d0b7616d434b8735078212845a88b25169a102c3228d00951316fc09a85b5084a18143098066950f28b409a8a8713da346437585cd1a252a1e34081350bb2345a539d1a5039927f62e785bf026a16d42128a2d0d022a1c4fe8a72950f187401349fd8c2e27f2539c61d01490ebe399872f004e185c54043a9884a0ecc1d483af214d29461e583a2945b1a040ae81351a1a171c39987310e5a1a5c39a84ad1a3a28b469b850f08ee1fac82785cf0b9a17e467d8d31079628d624683a2945b04d42e2918e93db171409a8735231d1a062e78cfd0e661cc42fc83cb026a3444697840b0742) (q (ReplayFast.packedGroup 6 0x1234401482f880e0224010882f145e18fc4d185bf0b6a1094428c675004204d41ca838b234634fc428800b045a2a545134851872a0e2c1148c09144d1a062df85b5084a27240108135072a0e2c8238635054e172c48b8735119228bc362822921ba239c4d188510db60a0c120868111f219e460491a291f31ccc39788f8934728e44e4899f8816014c66748e791ce28e248bc1350e621cbc2dd85b5136523e6572860715c52326010882e875b00042dd85b5078e12141d684aa8113000c06480c50111142609a87330e622ad404d44198cea33b2044c0db0a12232447c899f0e5e1cb42df85bb0b6a16b429e86e1051e106426a883f122e0f2404481d1012246b403a499f804233c44bac0531471259e09a89398c7a423247cc13511f224e44b1c637211924e600180c5004228e40288c86925f1d6c4fe48f9880e0084517882e919323e451788c8922f28e481d805118c1232647c85090b7e16d4214800300d6008451c8621119243dc6438917123614440648d2c923726844f8812115f9245e0108c871192272451c813501920a5469685cb0a2207ec12048f9800605cc0628395071608b42df85b50852272451c85ad0a7a090441f851111cf014c63248d5818e14dc0a148518e661cbc42888d5076a2bfa46ac7330e5e453c30389f30242268a428ca5312c604844e146818d02258a41fca3900a6336a0d9c939138a049c4e04089811240ec2df85ad08820f2406d85bb08da135441b8c610092300a044c5bf0b5a11040108089147104c633a8c82825f43dc86e406b81b61cbc39685ad0706061403581b3025e04c409986e10006008439785b5071629c44e5870f13fa246c0b0810b000a2f02387c5b5071600340b041b38eb606ca10bc0b1007106ce0d9806b01b616b41c1818500421cbc2df85bb0b6a0e4421282170006031c09d8117094627f448d80cd1661085e2df85b5084a01ac06d89c900421cbc2dd8391042e27f468281171236033408583a517821f2c002800710222fcc65482110c210cbe2ff831f0405085e2dd839101b6045c2df85b5084a01ac2d68383030a1cbc197821712351b1609a87310e5e16ec2da83910716214415942178e5e16ec2da80cd042e2cc2197c5bb0722036c08b89c914721ccc39783950716102c1d4800b000a2eac085892f0c1223b411eca2f045106ce03580db0b5a0e0c0c289c9004228e439785bf0b7616d41c8875b084a26944fe840b075204ec0018117000a23540858baa80d7036c2d68383030a101c4e48733047a0cbc1998335134e1c3c001806b0d8a06cc3d289630c0a259a0d9c021072a0e2c473883f13fa051c4b1897503660c6411448e7826a1cc439785bb0b6a214631882170ccd08f606d85ad0706061420381350e621cbc2dd85b5047a269c362870f00d6214431886670eb6085e10b84a290a3190c41f875b023a00842dd85b513fa34144d085730a9a1bcc42887fb0a3211b4251848f133920fe01081350e621cbc2da85ad0a761cd42a986331a9627f433386772322267a035c0db0b5a0e0c0c280030d8a272401087330e5e1cb42da838b139604c409981610dc24154002806b13fa2f0408589170c0e239a387c0db0b5a0e0c0c2872f0e5a1c3c41f813102661b8241fc70f01b616b41c189a7030a000c3628391071623e42458645228a45ac680800f056620fa47cca3911f20e441c589f785662092362c5bf0b6a1b1421448f98016003c82883a913391c3e01084070e1e1cd4417c6751a951c3e0108d471392036c2d68383030a269c00185b50a761c3c0a38a710b6a0e2c0b0800b00d620ba387ca3900420c640298cf0847b036c2dd8391022e155c06d85ad0706061408e89c9004228e409a87330e6216fc2da839507161c3c214823d0c8a1bcc42c822702a603340688411122e23e4303913111cd08f606d85ad0706061438785bf0b6a10a451c81350b7629b411e89f7001e0a9c1d484ab15822456065891493ef16fc2da8429004228e409a800321d604ec31089f70b7616d46a384a514df191c560423d94da04d43998731047a06c42f9413b8e5e1cb409e813b0dc129b606d85ad0706061438785bf0b6a10a42ab811d080e27240108a39072a0e2c118882f0de6214442c87b5044e054c208883f054203140018a6d063a28bc5e78a5306a20c0a536ca39139210440108ca9042206a44738795021644045e083a50012341241fc135107e27de3ad82a6907f00844128d46905f1ccc1c8838b0c86191c159882f1496182c561482f8c0a181c520470f8aae036c2d68383030a0474010805502a6089c42c86f30c861914323870e8e2320bc564470f93921ccc2dd85b507220e2c38789a70006003400584ab05662b043028ac88e1f269c2df85b50d8b4154212460d82a601f4283c73f0ef5101e2df85b5139246b43ef42178e5e1cb429b831d0dc1008651c87330b7e16d42d686b70eb610940108407042e019c3848d330e6a14ec41f8d1c842f101c01086c514721d6c1d48407026a1ccc39885f107c617cc1ca839103de002c8238173042d101e01085bf0b6a1d6c21281350e661cc42f883e3072a0e442f986b7147216b41c187df0e12101c0f7850710420ea439a800b0a762ab42878241043e094c5528a6c8a0f101c01085bf0b6a1d6c21287df0e121adc2d685070c1a14ec39a91728a0f) (ReplayFast.packedGroup 6 0xebc535440980d6101c38480210e661cbc1ca8383208e3514375840916f60fe4579918b0c3d1026010872f072a0e0c30c861715da094c54f83f9154d101e010872d072a0e2c1c180a5004e1f7c30383f507ee2d3c53e861b0452462c55443ad826a00842e5872d072a0e2c1d68a3322c6411c05280270fbe0ea6114860707510eb61ca839107160e0c41b916e87530fdc53e41a1826a1ccc39885db0bb2331c2f985f10eb62bb40e983cb1a06329460481a0854f00843008a9c848300841fa83f9048104c63d583a280d704d439987310be604d439987310be20f8c6a18cc9072a0e440e981ef00d604d439987310e5e17c43ad8aed079634146548ca7034a1e5488083a30262122c8948d46827710843be41318eb6124c6824089887a100a035c0210c02350c09a85cb0bb218ec6a540218b7e16d48d68131004224bc0358021026204d43998731072a0e442f985f107c6466c0f7406b875a04c4010875b1a0a04ec0358c590b6a0e2c57682a7040e022489090dd00f50a9e0988021026a1ccc39885f315da074c5708ca8827728e409880210276011c5f9413b827604c40108135001a002c6828ca907520eb41d087d10f2e465c0d38d4705420a9a1d6c1350e661cc48b443a9826a1ccc39890e2827704c40108a3913fa003431041319472272420384090262259c1d6899f080e1024098896707160e541d4800b04520eb44e487df026a16d42d68383096204ec15386c50d0243748d9818500f2023c876413b880e102409889670c7a01ac09d8a3887530eb42038409026218f44b3873513921f7c51c8395071608b41d4885109610eb620384090262259c31e806b1472154c09dc3ad099604ea204c5bf0b6a10a411ec00d084904c62038a39026a1cc439785bb0b6a16b4098800d0016128c204853d047a103c83385bb0b6a128c8ca8d2518fe1444595440f8b7616d425187310e5e0e441c5864323260acc5988a6f165d08f62da85ad081214f42038131001600344e48a39072a0e2c4298aad0a2208f41204409880e04c4006800b0d8a2092098c407026a1ccc3988395071604c411881ad0be504c6203840f13921024098820d145e1062258c7330e62221a20ccbcf001e20ea098c9c90fbe1cc45318131107e04d484686370cea34a2098c9c90e62298c3ef8a39026a106484685ff040618dc18f86d904821444098441993921cc453187df096225d420c44b180d628e431b87a90275102651c839507220e2c1c18be10812014c5eb4409939228e409a908d0bfe080c18f86d908122f2a207ca390eb60ea2204c5110481101e00180c100d628e4517813b80a630da035c9c9004228e439987310e5e1c8c2dd85ad072a0e441c580db00d6101c52c8409081e12c4461850916ee2e044738609150a08b4114800b027628540c6817309aa045c3398821021a231a09dc0db118612c4397873100d614245bb88e7072a0e2c4e484070e662e043048a85045a08a400585ad0706061409d80028a13230c25889c9080e01ac06d87330e620e541c586050c162dc453f88e70452436406d88c30e6201ac2588733080e27243028b7111ce0e541c5860b14fe08b411481351472102c20285bb07220e0c848882102162eac5db9159105e23e41e08a0f136a0374129850915e1231e2c0835921a9230e203806b01b6272401081350b760e448d390911782042c410c7330e621cbc41044b1880e01ac06d89c9004204d439987310e5e16ec1c884b1234e42445e0810b104324b430289328963101c25884b5147220843ad8aac90432724203806b0e621cbc1ca838b12ce20843028609150a08a411680c900e120864e4840714b212c4342867300d6036c39987310e5e0e541c8838b07062e04578860b05ae29fc5768228896312b420389c90042230c25888c70e6a1d6c41048c79a5a245c69448c3804212b44d183c91392101c52c85791472103c208840900d61cc439787230b7e16b43a0880910ce1cfc38a837306b20d5c220807f0156230c3028ab10122231a461c7330e62283c04788c293472e4448b8b8e9233348425a8d3e922f1cc439690b2880f16fc2da91ad080d239e09a85bb0b5a239a47cc06b01b604d42df85bb0b5a0e541c18441079226d412b88e792ce43cc846482f8b5a0e0c0c2813b20a9101e03589c90e661cc43ef8b41080e2c9c30b873100d6036c2dd8391026a239c37b90911232042c5db44078e6201ac06d85bb072204d447386f721222464203915913921ccc5a089ff072a0e2c4178a2f045a16b41c1905507822cdc06f89f502760612473c407139201ac3998731168227fc1ca838b105e28bc116800b0e6228e42dd85b500a6333c0b98cdb0946123c597482f80d6272401087330e6216fc2da875b084a1f7c5a086131a85101e2df85b5235a01ac4e48021026a1ccc398872f072a0e2c5a08b4713fe181c1148a2f195217cc2f8875b03a60f2c5708d0480d71d6c0354089939200845f98211195101ae044806b080e27240108a390e621cb41c8838b0d0220bc39a88370c761a5c25688e711f2102c1d4919d001627da47cc82f106e101c03586810e6a18ec39687310d2e12b44738a2f072a0e0c12985bf0b6a109447c8a7319f923e609a87330e6223e48b483a091f31cb43988697095a1f343f88a73142234ea473c0211a8e34144fe8d2d1193))))) (q (q (q (ReplayFast.packedGroup 6 0x8601080270bfa04d48314027825e18d40358067004e01a409780a50c7645d2052c06b00ce009c034812f0dd618ec0ae406980d234ba033c12f0c7604fc69f8675027e04bc03386351a75019e033813f1a7e34bc035812f0e621cbc3758b1b05220592033c06b027e34fc385870d00ce458c398872f0d760bf417f8675014a05963418af4814b02942368067025e0084398872f072a0e0c1438ad902ca2ddc48c8c4d059a0f24129843d04762ac20b2cb8d0e621cbc39185bb0b5a0e541c184d501fa03dc06d82cd142a24cc1298cc102ea0b745588235170d04fe035812f0e1204fc31a8d44827f01ac3848d3300ce458c052846d0e661cbc37583971906031409f82fb0c2605941338a81181201c454a426780ce04d43998731080d05960628d3300d61bac2dd85b5217e059209fc12f00d61c2469986eb0e661cbc09f828b075a2c5a09fc0a500d61c2469986eb027e0eb40b2c7330e621cbc5c08ad50c922d9209fc64308da16ec2da875b094102960978641027e04bc31d80a4827f04bc0358027027e18bc31c8d250dd6347209fc13f22ce3482034c6eb1a75019e010812f0b920e541c1806700d2096410085b50c8216b48af853f0802059410281a1852a000a034c12f0c8200842e485b50b5a10f484483ff20da14fc001831902ca080a033c06703a204bc2e482910409019e09785c9072a0e2c03380690006190431a863b04ce0a9c0d08202854f019c010812f00d2000c32086350c76099c2e485bf0b6a16b418c853f0eb646c2133c06b0e5e16ec2da83910716003400584a1232a0acc56b91750dd6009c5658709054a329209bc41510a902968b28d2080d320dc8c6812f052a0f1c09b883700d2029211bca5d141501a6013846d000204bc035872f0b6a18d4062906d143e0a4c14690c7120601a43428c830a2608da09bc837014a019c097806b0dd618d4060906d052a46346a2813718a1090656588ff019a25e211bcb5f15a6033c49540a580ce20dc052421582462642052c12f014a190469440a5825e02943208d20814b01ac09a87330e621c24052802714b2181c09f85f30be22bb43ad81d30796326c5708cf8827f1904097406780ce000c09f80c91a3904fe097806b0c76030483682951a6646346248137896a240a033cd2f00d6019c3848a6080cf092c54c813703ee08543ad8be5004204bc2e4872d0b7e16d42d6842b0802019c09f853f02721a4a10ac027014a07c439685bb0b6a01540068cfb027e3474251848f14ee23041338333042a1f9440f8b04826f04bc2e4872d0b7616d41c8838b04061e9467d813f1a3a08dc00584a30c6a123c1598137159908de1ca838b03432bb411841658f4a16fc2da806f085504fe697812f0c720572097c021026a422c4e4806b004204d4398872f02ca172c67183a9025e1bac69d86670cd2411c24582a1054e32840d487950f221d843d181f50466012c022804f01b2035c60d8be918f6052c0629041176e042c626893102f60fe40a1412f8752059401081350b96338c3978395071604bc11482a714ae43ec09f840507ea068209fc0210e5e295c11b811d00d609041fe8501027e1b0c422884f10261ce420c42418e5e1ccc5408a65089e04743988a85004e00845c683eb0e4616ec2da82410ae6152c0018357001a2ae467e88ed09d61f043fd851708da123c2518a7486af1cbc2df839517d2105467e870f001225a405e805b113104be1d48165026a172c671806b0e5e0e541c583b5025e08b4005800321f603240628b131a42144c63d412f8042411c69d8135025e10141fa81a1113a002c21081bf19fa0a84249864f074a440441841a1804e1ccc398872f150a2a043088a6b1036112439c81f50cea0d5c13181a10e3104be097804517d104be2da838b001604bc03d43b582ca008409a85cb208e0ea4671806b0a0241b41fc83f70d862134422884f20ba204c39c83b5046e04fc09c811d0a6a103c20c889d001601ea20cc02700420fac399872f150218440fa8a6b138e113c1ab804b0afa10cc0bb87430fd1103e6908021026a0e541c5822d08ea122c8309194876b04d439987310e5e2c5c14e83b521fa295a1d4c165026a172c671806b0e661cc41ca838b05f621dc062829d07520ebc17d81350b9621dc062806b118a103c15380711139103e01380c5053a0084035872f0b7616d444d85351a42103c8238d3b094a124453a440f85420e441c58ca1056604d4398872f0cce122c0d4840990be11d21d4c8c500421cb41ca838b0dd61aec69d80a50fbe411c1d44407872a0e2c1d7d0fd04510686555862682cb04d42e5806b02ca0ebc37586b9014a181c01087df07ea29642038409026a1cc4397883722ea199c334848b05420682204c39507160e0c129878b0452411c8c24407826a1ccc398872f19ce199c33485f109160a841e583a7199e0e7c8238c8e875f1854035802702ca1404010839507060eb45438257087a187450943ad8c26009a0b2c021026a1ccc39783950706172c2038165106e094c1d69047075e10241fc8aa70c322dea204caf30c3d0ebe03586eb23090eb61ca838302ca20dc12981350b960eb41c5822904821e2c10585db1911059603581350b96101c38483ad0e621cbc1ca838b081232941148c09048229a41d786eb0d7635140fa86690f420a840b243af8e5e) (ReplayFast.packedGroup 6 0x413c3c683a3019e069a478c19b0332074c00a803f1729237e0cb819911a20adc3f081991202243c00085af035e0b3c1e384330336066415b87e1120221c40ca88db0f3a23c40e4803f0c422f64486849301a227fc00847e1856e0ad45a580010332065415a80ff178a237c15b862117b227cc0ee81b1172a042c01188f70e9203443f049f38332065415b862117b20e3c0cd838907260e045e689f510e2236c04089f3178527d606680cb026127ce0cd8195012e16fc5ea8053087a2f7a46fc195033226ec06e88de8f3b066c0ca89f2856f066c0cc879d007e2e545e8862117b216f41c785b70702004415b89f713fa174450782d70bee1aac4fa4a0f93fa243c3ce819b033200fc310801117b200040ca81010f5a243424980d113ff2fac15888f68f5b16f42db87ac921f06640ca88db0002065c0a1890f02462f224fec79d0336066401f8b950c42004400085bd032a16dc06680cb02162f1408089fd002a097612e8a2493fb16f40cd85b7115e227c15884aa93ef066c0cc8a1d1202005445142b78c422f6400085bd032a16dc0cc82b501fe2f1415b810b17de18ec14d82b113eb12ac5f5849312191e765e880010b5e0e3c0ca8389070206643ce82b501fe2f1415b8bef0c760a6c14f81b105661bc4355869913e31b5438f479d83a6066c0ca819913e221c446d879d13e708cc041809517851e763108bd9071e0e241c9838113e62e540038bcd038e1e743cc91010f1a0e8c06881a693e7008c87781c693e3074c3108bd9000216f41c78195071216dc1c98381033203340658131179a001c0d88b95157e042c251867f178925ce009862117b20e3c0cd81970726066443f88d1002a25644e4823313da0ad40e481ef17a206c40e389730f3a033c54449ed8332065c46881951286000407f897d01ba2f124e4c197032a250c0cd89c910fd1886000838f033606540cb83930332003c004800d172a188443f894311a2042c00a8bc512b203fc0f781c9139302544f8896e8c4318840e989c88c4300240068b9513da042c31049f181062f0a310c001033206540068bc501fe188416885dd17dd27b6004800d001e00041c7819b032a065c1c9819910e2237c46d81ef0102047c5e18bc9012e16fc0a18bd500a62f7c4e5c3f907e624624e4c3930b82173c31685f4938f00040858620938b00041c78195032e0e241c9838103322714007800d179a07bc5ca8bd103aa25644dd88df023e042c0658bc9178a286c0a0828301fd271600085bd071e06540cb83890b6e0e4c1c0819917ba32c45d4800b192207bc0ea89591376237c08f810b019a319c61c8a2502861eb4080487788be21da4e1c2ef05ce073a4e0c51308ed26d61838066936705ec12d80bf134f05044d1c55f02c119461f183c4845f17cc2fa84fb05e6194431d86b4845708ac1c3822e933f09b422b862692f30b942758111163e02b24bac51308e925a62e481d1039e0a6c14f835d04e20bbc157806692cf13d427683c692c3130c1e4423f8b8e08fa499c5a70b661102111c223044a019a497c473125b417c1d1492b86ce163434a8720923310f41ff49178bfa427a481c7630fa123fe0e7836305ce0a9a47cc5d70379239e17581ce918b087c10148c38dfe1c142d3855d0e421b9a460c55d0e0522761b3871e913306c40e648978492019a443c1df05da073a1abc21f06ad1fa62e8896286af080410183570fd121de13980910171214e246860890a3161c36b871c909f13ec27b8744908b18041b1835b040920fe1b5875a90771b8437386310e0920de30083ff211220be1e283c90e5f160c39748218b1e452a3f4c00b043e46a43e287e9037d207e8bc86f29027001c89547e9866e09c403347e58ad205823f0c7c907451f7e2b281608f8b087c00591a905de06fa3d4c00703ba1ea23d5c56100d11ea60dd833f03791e962c8871e8f431d343e8478b89921a7a3adc5910e411d5e22f80ba8e73042c011470d8e1a1dba39ac53318b91cce102833904011cc60f281cc8e5f13bc0ae472d883e0f6403447238c021c3e102870d839a08041ad870b85d21a4a36cc2050d260802362c36501fa163c0c446a58c02080a349c2770672019a340c1df0bed19263b187f48c37066c0cc861a8c432f440d78bc48c37001c30d41af832a06640d7461f832a065c30ec3190281186e0ee80368c2b066c0ca85be8c1316ec1d245c3863614fa2dfc24b012916ee82f84748b6b066c0ca80948b5b190424245a38b5616cc82590f10a79154e2c580688a5718fc14e45178c7e0a6a284c0b1000a27b403a834521b912c605e8273040111263479038886713b423c84d4883316742d085a30d760d4489a40f381e6045a16fc2df0c8e1a92207c58d06ce1a5438e4407868e1c0a1dac4ff05f2046a02fc3b500b6017c44b43b592c2017443f43ad8c6a0abc14c43a989fe045a1ccc5e70b950e5e5e38704872b045c08d877d094e12ac06184cd0c721564244439189a60f221c5c5d103710e0e299840086af08041ae82028667156c2b08486861b01ec03a827901750bf60f182c5039d00860109154854f00845f1428b8042426a0aac02102a9099e010907e84770084295416580420c320aec0210fc104fe0108756826b008485e412f80424322052c0210f8901ae01090ce80d300842e1406780420e62013c3411565)) (q (ReplayFast.packedGroup 6 0x84c29a82b70a66180432d83f30792132433fcc810bb231e232dc19b032e19ac2de85af0b6e0e0403a800118f21c7c2ec8c810c7213242e584850d2e196c25546658c42084c0cd81970cd616f42d785c10b6e303467b80490a6a319a310c213056e066c30081950cca246215bc213033606540cb8621056e1b4c02780450f1619fc36b478b871e0e241c9838117c214d45e446d787120e4c36b46d38c420adc10983890726336429a8c6300862f5436986d78452066c0ca81970cca01e2369c53518c6010c5ea819b032e065433fc00b00ea19961f980968c43084c024804b18c614d466c42b7842630446038535009e2fe2109c213056e187630e8053009a301a30eccd10096303a15bc213056e341c60780490cca31b215bc21300a201345fc86651821084e10986210336065404a86150c3a011c02882b7071e066c0ca81970726066457c807900ea081c0fb8001000a00340a08b9f03de319c62f8c5b18ea0754205889311c2005c5704213842618860cd8195012a0e4c1c0862104a5097615c825c8c43141c2d78195032e0e0433f805319b2338446a85d90e3e1884675467f8b5e06540cb83811a0e343c46a85d90e3e3454310c641059e1e2a109c19b032a025c21686150c3a014431082130cca317c2ed8c788ccb031c30f42138336065c57c84050b5e17042db81990a0231c429d8cb919320cbc103806f07e210943ec82130f1a2e745d74621808e0ada30eccb50bb6343a2cdc1950332030c33f45078a0e33440278c6c8a0f0144207c05318c50cc635586688573014c0228bde84bb2f540238cd0825316f42d785c10b6e30342478c10814f16f40cd8195032e16dc0cc80010c4204a400580a710fe21c444780cd019622bc44f84ab0cba198c3328643116a22dc17284eb066a155c12e87ad1166048c0a991110ef109760cd8195111e0664438819710fe040445880df185630e44fa81d30bed05c62c0835902ed02ae19a86f2814f04a400286210b7a16bc0cd81950b8216dc0cc80a711b6020405589c5181a16fc04b8ccd00a610f467940ab8332065405388db032e23443108129023e002c00080ab18b6050c0a08171121a123c64c8535063232540298c8c82e306540cb81430b7a16dc2518535192a014c30f8c8c815706640ca80a711b6065c46886210252047c00280010b7a16dc0558b9f028605040b8890d094614d45d680530c3e2e9a0b8c48f175e14d418c8bad00a62e9a055c199032a029c46d819711a204a408f8081000205c40a1814104ba154406888f7050624041a982b9066209940a987750ef627e439f81770b3602aa15cc199032a029c46d88f70252002c141890106a600040cb88d1023e02041c088e5035201bc3c7890b0e921144011837503a6160448982b910a109761d187c90fa21d243b1802301ae09a4196819f11ca01bc485855508a206c60a98507015505c60cc8195014e236c0cb88d10252047c040800b03360e241c98bf902e206c41d187c90fa21d243b1802301ae07540cf8c5f11ca16fc11441b1833606540cc80a711b6065c468811f01022fe404a809700020e241c0848b0aa2124c068848f18fa23dc6388633090e0a0c48083530362054c19a83311222239436981f7064106c60cc819511b60e043ba89f902ee160448986d70f4905c60cc819511b6065c4688001120a0d3c194817109161544249848f02a631f463887750c6616b44fc87b5053e05dc18185810d6e103c48941718b7a16dc0cc890d07461f443b180d7054242fa053c129000a002c3108001032a06640538ba90216005461c8101035e2ea40858c390b7a0e3c0cb85b7072607bc4ac80cd04b9029e094819b032e000400580050362029c06580cd07461f443cb81a9040e01e40b880150f322e8c0cd8195032e18745cc80970b7e2e9c0278053173e2eb41f981428c3b06540cb861c8f330004094800b000a05c400a87988c3b01240258b9f0c3a2e9a3ccc5db17690ae61c783890c760a6c15985cd0d5617da053c0010252002c002817104d20054170838f032a065c1c0894305721ecc5cd879901be043416b89970ce61a3c040899b014e1a9c85787548f670ae40d782d1174617745dd4799832e06544a1819b01022e6404b85bf174e013c0298b9f175a272c0a142b9832e06544a1819901fe25f406e8b9a82e306c41c78195032e0e4c0cc89f5128625640f781c10f32072407f897d01ba0b641a982b90f661e240408bf5154230d402781708f3b18d414d4799832e06544a1819b012a25bc0418b99021606bc5fa41b1871e066c0ca8197072606645d0810b002a30ac07f81b1128625640f781c9012a1e644b741b1833206545d0810b185603fc00a838f03360e4c06581b1143627440f781c9012a2a2c3ccc08317f906c60cc819501fe0e3c0cb8393035e0a0c0f78141144226ec0908c5a825318841c7819b032a065c1c4839307022f6446f8129111e250c47889bb019627d44e881b117990ade5e885db17cd04a60008195032e0adc17d814102522f2215bc8df0336065c15b887f114e1f8406588a30506227a15bc8df0c422f641c7838907260e043ce88f1138e2f4415b89ed12e60ad45ca81c7000e1e644878bcc938f237c478862117b20e3c0cd838907260e040cc89c7172a186c01f8bcd13ea27240e489ec938f07044e388de921f) (q (ReplayFast.packedGroup 6 0xc043828663019a2802442c265019620a2180c2650652048411b8195032e0e241c9889b14161e9c37986470c0e27540d981ab045207c41804843802e1154376c14d015d0ebe0ca872b0e52281c2f58a08864f18b450342659052065c1c485b704ca26c438283270cb2195c4bb80cf13510c9e0cb8265136220a44d782e509d6065c4d787290b6e0e2438187050c62190c0ca894d069e066c442818b0b820e4c2e686a90c5a210c4d6826d15ce0c9c192896512ee0aec37385ff075d0aee2d783810d921bc43904265832a065c4a6834f0336221441485c106560aec4d782e509d61bb413286e90dc213ac17287270b5e062c1c08ae710861a9c33987208ddb065c0ca82370b5e0e0469a88a50e3a09840ca8197129a1604393819b110a062c48d89ad04da115c57387c310861bb4354491b8b820e4c31648a58e4e065c0cd88850316170433986a710862b9c132c26504da259488989ac8f7b18ec064829f0d2a1ef215dc6e910520aec37082371a6a065c0cd8885032a25fc4d686050c0e246c4b28037177e005c00a89990bde256a01bc19b0b8216dc0cc88a50bde0fa48348036914b066c1c48393033200fc01c81eb114925fe0cb819b110a06642f585e912b600fc00a8bbe857716bc1c0872106561c9c0ca8197129a0d3c0cd88851052062c2e083930ce61a344bf80dd05b218b44d6826d0f762b1415d42378b5e0e0435b871f046d23760cd8195111a09b44f348d9832a065c4f48123131d08560ca81970429233e0ca81970332233c09188d891a7053403e489b8242155c5054829832a065c0cc88dd0242234a33ac72905ca13ac86842378b6e0e2435b8703033606540cb85c104c208dc4fe88ab13fe19d4132826d1136444c5874675832e262c2db83890d6e1c0c5898557066a06544f2858106b20664484819b11561c940c58a0f15ce21a48428829161e19d458885e915f6115427487c29053062c57388290336267c4554a0f832a27942c081991212066c455872503160b841728a23162217ac58784570bde189c57d882709d21d024ffc195032e09842db83890d6e1c0c11b89fd0b820e4c3168613161d08de0ca81970d7e1aec11b49fd832a065c35c8215842a27aa4fbc19b032e0e241c98231001a01d2208cc6d1792104463a49f5884200345808401026a0eea4f9c2e705ad27b60f281cf007a17dc17583a893a317f4299838309021584209c96700d105a606883a4825709bc118410d8256047c0b48e39091e2ffc5fd84750fd61d7482780d507460e94085810d089a104c59f49cb878a0f244e4c3cb095a24ba4e3c0c1018a164c0c2837b06fa0d941af82b3053127160628307053926ee182820293370bc427c811a81fb03f42c78184932f136c2bb85a492fb18041ff427984f202f224fc49d093e01a24b9c3c708b60f224b7c40108b2100a4b5c009077125663ea84f301ea0df408b423d80f201cc2ad823c925b123c48fc3a312271f343f888f092230c64352490f800e000a486c0c7151e14d42e48488921709341228066920b0314480c29d05ce0a7a47bc42107f90fbe47883ef074922f62fe90728e170d6c0df870b117923c6247847491cb13241e448e18412414c0d488df8ebe1e4a46dc50f11a311d483e86c28f170b041558298842716dc2d7821308da1e2c29e88b30a7522de1ed85cf0be922d60ef85f49167065c0ca88b1863a22be06281408f5b066c0cb83890b8216dc1c9842500f21eb411448a7800201d244fc25301291eb60cd8197001601d23c5c78b0dae1eb23c5c6d70f15214625a896a8f17066c0cb866b042611b42de85b70f160fcc03a84a3000a000444f85af033221440948b99114e06bc0e88bf5059e042c61084d5096a247a428c89f009601243c583f3032e066c03a800b00f2084c23683890726229c428861f0451229e2d7878b07e6065c0cd80750016000403c83f9042611b41c78195071216dc1c9838104ae07dc0a0853f0c7e14ac14f85cb05661984451c2cf20ed227e3c583f307f20e3c1c483930702246444f8c010092012c62f861f212d227e3c583f307f224642ed8c170092012c63c861f19c1224e449804100922f22449cbc300862fe2447c2b111791e2e3c5819b032e0e241c9860107ee1e6415b807900ea002c11442b7856e2f540258bc290ff1234496918090e32f140228c348f171e2c107c5cd041d21462d785b718c6421c29f478b8f16066c0ca80970f5b1eb45e1804900962f2430f8bd48f5b010c022804117f2187c603478b87fe1014109819b032a065c280866b0f5a025c3c547ad8336065c33587990f591f8631685f88f5b084c28087ad19fe1ece24786088f5b16dc10985bd0b5e17042808853181a012430f8c668f171e2c4298ce5009630723c5c5bd0b5e17042db8c0d0096333232dc6eb0fe50ade0228041180d084e10986d704260adc02180410cb50ade15b8213178601243c547998336065404b46d783360654332c43d012d196e608853517f118860e980368c3f031430f42b78cb6084c15b819b032e2be433286211822012463885391a3e34ac64c8d1b0dae0fcc03a80010c3d1b5e30083ff078a10141e583a10f9a20543698d230de2176469346d38dd6124c152864e8cb7188410982b70a66196c02486010b5e0e0460b871f0bb2308431c84c90b960f1c2f186968cb7) (ReplayFast.packedGroup 6 0xe042b785730a1a142c4a582610e421c7c34881510bfa172c37287050cbe19844a480cf127900de0cd81950b820e4c01b888d0156115c31689e6815717041c9862d029e233c05588d909d6062c0ca8197006e25042a7816b02ce09842b98741104e066c44689e70c26267a0b3c14f119e02ac46c8195032e00dc4a0854f0b5e062c1c081670e4219cc33a4167829e065401b88cf0ade143428589e3032a065c4a085af071216dc1c087210e3e1a440a885fd0dca172c382866102cd05462648d0681bb1bc438286e4815705ac0ca8037029e065c06e8151015615bc2b989e306e209820b5c195006e08dc0cb83890b6e1c943938b9304c225344f54151832a00dc0cb814f119e139426f84e913c2278c4ed837104c205442f488dd032a279c06e819b111a17bc4dc8015015e038441386270c2e0f044ef4151832a066c4468197128217042db805500b61f1c4ee40dd832a066c446845708aa279c2f489da8157053c0ca8197006e25042a7819b111a233c0c587410b4a21640da80ab13ce17ac2f489b913b609a442140ab829e06540cb80371282153c0cd888d119e08dc1c485b70c4609b405586430e0a08543d386050c0e27740d980dd13c205440b3c0cb139d05460ca819b111a0e3c1c4815100aa02bc00a82b3035626e20a8c3890b8216dc1c98231085617440d583a70be903760ca8197019a2502055c195032e25041c485b7015627ac3828657019a278201bc14f119e065c1c485b7024600dc38280dd11b2195c32c8987019e25c206ec197029e048c48d8575032a037413087250b6e0e2401b87050c861c0c41d85fd119e0b9427585c50d42066c0cb887d131a115c0c585c10b6e17c435488410e82152c2a489852092261a01bc19b032e053c091887d1236263422b826d032a0374130872502a215d4467823703160854370854d1a6a181c302895f130a00dc46c82e509d61f0c3a086ef10821aa201bc19b032e21f401b8bbf002e00544c185ef12ad03760cb814f024617041c980dd0c5a263206ec151029e048c2d7819707021c8438f867301ba23640b5854d13221b240b3416b829e233c0cd8197024621f422b8575031619d206ec5af07021c840cd8197024621f422b826d0e5615d4467819503160e242db8199069a0dc44bd81051312037416c8c4709be1aac3828c4f221a08520b3c197071216dc2a685491322261c329870482a3066c0cb814f024621f4467819506e60d640b5816706aa0d4c130896d12f6246c1a6898d11b2115c4bc8015114a255a0a7c2650b820e4c0a7862d161d053e0cc82651212075c58884eb05ca0c040cb898b033622ac0ca89e503160e242db816f14ba1c0c382816d029e05420b6c19513ca065c1ac82bb04c105460b6845704da05443e1416d84da05b20b7c26d05ca0cd4193816d82de05b41bc80e111a50c9e19a855708ae09b427582e50f8616940b581b511a5075e1808265033224240cb898b033622ac0ca89e5046e16f41c7818b071216dc19681d705c20b6416e8a2315ba2af42f5834d161e098422b8581064e1c1435a85ef14ba19cc57d855709d2231a193c1991212065c4c5819513ca062c321865d0cb22c1c52e855109ca207a180c265032a279411b8197071216dc39287271726098452e86c9072d075e13285a1065a0c040cc8909032e262c0cd88ab032a279411b818b071216dc1c9837921822d140708329221e1e7c57d83af144600540668b07064e1c1452e85e90aae1e9c0eb8b0f033a115c30380af14aa015411843af84ca16841968301075d16860ca89e5032e0d641a98261069a2b72196c19704ca262c0ca89e5071216dc1968335157a1c4c52e43af833224240cb898b033622ac0c58379065217bc57d432981c2210a193c6430cae29742ab86f28603066c455826904da288c2f58b0e84cb08dc0cd81950316065c414826502420ca444883010b3216842ce84e509be13a42758a01140a27bc504832706e209841d785fb15ce09a413689bd0bda281a2fdc19505c217bc4de43af8b7a0e3c0ca886910b61c5433986b50c86195c3da43718b5e0e043458720864f06540cb834b06a2275c1a68260860306541328121033622441948829071e062c0cb8389060226f400a826905c20c9c130891b140e1cac22b83710696275c1a68a09029a02bc065875513aa42bc3cf86a90e76190c2fd437185c209a400a837901c21bb2193c82905c2066c0ca8121112209a400a8329031617041c9872506a20de40a680e1015e115c1934301832a0994090819b112220a411b818b032e0e242db83af06020dc416c82e505ba275c50489d50bd6281c22b834d04c21a34339868f140a15e438a88670e82226c389c6590e091a360ca819702420d34130819b1122115c19485bd03161f3c81c889b14161b843218d490de6215c42c88230e821c4c4cf434d8b5e0e043468720860309940908195032e0c041a6834b06a227344eb8261114b07244ad85af07260e04452495b871216dc381894d85761c12452c7210e3e094c31b88858bfe1b92180c2650242066c0ca88910b820e4c180826d064d0c061328121075e066c0ca8891065220a40c5837901c2210c4f783010bde28223dac6f314150c061328121032a22144ea8829033622440c583af06520de4070884313de17b450387bb0f6a2b9c42d83890b6e)))) (q (q (ReplayFast.packedGroup 6 0x81c03d45438c0228da286c35b13690e5627c83948a17064433a44b1888e265a224c5d50e1510ce1eb872c883318fc2d144118e1e0742132c45904c9103e12481cc84f309e425844078e4607421d7c2431639085e0028216875319043d8423f800208fa1cbc0c3206d0e0e31a878a81e70bac07943718b0610ca1acc26f0c5906be06081ae86ab174434043538bfa0e0a1a6c31914590d2e3008400842b030410a40fd86ca03f219ac4f108910cb606485ac86570be41d443298ace101a193c601040900d627e8034864b190482543038c8232ba180c56b0ea107660e781d103b6076444b42df85ea045a16ec34705b3158c3814261859a0b644e1826085b30b34060826105770a7c19b82b284cb16cc2dc845b07760ee42e984a484c3030414d42518a8a169c2a1423785aa074210ac63b05a20a6a0fcc6350cd9075e1388363039209420d9c45f0176410405c41ab89a60f1a0c5c63d0b9505be090897682d31b9437086370eb5059e3638b6c82a31774640414f833606544fd88bf01062a6a0a2c63909921222070c09517f102ae400805d8f6e0c0a01bc037032a065c0a2805d18c603840ca8197028a00dc02e8c6303360654332807d80962fe202ec14f02a206540cb8145006e017403e819b071216dc10380791792059c02c89a1130a02ac35b86bd0e0626920b3c195032e051401b81510336017403e88a9117202ac0cd83890b6e1adc35e8703117502ae0ca8197028a00dc0a8819b18ea081c03c8bc90422316c05583890b6e059a0a7c195032e051401b805d18da066c0a78c5b15f2011c5e44167990a17fc44287ff0e09053e0558195032e051401b8c7500ba01f41c485b7029e06740a880ab032a065c0a2803700ba01f40b38885190a05a463389f714be299435e8a5282d300dc0ca8197028a02ac0b38885190a054463a805d18da01f40b4816f0c22276435c86bb15f905be0558167110a16bc1c0871e82db173435585f082d7173435585f282d3206440d91010f2e42740d4848b05421734337416782a206540cb8145006e31d402e807d03360e242db81990dd21c0c3088819103644043cb816718ce0e840d281a90796074c01f8b9f003205a444041678bfe1dda0a8c5b700ba170421281510ba6065c214800d033601cc0ca8145006e02ac2e581f918f217642ed8c8118be0b3c0e84151832e17042db805d08521094006819b00e6081c0ca8145006e31d457c8c5b015601f41c4814f8e0a31f44428c850dd6184440d80dd8f2e439a055c195032e051401b805d18da31e40558c790b820e4c3168c750b5e0e3c1c485b7070218dc31786390e06321438f8c7d18e61bac2878b7b0c262dfa02ec05d032a065c0a2803718ea0e242e085b707260e0484486010d4a100410384050c5a31e406e870518fa053c0a886730c6e32143d286eb0c22205c40a81670c262c5c35f8b7a82cf1bac0c58197033226dc5c28b7f126a153c31285750cea03343254151832a065c0a280370cfd053e0ca8197028a00dc63a86e5190a1bac308881b0f2e172c2e890e718b5037663c86010c5218bc055c5d9190101f66368c750336065c2028411081601e457c89f718cd01760ca807d0156065c0a280370b5e0e04390805d0c6e0e242db80dc80fb01f405540e180a631b2055c037032a065c0a285af07023214055871f01c21af435d8a0c81c346bc4f240ab832a065c0a28037190a16dc1c487030b5e0e0450589eb0d7e1c7c50b407d832a065c0a283890b6e20ec2fe85ff0a0d01762fe85ff081e31b201bc0ab032e053c01b812d0336065409388791236253c22b826d0e56066446582370b7a0e3c1c485c10b6e017438289530a9a0cac03e82610dc20d4469a8d410c0a185c4a2894701c2139426f84e909d625244a5894312a20e9c35a85e30d12425421240e1832a06640cb88cb0b7a062c3e087c310ba0b641728715127e2544339903880fb065c0a78037025a0654093807d127a16dc1c4870512a60cac2a680ab033621e448d894f08ae09b43958199119608dc2d7818b0b820e4c1c087210e3e038431b86e5100a20242fe85ff221e1cfc37a86050c0e25140d98429045201540d580af002a24da03ec037032a053c0968127032e16dc1c4870512a60cac2a680ab033621e448d894f08ae09b43958199119616bc0c5838105ba01f4390867301c2201c3e190af06960b7c49f834d12a103860cb81950332232c26f84eb12960dc44a8407d829e00dc0968195032e049c2db83890e0a246c4a7823704c21b843098d4080bb02ac0cb814f006e04b40cd8195024e21e448d894f08ae09b43958199119608dc0c5864300ba254c2a6832b0de621643a084e509be13ac4a4894b12a219741b8893d04c20b7420c405d8c8602ac0cb814f006e04b40cd8195024e21e448d894f08ae1cac0cc88cb0316017432c866312a2252417284eb0a924444403405d8b6e0e2438180ab032e053c01b812d0336065409388791236253c136872b0332232c11b818b0b820e4c1c0893d064a0b740a8826110760d442fe85ff06f22b9c07088690e2e186449d825700fe01f402a8429045a251402e81b282a3065c0ca85b707121c0c318819b10f2115c0cc88cb0b5e062c1c087210d9219cc2e586530caa25244a885490ce902ae0a78037025a065c0ca81270332232c2d783890b6e) (ReplayFast.packedGroup 6 0x24f409389d4825b04b40b7485b92e22af409189ce90b30cec86e4857897a259c2424553880625bc2a9484386ba074241dc40503a61eba414c5a70b5212aa405c5b30b7212aa3ffc2eb022d1606242858109111c461b4818886a70f04388880a821b04bc086839b0ffe0d4c09c481f84e602ea405c3c10f1730c42fc413987361ffc2e380c905360af409c878b0666179c2128459078904e61cd881d02720cb41d485818ab212aa09cc0c90b8e0a6c181835b057a20741cd87ff0b8a130c3628581027219ec40584870e420f1425585630bce0f7c36e81cd02aa095c1c383208b0316dc2e08580903b12f41f083c686a70e6c2e380c906060a6c15e835b06a610741998581065a259c25545818736130c25e84ab00d2084c2434353819217141ff87e306a6160421d8321103a16f433d481d880210d428e8069103730842ec8c16902f3a2c2ec8e909017171c0648139090e24cc25547ff8b8e13241e383c912e6178c1f0869b0d2e0b4c2c887a508820d4c2118533095612023d8ce3f0bb238ea3d3c2010fa2081c882479f8ec6035a3c0c7810bf11e2e19984250b7211842318bec8eab0dac38f471184ea17e219cc55d0df904e62e380c905360b1c15e83030b8a000c002867b02722094184851f004243740f08711039904e619c838703c20c840e681390e2309bc1398078867314340358067067201e405d85b30b56150233dc3050cf6090c033467b860a080410d80668c1717141938201039a07440f188450d25148e0648522821b04bc305810d1cfe0e6c25382a50cf639bc1528e7b213a102c3e887cd15821ebc3cb881503a6439c32781cd040e168c3888243187519ee73e85d91d021e2c17e879f1c1a356c089810b11f5182e3d8860b1cea171c1308e131d0e171c84e840b0f9a21543f884b511e23a4428887551c51195673b85111c55182e3d8810d0736129c2e382610c160a9432a8e0f074a1ebc37a87cd03a61fac40a81cf0cf61932305c5c7054a182c3e887cd0ec61fc406b8473021612b425a87a70d223582305c2a5074a0e8c1e583c7095a11cc3f5875d0c16035c00281e522751ec63d88c1d1d1617643e7ce910cdf0bf42e382cf053207440e7835d04e219bc8a647b1821a1ec415287cf0fa21f343cb87f1102a069c32681d3039e19ee2e38261059e385433d84728f9f17141d283a3080a0f2c20083ff0a0210d48bf87951062069c32681d30d4207343dbd1510bf11ec62e287b10fa21f343b187f108ea11cc28084ad0802100c4b783c70d22108c21d83e100d22e643dac10b054a035a3d8c5c5074a1014200850108ea1e7c3f5860b8eba0a9406b860b021635723d3c2cf0eaa0a6455b908f01c6274a291c2cf053504360868e351c6e171c1308e051c72102c42a84ad096a148c71f479f8d220f8c32881e5086a07340e79151066a17e2086ce3b0bb238fc3c58e371c7a0e6c253810c8f1706ac16a8bb8821b38ec71c85d91c7e148c256810c8eef079401e45238b8e0f1c2f182cf0d3504367028bfd0b8a215423984050fd610041ff904f087610d41d183cb078e12fc03485230aba14947208e1903061bac0868a028a9315241d2475b8bc61a6a3aac2cf018a0a6a097c12f092619d633a8e4e8ea3177474647239c7a123471b46758bb63a2a097c751025e1c8c2ed8e471802392c205909d0bb21f2c72887db099219d40288e1a8ea304bc3918e4d1ce6305c742840b213a17743e58e8d0fb6132402886751c4d1cee064829a8e4704bc35cc7230bb6305c2ee86b91d191c8e7268c010bb2394435cc4c90d721074211832d075214a41f9914700d11ae626485c70b8a10041ff83530a3a14a421a80690d5a1a5c44e869a842b1c8c717412f842a04bc38585db1ce6171c74286b900a219fc71347278a461002260c3e109820f1a097c2150e4e04bc385c5db1cf904be2e385c50bba176c7468c171d163a143858401080625bc202842308760e9403487d1097e1ab43cb8691025e1a5c34d8d5f06ce2e7438f90b504160c6c72e470b9d0a140438584748e5b09bc12c4727842a1c8e2ed8e3a842b38bc7278e49042a391c3128051104a386a10ace4d042a1c3e2ec8e50842b1c3c10a8e068e1f3924727839b0b8a1c3c389896709411c4e2ac856108011c3e725870f0d22354c06d85c7054a042c47d83b502260bac34d412f8d22171400089cb078e25cc21d83e100d2108c200812f06191c3e25684730e171fac37ad04f0c160e92379c5dd095a393c1e383cb07461f3440a82a50cf61932377ce771d0211cc3f5904f213a3a22376c49318391ba62498e908d7b0c6c18146bb8ab201a235cd09d0f9a1fc4029805108ea387428788251cc51a461f183c68d1b44e41d146818a1e38b233fc319103912a61e583e3026207546ac44a7895216c4253460b854a1e3440590e70c16446233ac5c7018e121424485590a0214b41f8842d0786451c1ef80688cdf0c14033465f83521964327465d8dd6184232cc8150f251956705840b1c1d18967238e530c47392c303c50f0816214a302c3a50f5e1f440ea87971aba2d9c6aa45a38b4639622fdc42300d116b62db853f006d168e1058e7a8b43124c73f4581870e0ce419d81b38b8a0ffc0d980788ad70ffc20184050a0218222a4c5010a91155e1ff854d905e100a2a4c4050801151606c90e70296)) (q (ReplayFast.packedGroup 6 0x1d743c68001054a1512092c12501b108561b48184836717142b54169a10e0b3c2e385c50636092414c820307060a9a086c4ed094501de2e28221137501ce03980770ad2437206ec10d01ba270c0b48261115606cc24582150192171c245848510b222040288352836706cc0b4439f8b0a456a0d9c39b11560cfc1a08389070e0dec4e180c904c205bc15085c70b02130c0d988d904ae07340e985e70f5e0f14202888508810d4e72b804f1c4106ce2fd81b284c3171441d82b2847b19440f281cd039e0cd41a9416984c2107430289c30542171482085a105660dec1c3834106860cfc19b883b0d720f1c1e48973079602ec1d1823d00f21f340b48147080a1fc41cf85a308ea19f428886808d73171c19b829f0b8a20ec19f8341070e168482082a1095a0cd44848781080a179c03c8757078909864e1800105660984348887884c300044e185c704c20acc20b887903ca00f233ece6f1ce2395c10581a90f2a19ee880905d0cab434c1d1441d8c0a270c20e85a105660dec1c388b9126a095c82683c68c0b38e439186051c6a195415085c72082354484e82610fa2381432fc10b0f3d195630289c3000224ec256869110f20aca302cbfd138638ec2ec8e3f083a0acc33d82cf06f60e1c12b81d08387132c1e340dd821a037406485c70386122c24284c90952177437444a99236394210ac0c90b8e121425e84c3090e171428e821507120e3c15942158bf601a421a83fe83870374302821501920a8482081c30bba197c26484a901ba181432a465f9cee3584744840b03aa1eba32ac0c90b8a20ec15982e7064a0c641cd85c702de16042648e7700a238aa0e1c0dd019241043028215054217147278e4b1c8e102c84e81c30fa21f343cb88150352193c10386eb0406394c19b889c8c0b1ae406e44a9878e0f2c0e183a302621f443cb81a90c0a12a40ea840b1ab918962ee85db1d1902de05b84408c0b225c72541c3874a18143e88e4b114a390a06ec39b0dde037415085c7094e168433e878b06fa0e141c782ef05e20bcc173829f0d36070c393865521e218942ee8e891d2238fc32f8e928cab16841e383cb11b20e8c3e887cd0f2e1fc40d485a308ea1bcc32a47278e4e0f1c1e4897302060f8421d818902aa149403447278b8a0c841e383c912e60f8421d81590e4e01a23c5c39b0d220acc1c3838906820cfc1e383c912e60f8405d807902b224cc212467d8dde168406e82a10b8e171441d88dd05660e3417782f305ce0a7c34d82fb063619f431285dd1d023a247488e771d261bac46d467d8b42171410a82590f4e1e2a0e1cb5b14562ba40e1867d1ca11f86190829e8ddf24dc25680dd0b8e1f8442c82b306fa0bcc17390f10c4a177444686ee90b30d0419b829f0d8a05023f0c4ad126e24ec3f080dd0542171c49e838d070a0bbc17982e704520a7c2d084ad000600144488781074621641e58933078924f62568937127616843f080dd0542171c159838706820cfc19b829f066a000c00281ef0f0324244488405074601e41e58780927738dc71a8c291c7124de10a87e1095a037415085a1126a0acc1c682ef05e622443c5c5c5074a0e8c20283cb0f160ffa49ac4ad05420e1c1a0833f03661014484c3a511231f443e687970fe206a423985a28ddf1bbc4488e8091bb171c2e2830f053e0d8c10247e18fc212b406e85c70b8a168441d82b306fa0bcc173829f063618942ee86ef111b133c46e46259c9e1894724483b860a0cfc10147e181ba22e42e385c505660e3417782f305ce0a7c18d8319083210d41e087e08833100c1ff85830ab614fa0acc43b0bf504be0398b2100f503760008289018a03744b9869110f20acc1be838d017604bc114807302b24372097c5c504b2081206ec0c10b42000415084ad01ba04bc46c8419070a0d0419f8879082e01ec41d803c88330e6c06e85a1095a00040978419050a0a242e385c505660df41c682ef05e20bcc01e89350dca24242d385ab084a223249ac001207e2bdc2d981590619242625689090dde177448dc5d91c9924262e388dd8e3e1a6201ec00107c600f246cce3500a638c220cc0c5050a0a24000858315d6094429e84190ab601d4186807b016a0cfc114412f842a04bc3f584730e171c2c72440dd851216842e28203040a081c19f82b305de0bcc1a983c507960e8c4e587d11cfe037471b48d3832e066c03948cf866e0c9232fc6eb0cbe193c72b88312202427243cc341067e21e4467465f8416197a467c38706820cfc05d80728cf7171c2e2867b0d4a0a7c10282c7054d232e18d8202918f0b3c0e548bf8a1e196a45dc5c50512270c101833f0565197e375865e91730cfc19b86a48cf70c3c33d48ab93860aca20ec9c300020acc142838706820cfc0e7807b00e6079420e80ba8d871bac36148a9835218444088790914b082c882489d85660c6c173832491370b4487848978416390a09cc363054d04be00082a10b8a1e3482781a9074a081c202840115d601ea086c12f02720432448c48d1d211bb673d848d1d0d04e62d086ed027105660ac8569111b08a4891488588be01e2440c4931c5121f61b5869890f301ec23280728ddb168437685c5103a216c2fd840107fe147421a80688bf710742fd485b8876258242bc1e5039d168624785a090870d6c421416f8b8e215a096c85b025a) (q (ReplayFast.packedGroup 6 0x388a310c14b061914260628ef2821303142e88021029a24cc0248ee280432204284814d0c42008406280c901b601440238e23112e0a94249810912ca35c2440c02100a222040a68021018a03240298f02910305343108021018a03240288c711c461c347794509804201440a68508804300840a680c90c4222e406288a5110223860278fd09103124c1528643019206744c38e5911c22202010c14d0192188445c8493054a0314452819d01b60084021893b1cde37d408489651b2d24ee3218987110303746d840218192254c06480c5114a261c72488810192304420e80211b6122e60a680c90c4222e449d49539cde341c3868f9a917303244c388b8914b254c711462180920314064814d009a252c310804b1e05188606280c91e5218842ed8ef28c4303240628c710082008444b4509818a0324452421785420a62084c0b10212101428485b107c6085a084c493054a00042a287af021218824b2c1d50cfb042c33e4953930e252a448c8911e39252608580d6928f176480846ed80a21bb249ec43f087201a249bc4cf126b10fc1e448b98b9a39fa455c3c912e6171c21d89d09103402c4c38e7a87df163c04b41b3a20241741f7414d8366053406288811123014c0288f04910305340d98881018a07c402888b9111b176c797488582960362440c04d0365182e2478978836717440d945498a7210020d9c1b30a9203140a68f1d202a182c376c04f1fa508f634885cd0479182e0a685db127915260a689871c7215244c3814d12f21d8c0628e250b9a3a1c152905301ba36ca2a4c14d130e11b42e686ec836706cc062814d00923c720d9c1b3029a03140248ee48367123c02480c5029a171445582a50a9225e43ca8763232e035c0e98109021600f46b9415b808636ba0a6c5d10366014c06281b308162c2c02887d10f2e056c0a6860b0b9a3c242a291970212042c0e9803d1ad506ce2e8848f029a056c4bc85cd03651f3e2ed8f4483671e5c3b180c5036611c43abcf53009e3b82238c2a521ce465c06b820b03a60424085803d1b0d06ce7eb804f1e4105a623883f082b7056c24781b308162c2c40187d10f9a12b425a87970fe20144478850f008e174406281690b9a1a443ab85db1dce3cdc3378d748eaf224477c8d690cdf042c2a24169818a07c40e087231c561d5c5fc8e2d02d238a20d9c5d1029a056c062866f091e25e43b180430f9e06cc2ed8f67110225120d9c48f12f21d8c0d9894711031bd415287eb11091f3e3918daf0b9a0372337c1f1126e09862ed8f1e82b7056c130460b9ea6014476e4261829a012c0628049009a3c020adc5d102b506ce76d80511e89056e33d8831091e25e43cb814d0b8a012402680c51dc224d487386d3040e232c792414d8ba2053424780c5130e056c4bc87970366098470c804f12c9098632190e70676082c06e8dac8367123c4bc8797036617140208049009625b476e8f071b7e176413089771e15056e0a6815b130e031430585cd009e38a2305c9870b9a397a0adc14d018a01240258880829b1744305848f12f21e5c3b181b30c86261c1cd846d12a607c42e385c5018a271c3e7897f0bb2176c337875700aa10540a6815b1006252406f80d48eaf190c06e888d1b6e1d5c6d5466f818a190c4c38e1917f2386c19d866e92ff190c71d833b01ba36d23e7c0c50c86123c4bc879703661714024804105be17642ed896d0cde3b6c77d87cf1b7925b60008c5b1792234c10390e68cdf22ec0628987004219bc6e442df818a3b9c4c490e705be3cea3e7c97704c1182e2e8860b130e01242e6896d183a19d42ec88bb0f9d182e4c380c50b9a31f47148f370082371c4bf80218c1601dc124824300412626247854910621b4a4c3c5c50a99261611e86909307014c7ab415988060564200497f8bb63be22a6c6d70a9925ee21e86d7106d25e63fa87d10ca919ee247867a92ef256c0ac49718bb23ba22a4d10120ba15224b2c5c5191a153471847e79c76327c4b244318fce10c24b6c5cd1d1634e44b2c43d106d258634d895f86ce1e92417c3f3105d256e1f08957897e0f1a4a9c5c50e26259c251454d923210f42a6483b819220ea4a8c49108e9253e74b88cb1d4d25361af81848f1703043c54909819224224a5c0c91285251e2e68fa0928b173480c4943818a3c6a4a0c5d11d5524fe7b280c71dc124f67ce87231ce1107620a841d20a524ee2e6900e926f3c0471087231de124d62e68f2092673d547a387231c6d247e2e68ea2921303040628e9c91bf074c42c48db8b26061246cc5cd0b9e3fea45cce251e0a1c8c77a48ab8b9a3cc2452c5cd1e55225e06280c91b81082610490e686770844873415b82b60cec1a2c3450405224676d87231c3122366e68da90e46372a442c12511e122062e68f0890bf1f442a4c54911e11e0642f878110f303147714781818a1e04793485f818a3caa42cc2cf039d20ee0608eca8f4f14e4201479f824e03623c5c0c51d311e0610590e68eaf0b3c5a591968e4f1bac88c47238c2a1c362e286f384961c3455041b3891a06ca377cead017e3b9a374c48d123d1ae615284910cf91a0642f91968cfb035c46f91968c0b123c1d145a389e6045210bc0b10002085a16fc2071195085e10b82df00751516152849301ae107648183a486a70b3c55042618922100428084750fd6) (ReplayFast.packedGroup 6 0x8be2ec8f5883d717bc34c405782d207ac146802100ae08bc021830d0c0225ec0248c0106ae36aa186c057045e272c21e81d98092076213cc565061907660278e42822b25fc84581d9052a16b202bc48f045e11b401080011396182c21a843d0e9a1d8c310860121161f6c2ec89832256015c02081150542035c0858ba306ae353208ad12b037e277410f9113079637841e386890be1015e06d876300420e6c6008e511aa60d5c4ad86f1021636ac13c8115094e035402b8872930700844c189df017e317c1ab89e1808236f24efc021185e0d5c0208db89307386c05f8e068fb718040108e4d197e0d5c0208ddc8c43182c3b189cb087a10ec21a848f045e00043ed85d9130644ac4ef804b008232b46bd8f891ba6042c4ad85fb0c4203524efc7630002390c6008e511aa6256c08580d5008a052c6d585fb0619260e4c180bf12a5260e703804b1d5d1f6e7c2804b1c99186e1c0839304ad10762d985ab08c214fc1fe422f8042000447f90b103be0e041c985c10dae06f412b862d045e422a0b4c28d03d605a420e41dd8c3607723e5c053009a390a377c04d008e36aa0b4c48f00421bbc2058b0b00a21f2c3e687db0fe205a428780531352260c0628eec930700844b6898293bb06f40df81d3043e1ce46a64983818a3bf2377c021135219b401089a90dde25d60278f7e8ddf32d4247802112da3e944ba87eb209e0e9420a8dd7046e0124723466d818a3bc220ec41d0cda260c02886ee930719b47b3441d8cda07ac146848f1ece102c58587cb0f9a1f6c3f881690a1e260c01089dd0b92215425a804d083a0a2471d49dda11a3de24edc0c11d5519b64ed866d13ba014c0628edc93bb19b40628ee093b719b41468021018a25b47708eeb12272c2c287891293af18bc11c49b595421cdc169871f0bde1a5a336c1eb00a23d143368879809e3d4a336c66d1542012471a466d859e09562ec8f6883d70a3443c89b503d6176c4eb89d104aa19b40258f07017e3b124ebc5db04aa03040278ec493a310f44e5c48f139523ce06089d684ab0084300897b0bb60954336804111e602fc63c83571b8923ce62583571b7519b670880bf1c4d09562ed897b0c0200840218049182e0d5c6da41eb90f20a340f589b4847f010c0248db484731aac33641eb818a00844ed85db091e272c21e843b086a036c0e0800118f2389c0208dc50bba274411f8f3903d6256c08582551e0e04542fd806904720c342b288f293b7123c01080430bb6272c027843d13b2177411f49d98092397211fd08b0c7608fc10f8e0093af031475349cd818a3a5a49dc0c1127526d614689b5139927460f58d74939b26ec2058021091e2c2c02987cb0f9a1f6c3f881690a1e176c2ee89cd0f4a25b44e7c0c51e1527360628f3a8f4b03143d249c7818a3c224dec0c51e4526ee2ed89b9818a3c7a4dbc3cb0e711e863d08738936b21e414689b100a2013c4da848d0bb600840218fd5000240746fb85130dd6087c5ab87f2936b176c01080010086406431a82b10b9606fc301821f1bed26c62ed802100a225b40278fd4935f087c0df441988320f224d2c5ff040921e62ed8879133303147734879851a21e42ed848f139610f40248e3a90f301442ed8f668f530f8c0f281cd0bea00ec235915083d707ac1f187a9007903ee07d81ce851b03240108879051a2694064828d018a3ca44cc89ad809e3f724ccc0c9051a2664010908b0c76177481349a593523ea24ccc0c5201a0144794428d819221e401080010bb60a344cc49778bb23eb2146c97700420004146804f134926a600081df039e0a140de49a59f02336447f428d80420004845897b051a08fc0de821f03be37640208e4883b3076484549a18d5606fc16ec66d05ba19a24bbc977004200042ed8999818a31c447f8ef282d71aac2fb816b132f0f7c3164977804200042ed80511a0e23fc7cd4879819225dc43c49918bf601a44c7c52507f926362ec8f709317176c7a34989861608840ff4977819225dc02780491eaa25ec71b497f8bfa418a4bbc0c900a23d924b6c63f211925961f189ec8f530cac2fb41dd8f5243a40ee9199039e06f413783631386019a4afc5dd1ded254e776804b1c35253e76e804b1c3123fe85881df037a23fc0dd49418bb6176477d493f93860a9a48fc5d91f451c3634d869712be0f22379c3610e410e460628f028513185437941d9852608fc10e81d8846f000410f87c5037e0a24156890b03fd041608282370e1a0e442c9914a912f1c4c24047a592c63c1a33dc5ff1fa9062e2fe818a883b3d3c4b18f4c8043008420e80c1018a3a7c06280c10042107448488970b8a247c305867b0f2e20c487386d3040e082c4a7441d81821072386c391020a024c11b441d883a008402880490e1a261c707470d80423b4a20ec89700421e94028804f009210744c38c3f1d7e1c3476a85db1d651076247819d0b9a384c152841d01ba36923d2c0c900421e944c380491c191e9601080510f4924ce0628e9e912f030401088970ba224ca49dc0c51d3524ce0628e94912f00840288941130e174401080491c091e960648ed0829b0dac3d2410585aa134c0d581cf006a0412010c0c9004104262ed8f568043225c0a680210ba2042445cc5db1edd22960628f28912f1744010814d0096013c0298881130e24fa440c0c9018a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31409e8601211625ec20c843b052a0454462801f046e01240218db2846f007c79785db1de904f601e819f018a04f400f805111e6220209ec02112da04f20cfc021007a258c00f863b211604f402890150f260b3c55080491ce104f6062801f00423cbc63a8f351e3a123c28784750fd61e3402680471c4a370c11b8ee50bb61d3477a403d939600f409e89b5003e01247e9843d1cb504f6028803d936a0314499802107360004631848f0c161d8c78385db1dda23fc01e8edd1ad6042c06b813d05420a9431d895b033e271a4dac053009e012c00f80c513963c7421e8e249363163438d46f58c5e1bd24d6d04508e525962ec8ec69267007c0608933009e3b0a01ec001007a25924bac5d91f51257e4f58fe092a717742ed8f768c6318c484649438bb23eea4a0c5d91ef500f60f2803d0d2124ee7ac85d91ead247e21d83c89213042c07440f1881a376a01ec0f1007923ce2ec901491c3176476b48819e66014480b4859995a176c67048338c5e067a324c64908e51e862ed8d9e8f27176c7ce470b891a25e232ac48d0ca91bd6355870c8dd3176c81044718bb63c1a186c5db1e750b7e2ed8ec4842f144c3744105817e041202bc7a10745007e064805708e2007c10b82df12f6012438542df935a176c0278f8080af182c3cb8471139610f400f821700ae008416f908b0c6a0a54352820721ce012433a42df88e2272c21e8217003e0b7c2ed81d885bf11c44e5843d003e013c4ec4217804211c44bf801f00ae085c1868293211625ec3c9863b0c6a205416f85d900923a02186c217004211c44bf801f00ae1bd42ec830d009e3f82186c19d059e18ec186836b83a245341bd837d10860dac14c86990f531aac15946f5842e26b400f421788e2007c02b89cb0c1610f43cb804f052627642ec821700923982238c0c908e21ea437a82a31f351bd64e5848f08e21ea400f805700421e9437a896d0c1e21642ed90191066407242ccfa51f4220ce289865b854a196a37ac02108e21ea43d2863b0b96007c30189b112e911c60648471003e015c010896d0dea20cc3058051201a404c2ec86d32022403c167863b0d56074434c869b049221562c6871e8deb0084238801f12da015c3cb874d0f5201247398e791cde1764289848f139639dc23a860f0fd61bd473a474d95421cdc125828f03a6461c0ff44718182007c238860b00a22382238c01f00ae0084000874d0ec61e5c02787a91faa3f4475f85d9091e272c7ec847112ca21647eb8d8703a626dc4c147a980a2007a3d2c66d0f03176c2ee901a8cdb247c7cf45098a1216b62ed85dd1fcd14267c285038bb23e221f8c5dd0bb6409a1c8c9771f510a8e2ed900c8473176c7ea401f81920a8c45283f10546229400f80c5047105ae4a0895f1e7104f678585d91e0d007e00f80210fb6008400f891705460e4402588810a9a17240b587d1027a279a0b5c0570722012c440820b033a00843cb8781034a074c0e6824702d50b7e81286d3205104f636b843d126e0f141e483cb09de0e8420283fd0a4a04f403484690cc90a8e00f8057033a008430587970a060a8c300908b0b5a1424062863505be3cda2d6c0210fb60a8a284c5db0bb216b2151c9cb087a031415185db12a5140e00f860b0f2e015c28182938042422c1498295039e46243524503939610f430582a30bb2140c4e7804b018a38aa281c797087a015c10bc63b059e073c0e881d304e2095c0d38843042d0a8e0628f070096389a00fc01f114a0a8c1f8c5db0a110a8e00f8943009a2204452805307222a8406282cf04731764796419f8d5608e433485630945007e479819f054619b4305848f00ae0084205804d12260fc442a81b30a0612b440c8047078e0f2c00f80c512da1a446bb42a3921201fc151866d937619b2151c60b091e015c010840b12260fc402988550366140c25684b51032011c1e389cf07961e9400f85db0d2235ea0cfc9cb11e6015c0108001033e0a8c4dc85d9137a1ea44b1860f018a0b3c6b78f21039e042c0e986b88c1f277437842a38042102c026891310aa12b425a83c7018a25b479f8e2d126e18ec4da419f8c161e5c02b890900fe067c4dc85d9137a21640e981a5041627320cfc0570c16123c010800108160fc402988550366140c2568819008e0f1c1e5801f018a1ea46b5401f8ec61d34085873901ae035400f819f0546183430747a58f4a3fa2484c9091276012c4e6c0c51e0124ee0628e209213013402980c51c3923ce4848021139a24ec489896d11e5273649d8053018227324f5c5d91fb927a62ed8fdc93cf10f418683c507921a3c07e841d0136454455a49e5887a0f224f1c3e10d6217c24efc5db1fc91f762ed8fe68fb3176c80d44778b921aac85986c90cd10fc620589df085a0fc43ec87dd209e1fc41d090cd08ed277e1e283c9079612b45c483a093bb17244c186ab078225864b0869693071aac0b685f704fe30c22d6c0c51df50a360248e2e82d317647a6405782d20084146908b0b5a18ec4bd8057130626662ec80491c7d260e0b4828d0b5a015c02487e6929f176471f45ad8b5a015c2ec894f018a3ba24a7c16900420a343edc63b211516b602b8998861b07440e7843d126e093c1e2871f03d50a36186828d00ae05a42d689cb087a18860248e308b5b013c186c05702d20a344e880c5129d) (ReplayFast.packedGroup 6 0x1641e581ab02a100660098059032a06642cd8019024604a40538017023e235a094c19b032e066443d80171199048e0ca8199018203fc2cd8059079606bc037861f0b5e0e3c0cd85c10b6e0e4c0f785d1078a25b429f80370522422c2e581fd22b9029e2cd8019032a066406080ff002606bc037861f0b5e0e3c0cd85b70726029c08f888903de17444b6853f006e0a0c065888a814f066c0ca8199023e21b200cc05900de187c2d7819b032a065c2db81990032006c435886d0246048443a85c310dd0166037861f00b201bc02a80c10c3e06540cc8a730202000c05383c10f3204a46408049184104a6060806f000600340cc8195020212b42cd861f02522654638412983320654060810100aa000c05383c10f320034256859b035e04a42ee8cb08253296c024812894b70e8c3e687f108e601246084059a0860164449499598ce0ece247892e80b306540cc80c101fe04042cd806f033617042db8799012a0f0405386d714ea0a440fb81fd00b2172c1d98426917b176465f48ad8336065c002807480df22f406081af14e601bc0d78995018229cc45648bd842600dc1c08389032a065c0608143064217f40cc80ff052229cc2d785b70e42083c45e499580a632b2456c5db0bba34f2037cd150bba32d202fc19b032e234c037807480b3066c0cb805f132a22b402c8a5a94ff227c03c4a7d832a065c0a143b18762121a53dc3db214d29e61ed874494ef0f6c0d54a75800216bc0ca81970b6e00dc0a0853c94e706540cc8a6a94e30b3c897489f913e297c53889a98ba226a2538c389072601c41164a6f8b5e06540cb85b714ce14ec536c0c50285072e0ef81ca94d70b4407f48a78b5e16dc1c0803713ba14f244fc19b032a0e4c1c0889f114e33840258c1694cf16bc1c485b707020c842a08036914f229c1c9838104a6066c0ca80950bb63002453c07f0c39053e0cd8197114d021e0cd8195010e053a2c0c4c90b0108a61c48228863f16bc0ca81970b6e050c0a0831f0a751eb62e085b707361eb45418a67018229ac5368393071e07bc01e8001032e066487b80c9175e326465c8c4518e2042c0ea9099023e2332536c03d0002066c0ca85bf21ee0324608804918e129ae000819b03322cca534cc1d21ce124c88183a494cf1eb41cd85c10b6e2a0c8968389072608c2532c6d717f910962e085b708491eb61c4839300de08b230dd07513b900e60cd8199007101be30d806f02e61eb2530c0370b7a16bc0ca83890b820e0453247ad8f5a000c01e8c110096336203ec04f00f91eb60cd819507260e0444f461b87361eb436b861b14c129961908a63818a0552530d0b114bf0e241c9822894bb014c61a4a598c760a6a52bc3610641295631a90fe94a715842524a398b9e17da51bc58b09a928ce51281d106d2019a0fcc2b10baa07e2517c75d1291287e50f8116945b21dc01f48cf859e233c2914a2b859e2892513c6ff0e0a147c2b189ec944b073c13881d09447091c0e64a218dfe23044dc870290731c8441c858d0751287e27984f90909287613e80bc943713b42b18068942f0d8c1ae837d06f60acc31a829e83070d940818182942b15f4392826d0c2e42b2509c3090a550fb61f6854b142320143fe851a941f185c3138aab0e2d28361ad82d6850311ac1404a0b843e07fa224c63505621122504c5650949281e1a081608fbf0d043ef49b9893226e24ffc2eb13fd28161238b1c82730b9c4658139210d280e31a829c94031efc85849ff89e6299a4fec9fd0a2327fc28885131fed27fe7fe85151fdd27f678c8f110a1e3c3a4fdc9fb1dd63b8c2878ee093f73dcc28a85131ec927de16382cd030927ce22e873703c218b2102c601061e092410248f9801e23e24f7cf9d1f1a10546eb49ed8c82032424345538e26154a4f5c55b07e615024f3c2b10baa06e24d5c0c11355277619289f306050d161a2814093b327647c784911f292766249848f1f55273e26a84ef07892736181852b04a1272e062814106ca0a7a4e3c21d055a080c2e285c9037e000414e48db812a236c04c473b8c821cea4dec63b053d26ee18c81fe85030a0405c444988920a724dcc633090d26de1b1827500cd0d660ef85d103720d64858455389da154a4dac55909da160c0344983879617da4a7c2e705da19a2499c58b08811eae1de83bb09da1eaa448c3df221217c23f2c42107751d36246874c81af042c3b080d68cbb105432e406d80da1f923b7c5cd0edd11d60058474883b116c20e46ed8dda2242198c5cd066119ee2fe867a8a4718e429148cb8bfe232a23bc5cd08ed23fe2ed8db491e7176c72e4881891e1d3242fc3e30bed1fd623391128f1b08f43c647e78ba223fa3d3c5d91b351e4e2ec8d8c8f1b194434883e303ca162c2fb84f109a90c562ff83148edf19441f189828e9b1fd442f4615887a0f12198c62f06610c5630a824b0ede1cdc100831503c61a4a2a4c5fd0a91182e2fe87a68b77063c0c880d488eb06f40df81db04451066169824f03a10a560c6819101c904f6287813c8527074434c869b0b1a1d5211bc5f7033f09fc316413d8b76427208ac53f069500f6236803d0042067c08a813d0c02422c31a82950406081c11b860b0f2e25ec14990e70092205a149c97b0092253c3f342378c161e5c0628237052605aa11bc9711dcd0456010803d12da)) (q (ReplayFast.packedGroup 6 0xe4c81e42418c7600541c7838905361dc415941cb871e0e24167852320ea0acc0fe81ca84530324098863b0b5e0e242db83810a8208a4167908b0fc108a609885af0b6e150431d908b070216bc09885b70a820e24190801500320e0430d84c907f241ea0a7c631029e31b2098c5cf002903865be8014814f00041d84087802a01f62648b7c802b00540ca8197018a084c0a14075a18a039a00ac0e1002a1b5c44940158262038403a80a7080a00540438241173e316c08586d70a8a01f463e8c6303331804107413181c201d40538405002a013c0248131010e09045328199180e2e64300810b0a8a3074378881a83331b5c07041318b6e17042158074823f143c3d940e1884a01d2053c5b70b8201d40538055084e1b5c05380411815029e03a842517b21b5c10985bd0b5e06542e08a63023d01d607080750262152463380a70dae04c603a813118ce014467941319166038203ac075008204c203ac07503320e4c1c086d704ae305c2ed8c0103a20b3c28a419980b20382098c0e100ea15240988bc9033201bc20641998522012c5ea413181c201641c982410336065c114807880eb03840cd8197033204c403a8bc918da01e444f806f029f01345fc4075826203841c78195032e0e241c9838105720c7c46a814f00e90ae6098819b032e227c307807905710c7e0ca819711aa0c7a098c19900aa084c023825d026231b20ccc043023a141c08e80e10336065c037819915f2224a0ccc0e100de0664206c04917850666070806f0bfe066c0cb8079040e01246078bfd1826102c5e38a6881c316bc0cd8195032e16dc206853f01c204740cc860f0a8200dc2cd807903ee0254318c04900a2303a2cdc05117bd0a4636b8bc28333103429f863105222f52070c40d033206540cb80e10b3603842068c630c63084c1a540e18a7e0382307c19b032e29fc5ea40e1832a065c1098a6d042600dc0cd8195032e299c5e48c6d00f201340fb80e08a7f14fc3078047008631b2307c53f00aa170e30f825c8a7f10340cc8195032e14fc2cdc61f018a191c0a1850119de336400a838119c221446758859059e1b5c8a681d08a7f1b5c02a88928a2b1764610440d808a1032214c10b00391036025840d17861b5c0298bde881b07c4148c21314c1066617d8213006d054601b85af032a065c2db88af0a7d04c60ca81970696050c063803d1a0d01d601e8be0802b006400a8c3f00ea2f14109804110e2422421e8bf48247007c00140758032005461f819b032e19ac61c807500021b5c5fa80190426012453e8c2680eb066c0cb8074810f001414888ac80bf17042db8428802b005400c8a5c802b006400a850100be00dc18d8c56802b048c00c8015189e04c431880868263006400a85cd189d021e00c8bf507d6005462785af0b82312c22080870bb2314a043c5af0b6e18bc2e583c9099214ec01b81fd010d048e00c8015189e066c0ca806f012e312c2ec8c53013f1734307405f8032140428a850f184e31140638a7c802b00641c7819b032e0e243218015013e2f1402f8af90565017e00c809f178a190c00a805f071e0e244c0405f8032066c0cb805f11a6054461c409f803201045fa86d70032011c61f4081879604c200ac019013e30e400a8081178a10546234081813e00640918bf50d2a30e432185bd032a16dc25582410b3630ac152808113a5005634a8019013e30e432185bd0b6e0664255859b0b860e943d687d10f2e10345e288d3048200146158b9b054a465c00a88fa881b0064091804117e9048e34a809f0c8616f42e085b702460154255840d0b861b5c21345c3832e066456089151339103600c809f1872048c20685c28d2b006404f84931871048e00c809f18722f141208c2b054a1b5c091407580ea0a463d688d28483066c0cb800b15f2017a091c0190c86027c2de85b7095630e4249859b0336065c0cc88fb024601bc44f805f00f2002c002840518562e6c00a87ae8247006404f86430b7a16dc25581970712066462b870104821bac623409f8032066c0cb812317ea027c5e2800d052201d44698c2b080a297c10382a5188e01bc62b86eb1151027e00c809f188a011c0218c3f184e191e063853514f9170e36b8c3e824701fc0914291801a065c0cd866b0bae06fc57c889e824700645fa819b032e010409141af8c8e249204fc0190c8616f42db846d09221294148859b035e01fc00c819b032e027c091cbc50cd6048a2cdc19b032e06644508883019621ca148c46d00322fd41488c270c3e209436b8a6e85231b5c00c8051187d06be5cb8b9a82a319ac44f41298c6e1a6a091c01917ea013461f4059a10e0c6c31f805900de17fc1c485b70732083c38281231146073a091c3930702096202cc059078d047e63380a78092302a02cc5ff178e16dc1c480a70b8e1c142e8806f003216f42d7839307020c6c8438059006e1b7c29984d50d2a096414f88bb0531029e00c85bd0b5e258c053406f833606542df86d700dd029e49c84d480b317fc5e3896d0ba20162037c01900de187c18d88a680df17fc5e387e900b316bc1c485b70c3e0c6c01b853d113a1af201cc63f06360a7a00cc0c1032a0664535801900b20f2c037861f014e32045dd8039000a010c5f740a78bba06bc0608a73117a331200cc1af00de187c053801918bd029e00c806f0c3e) (q (ReplayFast.packedGroup 6 0x48439483850646158c1c984ed081a29242c68a4f05c613ac471841701b6131c0eb42e3868e0cf41a18a3d0d7e0d3c1a4895d02420c8c1c3832b05c61c5a050c347067a0d0c51e834f069225740908729031e0e14191838709ba0d7c3c189f90e86420c1b9815309621f0402a8a3f0896111444a8a41017a02842b387c686e70e1c1c28343068e0d244ae833d147a04841a7835f0f0a1fe426e837b0aa2153c5228a4901c616a427c88e301be12ec3398677149e1b2c38e40e3868e0d0c1a4895d0a9e29242a380e300d10d7e26e8729031e05dc0ba807f010a036c06f889511c602ec0098031147e111c1e986711012154488a8a448657063c430886721061e243a0815302ee112c02a807f06e5038e1a3833d068628f41a7834912ba04842c18587148e293c33b832b0e32219c3c4817501b6038c06f8a3b0ffe238a195c34706860e1c171c61704bf18b452542278ada16442c2858b149e292452386bf0cee1c520ebc1750f06420c4fc8729031e054c25181d70f82139c2758a3f11c60e9c08d8a410062016c44a41d7888e111451f83a71481061e32b86b481a3036c1a3833d068628f41a781750f06420c3a189f90b72110c2d9834912ba063c191855502a6016c44a846b08d2117c5258a3f14861cac25887c1148e139c2748a4d11c6195c17c84cd094900be0908127137e29242c48186804b0c8c3c1908302a601543c287d30e8627e41a3834301a2122c0658385070e00bc08b811b0062009451f84e103ae16943958a4b08d644841af85670c3610aa0ebc3470686110c2268a410143159c5cb842a805f16e427f84fd09e602f45268a3f148e00bc3948a1909620b8c52187bb10ee097c5184083947a0d3c090818d070a0c8c1c3817502ee036c03f811702260cac20b85b909ae13f45268a47147e1ca40718a3b0106225401780b91432015417181530ef2089c3bf90af06f212c4353825f148619cc33b8a31107e293a041c72900fe28f41a78121031a0c8c041845514622014841815301421f0c1718a1903ae07242d7466b889a2014841815300aa016c1b9c0b911290d7e06580d114821e0c4fc908302a6015405e803112d628fc226839d09c231a43e040cb8196238c0668a448197034406588e8831344f416b4179831a112c042857f02f104661af8188805b00b408c436f81da44520d8c37306de06c2323c56108c201a2318c561074e118403484c302190be627f82f90d69187e34287148c3b0644275874088af1a2c83c43a988ae0ea230dc4e10026183e1cd83d08bf7037c088435d866e0d7403345c3859a173431a82290b9517062e28b788b7b2dd42fa45b7a0c20e4c47b45b588be28722d7c38706f609640ff459b92de132c21d84830e260e3a2abc4fb08b601a22a9c4cf079115061ef80688a7f24740d441838306061a28ac49309223f12286c48f1f95094e137825287db15c422283ec875309b4056415da1da0e5c265815d098216141cf89730a4201a216ac5890b1e0ea2094c2d509a604a21b6c59506da141e2ff871e868b0c6414f414d86160d12094c3c9078e07440e785ef0252053434e449f8436090c0ff447588b20f941dd44498b160eec22c8410873f12141cf848880770f8c01d44338bfa1532213c29f0536210c19b8066884b171c1cb84cb010d005600a84488827005449f4411802a1eaa206c0151435101e00a89b6876300542a94139802a04e21c9c01513690e3e00a8412871300545194381802a11d21b8c0150fcd0d5e00a8990863f00541ab42eb802a20ba15cc0150aad0ade00a893c854f00544554159802a0562148c0150bf50a2e00a849e84cf00544fa4223802a088a12ec0150a19090600a890a847700543974229802a25a2109c0150db1072e00a869283430054219419b802a20da0cbc015080d065600a841082cb0054153415d802a0a2a0aac01504cd054600a823a827f00540b24135802a0572098c015027d03be00a813481c3005487040a5802a0292034c01500d1019e00a8066810f00541e4858512e612140b786ba80df215c3bb80ef05d6445202fc2d1137901660bf9142806f05ec4aa810105d6046a00cc5d715b5005600c8037002a065c0cd866b0dae0ada00cc61f003100de01b805900bd00de02f861d006e097202fc01900be031c1098a7c80bf16bc2db853b0b7a17040ca8019018a05542e14037802a0034037889f11a50066043801500be003c0708037002a00645be837114f5038600a805f0bae04c42e580870b7a0e3c2e0839301c2203c15886b5039504c602f8015001e18fc32081a102a103861c4838103f60c844bf889e80bf16bc00c85bd010e017c26a80e080bf00541c4838100be04c4114832114ce00dc1fc86e2845304c42e2805f002a021c2de85af071e17042db83930c0218b42a089ed09361ad482c405f8c82005402f89ed09362db41c785bd010e1ad400a85c1072617140e5c62d20b1017e0648015071e0e2429981310b8a1b6c4e682b3093629ec1ed800d00be0eda098c64116da0052043c0870261053e31d8b6c8263005431d8131029e17f45b6414f826216bc2db853d006e0c6c28341318c760e241c08131039605441909075211607f42da814e839704c41c48381045200dc1908037002a27b424d81cb075203242e0839320ea07ec316824105061a3c4078015071e) (ReplayFast.packedGroup 6 0x1a8c35b86430df902e61a38343006228fc0508a4b08a600942b1840d00d2291c27c85790cee142c47140ad81ea105a055c5cf076d023e226818f024e1afc1f685730cd6290c2d2807f0efe1d0c1b98153137e016c0478894814713cc06540a1870e18b2042c4f7019501761a1834706f61cac39287291496293c526805d0bbe1ab438e86c70d92172a02ec37b00d21bec38f402586860d1c19e8a3d06922574066856d006228fc0c78323070e009444a805d137e0d3c04288690142098c1a183470b52169c3928a4f01c216341e140a18b5215b41a3833d068628f41c284e109ce136c5228a4d148e061c2c1858d0ce6292452786bf0e29021619183870efe1d0c0a9837300aa01fc05c405d819a063c2c485950b26163c5248a4f1486291c35f872506a20174258402586860d1c19e8a3d06922574066856d006228fc0c7838508aa028401288e309d202144df8595149e1c9459f40858b5215b42d3834f0146021452180e10b16293c523872501be4682051c1770f0e27e439f87c106ee02b2012c349068e0d0c4ae833d147a00c451f8385014211542b6818f015626fc04180a30f0e009439f8a4d075202b452582690bd62862055c5a90ada16242ca858f01e629245278a4714761afc392835109b620ac30f40a388aa16a42b685a7031e02140418a4313f203842c58a4f148e1c9426d87c0814316a4019c013002e046c471403186920d1c1a1895d067a28f41c28323006200cc44a811100d20334071815300aa016c52080a10026046c3e380ca81430c8c1a18347067a28f41a4895d031e00c40198895022201a406680e302a6016c52080a30ada0e1c0508a4f0b2a26fc1a781770f0e1cfc05540a186460d0c1a3833d147a0d244ae818f006200cc44a811100d20334071815300b62904051856d026216242c289bf148605c40508787149a1cfc1d485e9149504c61918343068e0cf451e834912ba063c0188033112a044403480cd01c6054c02d8a41014601542b68a490d7e04c428d83eb0eb104c61a38343070e20040da80ab8752097a051c05500d215b40518131137e16242ca858f1492293c52383510d7e02ac0c0413180d215b41a78085148604c40708585148e293c52487250d7e060440087fb0f721d0c3e0886702ea12cc38a41818a32146c23783eb16062912071ca3d12ba01a4066856d0eea21744fc87fb0302038c4df834f010a05d4521813101c216145238a4f14921afc38a84b50a31038e2b685890b2a164c5248a4f14860d4407141818eea1fec4fc885d0efe28f44ae80cd0ada063c1bc8a4706e626fc2c485950b2629245278a430e4a0d4435f87150896146425785a482230d0c1a3834905ca2572017c11d005d00ce1a48347068625741728343068e089c1a4895d0066032a066c121024e26fc2c48a4880670d1c1a18387019a02f40198a190062089c471811105b60d0c170803100d215b41a4834712ba063c1c386430cae126c526842b0e5213ac52086a910821d04227825e822300c425183a70ef90336018806906860d1c11388e30692257402a835f002600a401980b114320b840668a4502224104063911b00f504461a3834306460d244ae80cd148a0cf451e837b005e054c3ba877910ba27e43fd873d03ae26fc2c78181148e036c26f811083af15b41a3833d068628f41a7817502ee037c523858b03ae290a1afc03106860d1c1138349067a0e14191838701760d7c03f806912ba000c82a8065126a29042c7858309860de409684a30f06420c171435f806201a41a1834706922574000807b06be032a1bcc56d147a163c2c189bf025a0dce1a7817686bf18c449a4227870a13f4113403186920d1c1a1895d067a28f41c283230b62159c2b1855d1482292409382e30ef61cfc018432b8e3e293a018c0cb023600d400980311432225402d845104d202ba171c15300b6032c44a82278062046a012c01b068e0d0c06880a114860cf451e834f06922574090818f06461e0c3c4908310ce054c11382e3147e0b9403485670ac62904522805b004a2252172c4f509fa032a171c01b068e0d0c1a4895d0e860344394818f070e139c131c5a508a6097a00dc347068603440508a43067a28f41a7834912ba0484394818f06460e1c2a3859d0aa215542a78a45148229242c283f3072601a452384f909ea238c51f80df05ca05d43c289f90e7a1eec2fd8013002e006c44a8a19017a02ec0328091000628c423e82630a76292c36786cd0bc2172a068c347067a0d0c51e834f06922574090837b0b5603442aa854f14822924232846308b222545258a43010a05dc3c38823133e185c52781798d961c7a068c443068e0cf41a18a3d069225740908729031e0e140bc82e313f21f0427384dd09d628fc52388e308c2105c0688a4085c7110c2d98a3d069e0484394818f02ee0b8c841880509ce137451f8a47026211a4521808511290b8e51e834f024205dc191804102a505e6394818f148a138c2d287430106032a050c0a102f1075e1a3833d068628f41a7834912ba04841c9840d1492163452780e38d7e1c5c217851a81430d0c1a380a1148e0d244ae855101c613b4522417986860d1c0508a47067a28f41a7834912ba0484394818f070a075c52280cb09c6105c04180db004a05e444a41d786860d1c0508a47067a28f41a7834912ba)))) (q (q (ReplayFast.packedGroup 6 0x1a944228164819b0a0c143907681970304164830f052d02e60a18119028d02be20a8211220d02b62e385350912171c2e285350762121a043c5c7010e1222054c533090d028e14f82970b92029410140a1818a0a744828164811f18fc87881390cfd02160159148810713c41e3405d86f60e1c12b405ba19609bc1bd825680670f6c3718b7d0982162c21a828b00d2107c1db40318b0a1102016c497005e0f04016402f87720edc00085c7090d00b624084830b8e0efa012c5cf20b222dc17b801b96de2df200ac01514a9005e1a38343067a0d241c2832306f628f44ae818f0036110c2dc8017148a15440168025112a11ac234845f08ca292c51f8a4314821cac1ce80cb022e046c0188013101219c41ea4025802e006c1a1834706920cf404e837b06460e1451e895d005a29142a885b90886063c06581170236004c0178a4b08ce11742318a3f12d6290c5208079073a00c402d8bdb004a1692017c0cb070a16e408d8013022e036c1bd8323147a00b452285510886063c395802f00b629042308459147e290c01887c1101227e43fb8671010626fc07a8a4707a2123c25c40318aee15fc52380f5137d00be136872b148a15442d584430b66063c01280af0b4a1d4c8418153023a0484093802f137e292407a80ed148e42ec2bb8437148500b652285510b72138427184e509b228fc52688e3148e118422d846908ce115c5208a43112a292c5278617005a0b8c09080ad137d00b63bd8823133d005e00d85b9068e0d0c1c280171496119c2318a3f005a139c2748a4d11c6195c1ca8186805b0d241a3834312ba006c00b8a4b08c629042aa846b112a016c2338a3f0b72110c19e8a3d070a0c8c1bd8033004a00b43eb860e805b0dec1918343068e0cf451e834912ba006c2218017149611ac44a84631482016c2aa83850b72119c51f8033004a117452185b3031e202c2518657149a1ca42d284b10ae2291c23c8a48804b1dfc0da8153015201fc0174017803616e42218349068e0d0c4ae818f070a1cac0128a490a9e005c232846108b2225451f8a430ae200b452384db100e1f4c01983d2805b0d1c1a180251492006c00b8459148615c42308a3f08ca225419e8a3d06922574093854f0e5616e42d584430b66063c1bd802d149a139c3a087c1104e1fec4cf8617149e1c7c35b86f9006100b61a3833d068628f41a4895d004a292400d801708b2290c2b88465112a153c39585b9088616cc0c7838506460dec32b818708ae12943398689149e11ec26683510c2e287c50a90d7021e238a00bc347067a0d0c51e834912ba009452481270a9e006c221832306f62904016856f0ae215d45238a43137e117c22d8895147e016c13681530c1a1dec03f873f0faa02bc00b88e2805b0d1c1a18a41067a28f41a4895d004a2924093854f0e56006c221818f0646017452680d1137e00b444a805b010a054c4068a46805b0dec1a18347067a28f41a4895d003616ac3958025149200b45278127031e11a422f8a3f1486139c1f686b70e3d0216395818f00b6054c306908300fe20144ac84eb11c501761a38343005a293c012801b0b720e141bd8657030e115c34385b90b66129425584890b9e0f9400083ba805b0d1c19e8343147a0d244ae80251492049c2a7801b0b7216cc1c283510d7e15cc0168a4d0cae061c339871510c21ff4018c51908da1292016c573068e0cf41a18a3d0d7e0d441a4895d0a9e1cac00d8443031e0e1406889bf005a219c3a0861d09ba238c0568a46805b1c5438b86770cf2185c30c8a471476290c51880930d89009600d85b90b660d241a3834312ba0cf451e8025149a00b435b86f90d96293c1a8805d148215540188a4708f2129202ec44308ca116444a8a4304da15f4507402d803616cc37e801b005a11842d585b300ba14ec23c83c680bb00b41fb8652805b0d1c1a18025149a006c2d585b3069225741c2837b1482155402e84790a761c7c52780850b32139c27580d1147e238c4df836f01ea00b4001408587d60d241a3834312ba29042aa872b0036110c0c78435148615f430b843080bb0d1c1a18a4d003616ac1bd8a47065600c626e872b0036110c2d98349068e0d0c4ae818f067a28f41a880cc804b006c2d986570dfa0e1400d85b9030e19cc32b85b3068e0d0c19e8a3d0d6e1b2c36786cd213e293c5b685e306a2128451f846d08f2291c26d85790e2a218c3fc84b680370d0c1a3834912ba0cf451e8385070e00942a385970b3e15442a78a45149200c452783510036293427b865700d2061c2c28673148618b45258617210a2194411862704d60ce450c86cf0bca427a00dc34706860d244ae80250a9e29242a88a450726165c2a3801b137e162403484f5078d00c61a3834306922574012854f14920dec2c38178804b0d1c1a18025069225740508a4d0146293c018806909fe0212018c02500ba0d1c1a18031147e0d244ae833d147a0c8c1c385670ac615745208a451492138404740a386f61c7c39086fb0d5a01a2050c347068600941bd80a1149e1c7c37d806906f6256c39040a1868e0d0c0188a3f09ce009402e834912ba0cf451e8323070e028403485670aba29040478a4881430d1c1a180b9067a28f41a88031147e139c0508a4b08a6009402e834912ba063c2d880cd0146291a066c5790cee1d0443388410e2a) (ReplayFast.packedGroup 6 0x176c72241058bb63e32067c0210ba2033c7af80cf020a00847664105819e00841df80cf0b9a008408282a52001041606785cd0042400406d810508da173425380cf0042049424881d3039e0a1415e8985022623ec0858d94820b033c07cc0c500423c4a067c021019e1e2c06780f90b9a008406280c91e223c544c28d6d0bb2042c78b88df0d7103e62e88021018a3b7a067c5d10042033c07c8105019e1734010812d059e0d2423685cd094e0a14010804f047617140ca81f7040e0a3c10141f789220a94873835f148a1e540fb87610f3e2aea11dc0c11d7908ce2ec8fcc825b008441d4105819e008441d80cf0b8e17140e78399020a074c2e68021025a0304767412da32e12443ca905d218a11ca082c5d1004203e6754810507fd033e2e881c10042033c02883d3130e012471940cf8b9a00842e280cf046607340e980f9024a065411d40f9819e08cc0e681d30042173420191970f1e1d9c2e385c50732074415a8731078e12b406489091b25033e2e680210092033c0e7885703a603e4391823b024a0324096423b809e3f2a092c2a5232e1e543b0905d092204944a8412d809e3f1207ccd571cd6042c06486b91ccd033e0248021025a033c16780df8bb239b2067c5cd087e10e4067806907c20f1c19a823a819f036c2e68985130e0af408982c7059e032408e80f9050a16c407384d50bce073412380cf0b9a008406482cf051e0af4033844513fa094422382a511fa037c4ea444791b212d480344458b8e171422240cf823a00842e385c501920b3c14782bd094e019c06784458df641da067c9fd04a224a456780cf16b108ee21c843f130e173414280db023a00842e385c507821dcc49580c9059e0a3c25384d50b6214f437389fd04762a8c47a80cf151908ee0e487b6825b047401083c5079208ec2f180fd088604b404d444380a23992096c3631256173414280db0042091c167812d06931764803412d854a047407e80210b8e171406482cf051e0af425389cf00ce160c09686e7069227f45698ad10c8a2b1a21bc79520ba2f4a218c5db1f91100e0648ffa87ff17647b0423b878a17141e4840304760ffa1f7c3c907de0852217c51d00d10d960c8829e820f44dc08340f986ca03e2216c26f04e601ca0bbc247058a05da076c29d01da2962132c26517611096061859a88371734419434f818e0d3a041c4fb010500de05f803680b316ac02c4119818204621afc49106bd00ce2e7803282bb030c0ae44178622272a172c46105c9103606290f481e7173407940a98c7a02a21a2c0c50689102600687e487ef16144f543f3860a271a0eec00703b90fb62e689d682a718e40a940ad818e02b21f4c0c308490dd627a864680bf030402f407580ea335a0d8c1b106e90f96355862f0b9a199c1a189d6833f1a6c2c686988033019c11181e700310606000817882db0eec0c0816d0d5616ac0cf8a38872b000404d809707ca0e548a043e5831a450a1eac0c51e250f4e0008f8d06e23d6a1e8c10b0e921d9c39c8b5501d10efe0648ff887730da41b180fe846f08dc2f843b188ba11021d4c7511c990e9e22c839d897e01a21cac465077505460a88c5c87273a146da84151cd10e3e2c686f286f313241e142d3844e14b403442838a460b3c14140a18632457c050820282330b4431d805f0232172a162c2d3058a019a1bbc2ab055e019a1b3c537228a209418e90f10cc61b841b387bd1071059e3648166854f180431c84c90b960a9c4b083730a3a225a1b9c4c90876155c1e3436fa202417432a435f8812439a1a8c0c50c760c64068434f8a6a1f8c1fe85c9087610d42438489017213b42b2806886730f6c2e785f113c61ab4012417987b605e210ac097042a0262195c36500cd0c8e28a850d1fbd0b9601491b480db0d0403642e3801e0dc2170c0c30c820b3416dc28305350b2620d806883df1aac2e2816d0bee09fc0f742878e760a0e0c8832484db10d45d8426b887610d41c742698d361a641b0885483230cdc4218a250321098e20a8211107a0e9212fc38d16de17142e0827f0bed089e244848703af130c24b80688397124415287f2836b124432d41919386019a0c7c2cf21e1063622d8469012d06061de816d08c60a2a0bcc5cf078e11241e240e7878e28dc1e240e18b26024c38840a78ba6126c31983b7014e0ef2045c0c10b8501d60bc8ccb07b606046198191032606340da8ba500ea0f1c1e284ad085a039c3b487650e9e1d1c00e81d3039e07344ff823301c2022c4368093180901d66558181186606d45d28179199606440c9818d031e1d1464581d5003a1d2c3b58074831f060461990c5091606440c6818e836b05e407a8cca831f26b407340fb81f60f1a0c0c179199606045be4187887a1b8a070c45f01c106062698ce90bb2337a0bcc181091e05e43af87cd0d190606256848f0c9205e624785ba82ef1064512806682eb032400a4165855205920b8c3c9176216da071c63f01c5054e00081318992049e2448121890a0f244b985850ab20e3a08cc5c907921a7c2c8836113e1045e31c8580822313ec35a410f8bee265c2f940f58b9e00243488b970dee194427685610b1611d403440f38d5618bc4eb85630cd103b61ad81bf037a0ba40e5406f87d200245cb806f0005038e18d80d1853a034414f40e18122207a068c2e7064e)) (q (ReplayFast.packedGroup 6 0x18ec1678a2b084e007c793432581920b3c467832504d20c3c3578067089e078446344f585c20a0c0434191818218fc1668191108d138e0298f0c85c313d4043806f09c60b4403781fd058e0af40eb80fd05c2013402381731c5613ec6e4450783ca217a27fc5d91e25138e043806f09c613fc0fe81d708d603f42ec804d1c4e1c8c0af8891078208da27fc63302ba01bc0fe81d7057a0b1c07e85d9009a011c0b98e271b8a13ee12587370b7e0f6427cc063060a07fa27acf2d0bb23ca2271c06f04c3176413042d180a63c2a090c06907be0dd2043c06f0242021c0c084e2810f0484777806f010e0b4477e89131de90b460908ef302d6021c16844f389921bd2271c04720aa36f2043c16b024201bc0438eef0b9e258c2794087824205ac04384f5007a18dc27144f580de13ce0298eec810f04840b5806f1de6014c776808712c504862ed84f3024205ac03784f51dce3cec07a830d0a1e35d479b81d5032913d62ed85cf12c60982279c12102d6176c03e8f28861b03d41ed816684d318ec134829e8243104409084f300de0c342ed89131e5d0e7e78286071e110b46064839e823318ec16884d303561d6c08c44b985f612e2279c4f302d50e7e31c84c9073e2392279c4f30192176c45244f388b61162090c4110242176c0b5803d0c6e01bc13084e3827200e225cc2a12169048609084598bb63ca2090c16b0c6e223420884c9003e04840a244118bb63c4a1fbc3db0b9e126c25c86e307ee0eda1fdc45902a90f960268e2a82730c6c09c829c86eb0dd41e3439789960e5c0618120877f00e4010896c84c3014c7834129877e418a081c0ff1042040a037c3fb00de29c4130406f9dc210441fd83e51e4209840378d6f09c62df409484ad1d360a945e98491145e1faa1f2c41104c20fec145c6ab0c5e173c5be84f311220bf426781e1058a0a2c1f244f38dc6073485088b688233c3c20883fa8897428c22544ed87a641d2162c2c500ce21f40e8441184c2138c177c03d04cb18ec1678364833f0ddc501400980120f741e38265099e10420b3c62f0d561bc40f78a3906fa0ba4177819f0d320cc40b3871e86c3067c1b044eb92921d7c3ae87cd0fd61952274c95b083512ae25a84ab226505d60ef82b102ea279c181800b14010d8634c83610daa141c52b437586ea0f12273c2b7078513960648641099604841cb44e39e36252c27142db8c820b6a271c64102620fea270c4c903ad137e007817887f70fec791426184c23bc222dc63902610fee2ec8f1e8323064414d43d9a172019a1ebc4cb0186120a1dec6ad12c10dd625e82b68697116c7c6433d8b221c6a0c1c375078904060c1810085b30d1c11688c1069505be19e82d8805b05bc016434f8a6a1f8c1fe8aef069d075e32080c9024d054624b81d702a20b4c1cf83c282df12541ec83bd02de0eda016c3d704da0fec217843b00590f5e01785c50b9231ac24a8497078e0f5c48f806889bb156c2b0848289b3190406480d089af1bac73f43738c720dcc4b0402f89ae130c25e82c9086a0f040eb842f005d135e5d884c3097a0b2421783fc87f709b421783fa891309dc41a417182e2415213fc27f0bda30c41e24333885e01a41fe82910666031c05e41598b4e16ac2d485830b160564244434f887a0d3a266c20500cd12962d985b9094a11661eb83b708b22ec2263d073071e31da1cec4cf073912ee1ed85cf046d0ef60008021077912e61ed80a686ff08ac09589a4817b085405e914106fe4472164c41f059112de264838e805b00b403444b3a24224c404b827322f512c648c855b011103361a180cc89470bfc25144af921241145e9447592e611d41e344aba08a2422251c51313251286159829a866f0a7c19b829a885f14a4217448980d210ac2c183fa88fb012c0278e1888f307540d3447587c201a2118c36306b60dfc1bd823103fd11be0a5807888d70cd41768111078d119e31a82b103f2295414e83ed0d66283217cc6b505f213c40814463877a294c1dd445f8182038a0fec64101920efc0e8829f03fa172a22dcf990a1e3e3a16ac2d51299115e0248daa88a701440268da687ab0f54228c5dd0bb638021eac4511bc107b61ea81ec88a317646ee41a38416068a227c243060a019a173c29d053e2774173837b0565112e1bb8398889318fc14f892b0dc1111e0648a270686284a036c001063a20942a4853900da051a222c9ed018e0c0c3ef8146810f00842648086888717144404409859a0efa201c0210b8e171446e80a087ff12d4464436586ca0a6a178c2f102350fe6014846901790f5617482ef0e7507de1bf81f687a70b3c1dfca250042171c21389c305350e66509851704f30af40334171804200042109061081205c41fe86f712ce0f5c21e843b04f201a20b8c02104ce0fe40b841ed83da019a082c105004200041e28553034201a486183fc869312b44f240218b9e008217ac0cf0225005e00b86fe83ef09f446d41cb9c360144723412d886e465a082c3d912ad03e67458e8f1d0a1bac28981ca819f0bd44734021820a04b402480f9019e176c0108105025a03140248eee820b04140fb8021018a033c0288eee84a340142ec90088477176c7fc41f7804207dc2ed83d483ef014408241958d022542082c021130e3fcc0678104825b00840628e1f0886033c01089871cd2) (q (ReplayFast.packedGroup 6 0x114a22ec5d11169116601088dc803b067400e44558ba226820b6c5cd02d9089e0638226824318cc090812701a712f406943b187621b8a226c025097630c41c686b48063132431c803083171764708403191ca25cc279803103161102224cfe90bb23fb216dc2b3067e16ba050c34501420d8c8af425f92863f02098c641019204c40298449009a12a20aec5d91f2d055606482db058e075c261881d08b619040ae80a102aa150412f444987d6112427f40df81be39a2224c0c905b60b1c0eb86c50986207422d83eb0c820574026844d00d20f7c12f80a108911136290834d089339842ec8e5c846708cc7e444219c22176470a425f878a110422e825f0b810dd64b28ec48347068c75b43679f2e0b4e2ec8f9285a33ed42ec8fb082ab0324290815513d90ade301820e84bf0b1c15e825e844f0b4c290822684bf17342fa83d9055e27120d8c6b52072454a090c0c70241068e2ec8eb882ab159405c41218a4226e208ec4391761008e01189ce81d336748208df8803b007407480ef018a13fa075cfc3003e3f4a074c01d0302007407780e9019212047f740e981de007401e80b6803b136c047801c81a7130c090401d89b60d9c00e407f8ca20f8c0aa401d803a034c03f40d9a0aa0b42069c05301de4154022826080ff007427d905500eb011c210402382f612ca00ec01d01de1124151401d84be01d400e8053086100760778fc309b643c415a8825054203bc6c881d508b2047403f80031fe2004415b81a300aa3b243c7879502161d243b38761003a0394069802301d2252422a857b0aa206c203ac07500a601d412f845909b6000c0088003104a0adc150848f052a123c87882b5104a0a8418e8d8b1aca2c2c3e487d10ece1d8c06c814b11620e3c0a381630a4e03ac2568474852b0dd423c407584be136c077807508b2136c0778515023a209487882a1056a000c15b85170d6e131c10581a90f1e1e543c8876710220a54840848f0899131e6cc8d0b1a12131a28bc8250542047435b8d67187a310426342b7863a05ec260825b1162149c03082b715bd131e23c848f098d1456008800280eb047435b80751b0e334c2478825089a0a843ca8478871f14c40bf814284bf097c0238053208210821bac1b30f29097e26d80ef04bd0b4618e882502f626cc1a088b084bf209412f904104c1097e150825f008a3f4212fc0451f863f4c247841505a1055621c863d06ea13240aa851f1372158c1c7825f0b810e3e36e838f0dc913ee07781c10bb61e9433d84fa8a1b010c6f844db89b603bc027806289b7136c07784ff80a2018a040c1ef0542020227acfcd20aa37ba271c1190a11136e07781390471131e3ca844da20241744788473074a0e8c2b7854b09b611345084459898e013402980ef08b2018c04788f28893014c4f4444780a616b21b3d1250a6e0d9c18e84470891131e077829301de116403185db011e13160258fd4893704643d2445988b2032422c80ef00a2126a25bc01f1cf5126e240800102f202da240c03d07f7007c80541518c7a173c03e83db07f6126c24a802502a218ac61886e2822f13240a28117090a16e4018914688e307548cb445f8f4e367205bc5db1fe500ee2d880e6800b001432886910076162c05b4459809203bc0288139009e395a208c00d02f10a4e2ed8e7284c3176c6fb415b80a201240ad40ef80da0a4c077808708b103be0368261082217f4077441188660a4c24085db1e0e3c4c01e80e284c310cc130406d818a01b2130c2610bfa2e0a130c41104c214e430585fd018a18fc18e845f0b221b9a22fd0f1063a2c640a4426185260984022804b1b4d098614981c104c211c2208c29308be036c3c5806d0821117e01e829308be01b4240c04b0901117e01e829308be01b6036800288bf117c23844818bb6389a210c5db1bd50eee6d884151cf50a4e0ac829286ff176c2ee90028527013c14985fd01de10c414984330bfa2f1c02480dd12fd0c960248e54852710cc13fc043009e01246d640ef801a108458084010b9e03bc1dd42618636232c843826f04b20dec1bf418b898a20a4240415992fe008407140a9809639f2043c5fd178e14cc31e818b16da008439a80a902b2051426385630dca12dc36e406384fe021c03184f504c2173c31d82cf0526138c35682cf04ca073c00085ef08c50986043806309ea0c941304063810e09fc13084f500c50bce35a903905e60a6a08dc737154210e450e80fd0b7d018e3718b7d0b16018c27f844102360fdc61640638dc606044f9806307ee0092285c021208113fe0128b7d0dc6117449944fb8c6e2db227ac27f04c217fc5c144e38c5e1aac14944278a1e2542130c26104fe021c1fcc18104c90f962ec8ea085c312d48bb425f84be30c213fc08700de09fc17083e506a6013470f43d38bfe18dc1e985ca87cb0b8477f805300dd0b86170827f05de021a1cfc24717ed09fe13f82888237030408d428989fe3c5a13fc2e1084e021c037803d08da0e7c03183e5007a0e7c236806309ea01ba031c28904961cdc5508c431092000c0f0827f058e0f648ab88db060a039c0ff806307f10e7e03784e30c06083c029839e89eb01342ec8e2682370b0c26082cd1092215c08d8102884f0b84130803d02730efc31f813885a30844885426180de098416842e185c213d4788808705fa) (ReplayFast.packedGroup 6 0x72c05e409580ca0324017807f0c82031c09380d30b66130c0b980950f4a00bc32080c9024e034c03f8173018e13fa032c07f018e019406480131026410409a81b100c602b402180e8815b031c409807f0192410409a81b109fd01fe06480c700ca01fc03880ad01223f62056c07f0192019403881c280ff01fc063806502aa055c7ec8ff51b3a3da476b81d5015a407c15284930cf902b6056813082af111c0aac065018e05d4017864101920194063812701a60d94163818302ae018c02881311fb101fe01786410192049c06980c7103a019440983e3026a01fc0ba815503ae1f620aac5b301921904179815505ce055c18881ed06b617e41c6862c83af031c40980ad09fd070e02980471bdd05d67c480531f4501962ee802f01920194038864102ea243c0eb84bd0986046c0e585d101a616cc12380bd842a02f208dc4c3005e032448780710c82092c0fe81c3023627dc04d4175805e032403280710c822074063812701a616cc0ba8227844e014c0238dd2848f032424c8466844f375c0228f7e842b0f0417982368423014c0238de4841b37540238f8c82eb174488f81df216228140ba86b50be6093c03382ad06b1070e88f8365140a0974163841680cb070c03281d7005e034c0b985b30986083410880950f49084609a87a4841b019427f41738c820c6433f80ad02ae120204ac02f02e6092c0fe873713ee025416382e909f22872044c2ab0535019601781730c8210f4300897d21121364050852905aa085404d806508ca02248a041c38386031c10680530f49083628481c3805e1904064812701a6031c1b282c70306055c031813100a206820abc0c90a420c1c0a3c157028d06862ec8fd483070d9415e82e91446019a0aac0c90c820c841734153848e07dc0e6413587c61944348802f050e00d60f287310ee600d2059c20d04223d02044c02f026a10f43008919011212c42948a8f085602cc10a4151801626ba053c151014d04d682d8021005e0f7482d8bb3092e125423d84e6814f00bc40e811d07b62df409a8153044e11fc053415387ee04d6017881d023a1134371413393620cf41e4413180a6013c0374121847a141a080c0531fe5031e40e802f087a15344f283f50ca217242618332818704cc03c40ad818e0484017409180a601146fc40878042416a01ac091007d00be01a80ad026200bc0b5802f0186012405683a8805f021c01740c3815a012415340ad815a00bc1bc81d70192116c143911f0ba2077c858817500ba101c5b785f2806b00bc09a83e90186132c05688130982060c4b981c310b610bc08083d7133600d40de41458042172a09ac53515de1092098c02f0a6a0d3c0638131121a13741358482826300bc063834f0a6a12f426180b90ad201a421a84610789045e020804b1b7d00c62ec8fd8805f04c40568153005e00c43d2402f815a045c056815309f900b6017802d078e0f2421d81a0815b02b419680c9078502b60a2832d02aa032432080ad090a04d41bc8e50890b13841968145090a013c71544859c860a0c73041458ce60cb43128155065a121c0a28484890f0de448d44858bb2389c0278e5c872f0124773432d82aa021c0a2832d06f201240b5432d82aa021c19685dd00961f721b9c5db1fd10cb60aa8145090a121c1cb4145819219040564087810e0324264814506e60cb2243c2830092012c7854485809217640258f0687eb10d481843978096012477643798c8203241b282bd09b2113c0cb42938cb21b4a0aac293019204c40aa845b203505562ed813102aa0a4c06483f485270e5c0aac13105060df4141813105260de40aa804b1fb10de614981310bb20554262429380c604c41bc83d905250fd622d8fa2872f04c433987a486f304c41418379009239da1bcc1310092131a0d1c5d91fe5060e00084cb072e25cc0e190ed0b9210ec2128535034610ba056c0ad069e14d409385cb090e130c1fa818286e714741b98379228e0f7c21743c388b61892153c5db0e1d04d62648639028a0a9c242852912fa0f0c8a38134822304442f944fd82621e92149c2931c8d13ee4708ed489e73fcc26dc5d91fe9131e2ec8e728967176476a44a19fe6007c80a437d9ce6176473b435b85ae1282190c37d06b60b5c1c2832085cf032432082e686fb0a6c19b82b306fa0c82181c0c90c82295415885d506060d6c259411782a2045a259c2d7070a28844a741318192116c026813089032414159407d808e36a2018c07d006104c6312813088ab176476240cd857a0b1c1cc80cd00cd111618c834d07e6269a20bc067055a0a721b3c3eb08a9072e32083190cfe06c44ee8445055a268c20b41b18c820c641a2823113b9068e27e8100826304c40d181538ba2077c40e912f039a0dc40a98175223e06c444885f306b20ab420341a382620fac0d1807d022d068e0d1813109be0d9a0d1c39b02620fac08b81cb09ca068a0e5c05302620e6c1f581cb022f18e40a980c9002a045a0e5c13101b60fac023804d1c86072c6d5864106320d144ee8363141511d6005801488ab01340e543d98092018a1b0c5c906c10ca6317845485b30ca416c42e985d20f620fbc27103ed10b61c3842c872b00841ca43a78b160e9a076c63b01d9109621290ec81b3030406c415183020542186c28b0619113e124844e8733428c1cc4453808e))))) (q (q (q (ReplayFast.packedGroup 6 0x34e0048f78814b092c46d85b5143a06140af409180a21432002c0050053055c052824b15421cdc62182c703ee084c03385c9060a0a7419f81fe800b0994002895f000a024401480bd80a64032048c00500a600a41328946800b00a40028063026201441328030800b034c014826501fa001404884490a1e0dd407f8107096a17647e4848f076602f41e59041078a039c17a8d8d087e16c44b3810b0a762482083c50f04ca3f3424781c311e241043f58d8f0eba0e7c4a480c7054a3faa07fc2650736415407f85d9017903fe02384f4812309940148030800b03f40298029000a00a407f826501a604cc17a809108be042c08384b50bb23fcc24783b322660f2c3f680e70ece259c4848683124d041e085802904ca3fd4247839f018e129c80f836f054a1ae43ca81a911f6074c0f989c3039e0974483409180524154132809081ff034c13284fa81fb00247ab802901e3014c7b34029805203f2074c9472019024604880450bb237da06cc29321cd031e1078229058e0af412e819e810f04442fa407d8ba612741db406b8b721ab41f3823680c305240358142801300b4030898b00c200247b2817500a23b8a004c06100121804276898c80c3176c030800900fa023c031805100fa002403085ff1e8a13b412a407d80120564030c5db00fa03fc083400980c2262c03080091eba031c04382cf1319021e31f80f106c901862ed80870236036408d800900c103660028f4080c3014c03040878bb6021c004811b018e03647a0812104c9021e063811b001203a404340d980a6021e31f8f451af23d6c247803d032209941b28eab1ed20ad42554009823605a400485db0f963d12004c0d9029a021c004414d81b2031c0b4863f023a0f6c5be8167030212ec357868f05760a6a06cc14d018e046c06c821500c505a608d80c70c7e06441fc816907b62db45be86e301ce162c1d8915682d3031c0c883f9029b173c08e83db16fa08dc27880e68237031c03680ef0866046c063843303fa031c2fe84ed00da25c2083c14d00fa031c0b4810700c33d147ad803d00c1041e083828d0c0213b44cc41079db63b7c01e826512e100ae0018601032e0ae416681030876073c015810682d305a47a283f904a905a6063814d02e206c41fc860102d20ae20d8ce2f0082372a0b4c26d0c02065c8a8820f06721132083c0c1032e0b34081914b019e041a0a6c5db00fa031c4bd806300a23d141a9825480fb176c03e412b8632031431d90b5068a2414165824680fb031c03e812b1e9e07b47a2835102d104ae06280a504ca250405581d704a902ae0bf80c5032e180410289110336090c20980e1081a053413c407d818e01f40558e2f025601347a2412b8632100c093860112220c9c133812a815703144bd90551e8a011c6e5407d818e0314052905500fa02aa0bfc319018a0b3442481cf0492028a055c0c7018a099412a80a5015503c600f8f6c818f031c0bf80f11ea905fe063898b018e05d606282651319046e1468eda818f031c0ba80c70236176c0258e2e8237046c06381750bb6013c76d411b818e05d402980c703961f3c87b843d13ca0f1425683cb0236176c0d8892f1e85046e13683ab131e0e7207fc3eb09fd031e06383eb09fe031c062826501d3014c11740d3a1ee031408d82cd02f603fc0e740c781d205fc06383d91c69031e0bf80e901a6031c09083f9045d031e01e80c1018e013c76f40c787f2031a069c265045e03a40bf847c818f05c412780d3096a012c063424f809638120bfc0e9018a099411780c504ca17640258e3e82a70b34424914d1086285c14b40e982fe054c01e80e91ed63d4c03189fb13b63d6c17f83f910a23da2074c0c113ca10f40f589cf01d2163c127812083d710f41e2854d0b9227941678419039e21540f540e993ca12b421e803d139e163c12780e91ec5093e21e80f502e20e520a9c75701fb0994001854d13ca10f42e483c506ca13bc16680fd09aa054c332858305ca0ff20bfc029018a018613282548053031413290f70a9a279421e85c9078a00d41b284ef00520b3426a852f02fe01640308142828b17fc31f81450271091e15783770482086c4dd40a5849602942e4915e830b16ac0c2421580a221e20fec04f0c4107b67a181b1027a3d220ebc04d1c66123c09e8e38839717644a98f4c8363123c7a140b98abe14ea019c26d00661b8a055c26d07b606045be86e3097610ec0d8808309aa01a4164828b0a4a02ac50480b8836309b4019c03314ee130422641758bb63d02052c24b068a19fc4dd82c7014a1cda0b9c3190cfe241416d407d809a01f20abc2cd154105568af812b122104d631a80a0824f18041bd838704b21cca090cf51007a3d52074cf6101d23b7a07fc02b01fd031e70c8e41018e128a08dc2c3059a05ec89b895481e3013c77140e98e12128a069cee900863742044c2c10111031e72087091c7d02f60238dea815b176473e40a78542106a04bce7d0bb23a0204ac5d920190016002807f8d22215c3478120806b00b456f83c9012e05fc4e74005800a1a441f18651006a215a002c02d0d220f8c328878d10ae079439880f7000a28b2032cfe50bb23faa016c4e5005900c60188fd4805f445c078402d89c200bc01680a6805f0324320802f103a049c26180d30b6601fc09c8065012a01c408d85d10606) (ReplayFast.packedGroup 6 0x1fb46da87672082357c48482b5015900e60088033007a00e42ec805c807300e4730405d8072397201fc011006600f4015826506f900e6132863f00720c6c2ff896d0a5641dc33081168023012c008802b006600fc01e8265009a3f6201fc011009a00cc01e8265015a0af4163802b07b2100c18c80411bf2127c033819f131211ac0424011807e0044015803300f219cc01e8455059a102404582c310920be40e7805d229a22440e98389108626ac14b84d1054211040d383c50f2a0f2c8808a3500c901e6019802b009a00f405682cd09650046019802b00f219cc01e839b015a028c02485c500c60c6487b807d018e127c008407d896a19cc235889100fa08da056c1d1039e09240f1812c8147083c235804900c6100c8af8243010b0724087407d87960eca03cc04d034100ae03c802b006601f47408083896e099203ec02b015a01e6015803300f2012c03e8021003e408c31d908b1fb501f61328fe1015601247964079809617647ee80ab00923ca201dc60122be0d340709088805700cc01e8265005600cc01e80790266020c01d8e6100fa054c70a407d9d1a00f406d807d1d2218d41b28e89057a082c01f8d61009e38ac06382f5070e078408581cd080e09bc475861311dd01f624689790ec600fc3da8d6080773a4c01e80ab01ee01f40cd8e2b0c6a10ec2898e9110a600ec10b4083806600f404181f1010a17640a98e10810b00f425a85d9010a3a2c31a8365056a00fc0948d5e810b12344bc8763007e1ed46af4083806601e401e80830bb2397403e8e10810700f406d84b50bb23a3c72e80ab01ee066c71386350876144c745885310fe00ee20283cb007603f203cc03d0bfa038c4bf80791cc22f1c06e80451b6d01e60c8818b12fe17f42ec8bc707363a2c06e839307fd00ae019808300f200ac025803d009202c442482cd039e289403e82571e1613041dc808521ed01f616681cf109208140bf80a300fa040a058cea501563b1a015c04b0066020c03c803d0092176401580ab1d8a212416684c1229a215c42183b905e20a5a015cf0700563a8203ec0cf089d01e602580b1007a012407d8f0b00fa41046c7848f021625e43b1876d1292035415082a502963fac063879d03c20ad40e680e504e609bc0b1807905d6050a07dc03d015603dc79f86351e7a0dbc41886d31e6502c602484b5007a01042ec8115016218d41b280f7056a03ec3c98129891e24243b68978822b176425a80db091a0ffc4bc892f080a1d8c1e583c7078a039c2c585b101fa03ec3da8d8c81fb02ac08a40f786ca0af40cb844f01a102c67f280ab1e6d020e019806d010602c402481911d4902c6036804903220f92041c04b007a038c2fe806d0c7e0e6c02480f71e1635ac2e584b502520ad407e844280fb012c0208dee8067020c01980df0c760b3c09f80b1068a13fc732403387f200cc03e40b1859e18ec1b54083810602c413280c507b102c6041807d016201340d140b1809a3fd203ec6e307b62df4058858b215601f404584d48107020c09fc63b09da0b3c17e8a2b0c0207448a6805d10860b143d48298810700cc041804b0465020e0558049051100ce1fa85cf07b60fe401980e7010608da096c44f014504961e985ff041e045e31f831b12da17fc1df907700420b1c46183430a550446203808681f737ac07d8fdc81ef012c02480f71dfe03ee01e904081ef09fc08b407f809a38ea01fc02d00fe1a4411e81e510ae0f8c3c680fb01ee00fc2fa9041050103ae256812c81d3002471d40b1805a173c5be86e3094a24ca052c17b0281001600283150866044405280b104ca063c09f86ec816303a40528419000a18dc088831508660524010803d213e03ac0c78a2b059e018c05881cf0532074c1bb81251f9503ae0028433062a0444052814900a603ac0c781308293099405240e9800a0c54074814780123d5a074c053000a10cc06640a5800a10cc18a80a501d23f6c029900a81d30294088800508660c54074813f803e3f140298fee81d30294088813f000a10cc18a80e91fa23f140c8840b1d82051c8208d89021615147ef839f0895051e18a84331fa2011c6f440e9814a0014219805301d102960888005062a029401e8149046503f63b68908814b001431f8365057a428c0c8814708660e7c05281830732112c2e2834108d6224411b83e101fa13fa0a4c053028f00142198315006200142198111028e00f426d84a0828f0e7c00284330c7e06448518365014a112c1cc8183057a17142358341112208dc1f0813101fb03f41c78068827f001418a893b000a10cc0299092824300247bb411183020fe4002811d073e0f6c5be86e30976173c618844b0b7903f6293813f028d03360048f6681630b3c0e881cf06120d8417b8176814b099431f839f019a0d92002c0b1000a0314060824b15421cdc621828f058e07dc0ff80670442079405240b18162001407e81111f8a007c7ed411181fa02c400280c50222007c08dc04f1e4d04460278f1081ff00247b740b1800a00f407e80b112f603141a9806300a213ca058c0b101fe180c27640ff800a00f407e8233016203fc098410780123d7a058c0ff01fa001401e843d13ca0f1425684ef0796107406083ef03d613542d3858307fa10ac0588251051227043f6804f1d7a0f446c240ff818a001207ec1810009)) (q (ReplayFast.packedGroup 6 0x1b8c6ca40c18bb600b43288d9e8163176c05880c1007a043c82080531b3503062ed80c1018e03d407e8ff301b7014478940c78182176c2088d948183176c02280bb9be632740bc40b18bb600b408180b11b3d02d681284711b3d02c607e8130815b005401c85db015a10f44f28953078a13bc49b83df008a373c1ab804f1dcd02b62ed801501e102ae00a81208143143c08a40979c0604f46fe40918082397200ac091002a18fc0504091802a02442e8896c8123005401681c1012e024402f85088123025c0e085091026025c04880ab0472176c028811b008e01c46f540ab812e00b40734091802a025c0168fd11fbe3f6c6c480ab06463f1404890df104a226c3e882a10cbe3b02055c02d0ba2003c035c06b07b6118a02fc2b106620fb4079805f0df2194c36884770706043403381e711f1028e2e881e7037609ec043409180a23c0a046c1191da9017e31f831305960a6200ac05f0562175431a8015011a0004060888f037e0b7435880c6811b039415885d50c6a2954501830f060a019c4a786b302de07e202fc05f002a18042e8831f011a1f6c2ed85dd038225ec0b580491d190236046807480bf204c00a809100be005401380a480bf009c2ed85dd038201fc05580a3015a172402f8e8d009a1e92056c07722be08641b4871100ce059415f840c8147169c2c4816100f9024600a8027011a02442ed802d014602b40379015203a40646fb84150a26214a056c015004e01442ed80ac811b0fcc0e0831900fe26cc0be807322be00cc070808d006901ce18c80c507e617241a2890500e60b5a051c0fb2019024600a80270146176c05684df012102b603780471b89028e1f9807f02fa028c10c82451375028e03380a301ae18ec007837e80ef0c641014007800e009a03ac3f30c0201fc488915f04320da40338165081a0afc58c852f0075017e18c807f0cfe0d1402f8b190b4e1624503807c80e701d412089ba800f100c2e28007043e01dc46280ad00e6080415480b506b9009e005821f07e6009c2e2840308b20804056842d01b5009e1f9821f00160c7c0a887c523521724058807304fa019c1878a0b049a0d8c09780bb053e16cc01340e9863226ec8af85c922f9028e18c8345120a0caa03ec319155d01d631d821903f603dc0334015805a070400a80750562028c00784e90a1101d64098015005a041419184a700ea002c03e81c10bb614247f28fe91fc636347e485d101ae0464375803d01da044c76282ad021603a203ac015020a00b4191807d00ea176c7f18deb1f92105402088030692397208dc0c5007a3bfa082c02d002a039e00785d70382142453c8ca300d6294a03ec02d13d2005603a801500fa05c407380c5007a176c0278f1281d31bfc49240e780e201f6073807d056200b402284e908a1039e03e82b10c6a01d40e08b2311f209dc11682d901d20dec1c283ad0662062203ec81300fa176c0228e0280fb01f40e0804507a901f603a863b00fa00b42538119002a012c02780450bb6353c6f98dff1b8a36d46dd8dfd0216123c07389e50dd6041203ec075001e01f408bc04b008a23fa063c3290bde021200ac02d018e0ac400a85dd0bb613a481340c7818e040c005802d024643dc08d4103805a176c0228dfa818f01d4016823b005a003c1368a79194612ec4278a5280eb025c11c80750016031c08b810280eb025c03a4103812e00b44f440c7812e137c7e781030562031c00585dd06523f32081cfc3005a3f147e58323084e1fbc4258103018a014477f41039f96143c7e385dd117e1b0c25c8fcc812f043c04b81030016045e01e8002822b144c037410f808a176c0298df6820b1bfc2d189248207014c26f80b681ff176c8004097812e002c87b813081fb03148204097805a025a07dc0471bf5035e2e882a903d206f200ac00f0302005200cc0c5001e175c31d80ed01ce0aa406b801881ef0b2c14f40e99646122447c40e7855a2712072c21903ce279a06dc2a900cd02c6005840306320fcc3e28345141602c41b1806681af0b2c188829e819f035c41840c784223f0a03ec43d00fa000a04cc43d0cca02641b48252817f0f6c0b6403789a606ac1f08036816308640dd827103fd02b62e881508157087418585ae814b056c229806e814707041948508814317f4893409780a601146fa40958c020552045c4d71cf500be1cd802e811300b42524085805a039a041c0bf014901fe062844480fb09b408240798c5e0222032c0051e8d00460ce8010800b0014015405d832628a201cc0e9005600e4004c0091e9500e6026805d0bb600e202ec5db1ece176c4a98351072d00fe3448b7c806718ec050402b80660fe40154033805600cc008828301fd00ce008802b05de041a015c0110f6200cc008802b00fe3d9a019c033002202ac004803980963d5a019c011072e00ae0048011805a00ac0088033010600ac0088096805700e4008802b0066013480883fb04c900e6026801100560252008c02b002200e401f8053006600f4132802b002200e401f805d1c2a39840bf84fe80bb00cc0158011007200fc01e805100c601740a98e0880bb05fc0c5403f9c1604641be4039806600f41328039002200ac029837c807300cc01e8265007200fc008803300ba3a4c247813d1d1101760088039007e00cc01e84b50bb2397474782e1008e) (q (ReplayFast.packedGroup 6 0x33c3274035805a0b4c7cb85d11026245c6be8f9902323e44758810b006a375400580d700be044c05689d9094e1bac49286ff06021bf4112842300f500d61698f970ba21f6c0228f7c804700b401a8059078a0f2423480228167005415940b1910e17ca057ceb502320e42034c0b10861005e0298f82801f0154113800f00d23df400b83db01ea3e140b3850280d311b400780c11f0601a405680e7082a10f44f283c5095a0f2c40180af09160a841f6850880d33e0c20a88c9095a02ca00bc0170159003e077800f01763df2007c5d107b6003c53c8ca304da08dc20f84f700d210ec37140ef808e01ca00bc0b30a12134c00b8eae8167279407340178c8602ec7be826d01ea35ec085801b0b9e09b402a8643005a245c7c58f8300d612ec375800f076a030411580b3054a005c47640bb8176039e0208018817700b47c089e5095a04dc7c140ad9f7202b405d804f1f0d02b605d8f8701d202b40738ef901763e1c02580ed81320062073c0bb01ce3e1a074c05300e5039e0228dde817f013403940bb817e01cc05d80e71df243dc0478fbf005a3eac05f8073001a3e544898fb281cf02fc072c05100e5001e003831e817f3ee405686010066153477c807f80920062039c0e7004f01cc0138f4480e70674039807f1f1901ce0138f45091e01cc7d082a501da02fc2758d7e817f01cc7d080271e8a0e6c34880e5095a01bc46480fd13dd01ce0138f4500e601bc07780e901d901ce0138f4501da03a407e8dd70d2212b42478803082a3e72013c4df1f1a039c4098073004e3dfa039c03d017d009e013807281e3012c00c407f80fe1e92077c02d01ca3e6a076c49b1d6503a6336802d1f3600f403c8d7f033a0e6c247820f09d207bc15083cb1292240c1d140e7805a3e6a072c0e51f42123401e870b0ec60a9482090531bad03963b787a4817f07c4038822680ff0c347d08179001a2df46eb84ad17a63e7482e80550f2a0cec0398f4480d702fc03540739bae010c03780410032089c01684df10263e6c7c687a5007a00dc001803300fe03a41b4807281bf3e6c2058fa6817b36048208dd881471744051808704ea2262015c5b90d6a0d52012c0e7005629c488f80e3004a0ab4045c1df225e044485840258056137c05e82070056038c0768a71004a447c07282c708d60b3411180df01161084077836f1b6e3a2440c865c811700ac73d808b0776184440c83552202168452840ef87fe17641c940e5a25e00aa05ec02b0372077c0154025804a3a0c749802b017a03b4071c2b103be26a4858838b08ea1efc50140bd8056039c0ee8d63225e0ad416680e51c2d009605e802501d902f6092802b0baa0ac4852838103be26a4858838b062e432a012c02b223e190c53881df0ba244bc4d490b1010e0c5c20340198032391407780bd1c8e009472980191c8a03c40764025817a391c1b380bd1c8e023c3e5401981ee03b405e8e470032009205ec1011c8a246c72880e301790406080800d1b56040c0228e428207180448d814f1ca104062e78101005a246c0358e508203246c05f8e5081ef393407a83db09be059c387405f80be0ac419440f38c5e0cc407989c5104a1c0a012c5cf0c86009200cc64300a2386c31d86ef0f9600640b940bd81da00b4724836f017903c601686231c9103be25480e381c617340168e49007a01e41cd86350c5203bc72387db0ede392c72180451b5611d401c81ef04160f2c1f080a70a7d03be0168e4901de394c09e8e4a81df17344b180531c85038e016848f1c9102f6254802d1c9203b42468831007a392c05e85fd0c02394c72186eb0c961a8439382a10232381c375863b005a3924426829b053a0ad417d80450d8236ac38390410d2e354c25684ae817b00b472480ed1c9618ec246803d073641d489380bd007236ac02282631c861bac0718e5281db03b4015867481db005472782e30cea205c735802d05de39fa073c5d10055039625a84ae81bb0ebc1f9911f0999031e280835e80530014014802a818700540774029819200a2060c0051e8102ae2ee80aa8113005408440258112006e01284bb0c5a0e3400d4099926e279421e84bf078a0d5c1488469031a0ff404c80c2817b037472240bb808e377a01fc26d0c022db401f84ba815b17647de40a98152278470d40a98086115a02ec0b1015a02a405d80c70096176c31d804500a602f408c81d5003a3a3c60c8e111ce63a141058b9d009e1e3c3ca87911c4e1d243b3879b220241743d180c5018208d40e281711cd223c43028429121214142b783cd079e0172063c04b0c4902ee05480b10bb602ec08b803d009641046af40bd809636d205dc0b10bb6011405d804b017a357c09d8e68815302c42ed802d015103060e38b6b03e902f605e80f501fa39940288e1e817b014c6ac40b1816210f44f283c5095a0f2c05e80c1076602c421e89e5095a02f41e284ef0bb600b41f883df126e0d5c0278f28818305c44f2843d078a13bc2ed837f126e0f7c02783571e2502f61e283cb005a02f42ed8045076637ea05ec5db008a1b8c6f940b1816202b406080bd0bb6177406380532035031e01e839b03aa004c01680150382014c046810b091e1ae44a2901920ea01e404084e8817b176c01680bc8183176c0878411020102c62ed80b1087a27941e284ad079603041d9843d0ca2) (ReplayFast.packedGroup 6 0x14c039804f93a203c2010c02d1f5200040278ef3004225da02ac055008a00e202cc2cd225d00fe30a89c913c900f6016800503be07341e290a108b900ee371893316f900e601680011f0200be0078dd280570fac0008411044d006605180668023004400c40278036000400a8063004e014480e40278002006c00a8063005a01448068945014206d480a401b800200540e0897b024e00e44bd8601000200540e08199003624448af802b0129006e013897b0036031411f802e8037006c01680270c02000401d8f371e523c4c6ba82a50e9a0754832403b805a009c4bd803b009239f201dc001004e25ec061804901f1006e136801a805f389c0208dc4805700ac10d884504b1006e01f801a805700040e081270c020054488915f012a103410d807b04b100a616086af0195009e2ed8001800200a401340018002009c1d7911f07e6019c124830f081e06b40ff402986e20002013c0290001001e00385d103be021c3fa802b2225001e2e88071110e1fd41aa4001800e00bc00080e500c500060178009000e01cc0f8803b004e023c01b803d081600042878403125a01341e58019078a0f1c21c82d1046e18ec04f8335068900f60038073023e000201dc03b0822001c039804d0032376c00380730002023c01b850f063200bc0da80ad0c6a02641578345015226cc118830d05ad00060168001082201a2011c3190046096c041843f017100060038073005e00b4032800100a23bca000c1f1000e009c016803d000202ba01ec02d000e037a000c02d000e01cc026801912ea3eb40238dd9000204ac01e402f83e2067402c84df005d0166016805900d3376401dc0ef000f00b4300820f007601a405e8f8f0c0201d46ec800700ca3e9c0a28037015a276406c86d30dd6081c418882d2202212c1d284050a8502f601d806900ea10446ec4001800202f2030c00100c101e600080788197000413440c78002099205fc001066d02c60008a5881330004501407b8002285a001c001000501d601d80691f5201d40218ef280eb00ec034835112ed01a606e8028807701a401d407183b602c2034c46d01ba001201dc069007625ec00c831900923bd2034c00100e204e401b803b00d2002418c82fb0c02083c056848d0dd615ac13188d108761404289840102d636f421183a7052218ec1de403b80021a941038069001201c4300813901a200dc2e386350c7602b401d807b0e9a1e5c0d281a903a60a8403a8845216e0bb40b58983042d01ee000807101a218d4056848d0c76171c3528327040e01a400486010e9a15ac3cb81a50352074c1508075057e4284043403b8d4a0c9c137820700d200244bd803b00f606a415080cb04b101ee00080d10c6a02b403886010f2e1d3201dc00101a218d405686a5040e01a400480c7007501c604c803480d300040f8819d0ee200ba01bc02d006e01a426f8f4e80d301c401b8faf00d201ec7c5407180e200de01b8f9880e3061c00c804b01323e2a034c4111bc607c45be84ad056e02b421b8208806f00b403480591e9e00dc12f4059800201c201bc03700e6016405f8efd003225ec0278f8a8147077c051408b8ba2022a064c01500e500960168024818b000482040a98002240203ac001052d01a67d78de3008e01cc6f180691b0602a432840698736378c03a8045033a01a2054c43d01cd00de01b80a8817f3eec2ec8fc100b2012477e40bb879624b203dc09900e601ec054c0511df90266300826d007e083c00d407b813201cc208807a8137137c18640998c0209b401f8135003501ee0238de280eb0004009839b0a2901a60178f8a80b30d447c58045009603b46f14037800241046c18053009a3e2c00c8fbb1f6e102c2ec8fc1006e04ac75d803d8cde02b2017c03d00b201a40048075000201c4023802f00a236f4197811f1bc501a602c8069001101d64bd807280d3000400181b700e204e4034907512f601cc01785cb0c6a02b4429850f04bd01a600085c903f62a4202cc0390032016405f8075015101660008071007100f601a8027800201cc7be802d1f1e0834001800b00a2041c03d8eee80433e040298045009601cc0768dd8803f005445c4001807a000400f8601004e0324010403d804e033a00fc03d00a20324013900b003e06047f7403d804e02ec06280c91de6005403180270002180406480c501763bcc010c02120ea0fc2013c027030200f41bf80590d560054062806900021804031803d020e007406486350e1a13a404f84cf050a1a64028804906da1d5404d8e6480d31bc402cc181007a009c07f803d0302009c00a8001018a0324010849106fe1f6c083806312da0a9428880510fe63fc43758ff6804f060401e80bb018a3bbc01a8051004d000606480010132035c01e8069018a060402c40d780d2033e05d80c9000205e47d3801f1f1d02ee06489a9000902661b8800480ff00741b9406983020174062807f1dfe01a4192407f80ba032401e89e880f73e440478f9908da0fac1a581b5015a013402380191baa3e4c095815c80bf03a401ac2d31f2e00d47be835112f601fc7774035806a01146ea403580be35f401a8f9900da056402c405f85a63e5c820850b018a1f6c02cceef009e3df201ac035005a0b4c7cb81191d623e447a180590b9a1f6c7be804b009e006404c8eee80b302b44ec86eb054a)))) (q (q (ReplayFast.packedGroup 5 0x176c0108795004a44043b08017054a124c4a48ed121be3b62012c02d2049008601680010bb6007c00b80130169007e0168001054600b4000801f08161ba200fc02d0c6a18a400b80130736000400a81c1003a01e40f783cb07c20e843e88797014e11e200ec02d07e2000200bc02d003e0002008c0030022005400b800b007200f41e590b1225e174400e848f07461f343f888f108e6140425683c9214201c4010839f13ca024c0308025008e29c401840259bce01446df40218022174400a8017001600e40ef90b1003a123c01e83cb07461f343f88473095a0f2485085f30d42205402d802507160a84326804101c637b2008c011028d007601680111eaa00547c080e3005a00747608017073600447aa80151f02031c88f8fdf0646129c40981df011644bc6c48113055a11ac085838b11f6248c1a381ae803b00b40088f55002a01647c04017802e00842ec801d1efa031c7e64021805a004400b80c109be3f2200ec02d0022137c0604017811200460168011003a00ac00b819d000a003c2ed8deb13a20242008c01d002200aa00ec02d003a06740028431001d007601680f5033a001400785db005614246c6809b1fca2df40ea80ea802f1044016819d000a003c00b801d0bb60464762401d805a0674002800f086200b40ce8005001e176c00b802b091e0074008863b018a27446c68e5d0052075408580490d723c1c4ef80210c5100ae016819d000a27a40074017805a067400285088023004400b8fd4804302040794017805a067400285db001d00460168011033a00142714011805a0674002800f05be00b4247819d000a003c02385db0022047c872840503661fb43f587950e921d746f5848f018a3634016819d000a003c0ea810b173a10a406a8207013a11ba008c02d033a001403f800f801e00446ed8017005600840088171009e3e42015c01100023e0a007c02100560004007402b8056005e03980110002005a015c0f1005600447c889d1004100ae1ed861501e100860168fa7002300bc010805f005e00ac0258073030e0042017c02d00023e04017800100423df4006802d000214242e7806a804300b400080211f020154039840b00a2123c77689131616182401b87d10a02209418e87630542221455740558042000428480010042015408c8eae80ab00b400080211f0201546e98065015a12340628d7b054a27444a481d90ec23bb4418806d0e4e00da032c02d000200847c080551ba60194776848f00f206740628d7b041e03cc0f782a107962524481860480cb00b4032803700f2015400080211ba63e040ce8513018a083c05d81ee80cb17f437840218042) (ReplayFast.packedGroup 4 0x3400980170bb601347344017802200040068013016d00360168011028a006c00685b30b5614ec208811d014a01f4503801c801b004407a80010036051400a801f000600341ed8b7d097613c4010863b00520c3400b4021805a00040a2801503820214011806300a21e9200fc01b0075005e34780bf016602c2009c0110026006c00b801f004a008408c80c5008e11440004025804204640124021804e0084062806f0002010c13040278042009431d8001002a0c6433f80a9004e1dbc159402786320cfc1a089bb115e038432840258f020002010c0c5091e011c00081450bb6025a00fc02d0002176c062900d005a00042ed80fa802f005c01687a10001007600080150382103433f82310b9201dc396915e802f006c00081450bb6366c6d1811f08163682009c011003600040a28017002a176c247801301a6033409e8f74802700040e08017028a006c00e85db0bba123c00f8013002a0754010808d0052042c35c901903de0f2c02b40218002005c00e848f0b92006c00a805100c619fc1508294803f1e94815813d205d007600d8001002e007400f81d5000217742ed814503821e94817820f0a1e0654816401f8156000200ec033003a006c000801500c60144066401d800200cc83a81450bb6009a00bc01b005a007c00e81190002)) (q (ReplayFast.packedGroup 2 0x24009802d00020054001800b008a3762009c009091e00440648015007e03c4000401180a60002004c00d005a0014004400d80ba0006016800d00260044000823b0022006c00680110002004c05b8017002200340008145002600542ed837f020e40142878fff036a011c06d9001025637ca00bc0110002) (q (ReplayFast.packedGroup 1 0xc016800480070674000c00109be0022000c0090002038c0638007018e447c0ef85d1225e06e416382ad0031000600080090022032400a80348003) (ReplayFast.packedGroup 0 0x1a000c00780008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35136 : (runProg 6 (evenMask 217) (s35136,get4 s35136 0) p35136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h50 h51 h57 h67 h74 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35136 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R Z7763 u119 119),(R u65 Z21 65)⟩,⟨(R (R Z1091 u69 69) u81 81),Z5293,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6118,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2726 113),(R Z7032 u119 119),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u5 Z302 5),Z4759,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1247 96),Z5504,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2130 u97 97),Z6342,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u51 Z3016 51),Z7156,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z560 u67 67),Z4992,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1488 u25 25),Z5723,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2295,Z6560,Z2295,Z2295⟩,⟨Z3207,Z7426,Z3207,Z3207⟩⟩,⟨⟨Z771,Z5137,Z771,Z771⟩,⟨(R u96 Z1646 96),Z5869,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6811,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,Z7571,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3828,(R (R Z7823 u118 118) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨Z1129,Z5363,Z1129,Z1129⟩,⟨Z1957,Z6162,Z1957,Z1957⟩,⟨Z2807,Z7074,Z2807,Z2807⟩⟩,⟨⟨Z356,Z4831,Z356,Z356⟩,⟨Z1307,Z5565,Z1307,Z1307⟩,⟨Z2183,(R Z6388 u119 119),Z2183,Z2183⟩,⟨Z3052,(R Z7303 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z621,Z5037,Z621,Z621⟩,⟨Z1516,Z5785,Z1516,Z1516⟩,⟨Z2328,(R Z6640 u119 119),Z2328,Z2328⟩,⟨(R Z3262 u119 119),Z7465,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5160,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5974,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R (R Z6874 u118 118) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3517,Z7609,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3863,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1167,Z5434,Z1167,Z1167⟩,⟨(R Z2027 u119 119),Z6263,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7094,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4888,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1390 89),Z5618,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u99 Z2224 99),(R Z6436 u119 119),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7336,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z5062,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1557 96),Z5811,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,(R Z6698 u119 119),Z2345,Z2345⟩,⟨Z3337,Z7489,Z3337,Z3337⟩⟩,⟨⟨Z936,Z5211,Z936,Z936⟩,⟨(R u99 Z1796 99),Z6028,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2485 112),Z6939,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3618,Z7632,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z284,Z3882,Z284,Z284⟩,⟨(R u32 Z1209 32),Z5477,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),Z6300,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2990,Z7116,Z2990,Z2990⟩⟩,⟨⟨Z522,Z4943,Z522,Z522⟩,⟨(R u32 Z1430 32),Z5671,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),(R Z6478 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3154,Z7403,Z3154,Z3154⟩⟩,⟨⟨(R Z723 u74 74),Z5092,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),Z5846,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6746,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3418,Z7529,Z3418,Z3418⟩⟩,⟨⟨(R u116 Z1022 116),Z5261,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6074,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 Z2667 116),Z6969,(R u116 Z2667 116),(R u116 Z2667 116)⟩,⟨Z3672,Z7671,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3760,Z7768,(R u65 Z65 65)⟩,⟨Z1101,Z5304,Z1101,Z1101⟩,⟨Z1927,Z6124,Z1927,Z1927⟩,⟨Z2750,Z7056,Z2750,Z2750⟩⟩,⟨⟨Z320,Z4768,Z320,Z320⟩,⟨(R u89 Z1286 89),Z5508,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2135 u97 97),Z6352,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3028,(R Z7165 u118 118),Z3028,Z3028⟩⟩,⟨⟨Z565,Z5007,Z565,Z565⟩,⟨(R u89 Z1499 89),Z5738,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2306,(R Z6609 u118 118),Z2306,Z2306⟩,⟨Z3222,Z7431,Z3222,Z3222⟩⟩,⟨⟨Z775,Z5142,Z775,Z775⟩,⟨(R u96 Z1650 96),Z5874,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z6822,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3465,Z7576,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z180,Z3832,(R Z7829 u119 119),Z180⟩,⟨(R Z1143 u118 118),Z5389,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1974 u118 118),Z6236,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2866 u52 52),Z7079,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z375,Z4850,Z375,Z375⟩,⟨(R u89 Z1335 89),Z5580,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2187 u74 74),Z6400,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3078 u52 52),Z7310,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u5 Z632 5),Z5042,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1522 32),Z5794,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,Z6648,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7470 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5173,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1750,Z5990,Z1750,Z1750⟩,⟨(R u112 Z2473 112),Z6887,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3528,(R Z7614 u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3868,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1185,Z5438,Z1185,Z1185⟩,⟨(R u48 Z2038 48),(R Z6276 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2962,Z7100,Z2962,Z2962⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4903,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1398 89),Z5634,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u99 Z2229 99),Z6448,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3133,Z7354,Z3133,Z3133⟩⟩,⟨⟨(R Z670 u69 69),Z5066,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1561 96),Z5815,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6710,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,(R Z7496 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z967,Z5221,Z967,Z967⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6042,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2515 113),Z6944,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,(R Z7648 u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z289,Z3886,Z289,Z289⟩,⟨(R u32 Z1218 32),Z5484,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z6311,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2994,(R Z7133 u119 119),Z2994,Z2994⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4959,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5687,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),Z6485,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,Z7409,Z3158,Z3158⟩⟩,⟨⟨Z737,Z5100,Z737,Z737⟩,⟨(R u96 Z1606 96),Z5850,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z6780,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3425,Z7544,Z3425,Z3425⟩⟩,⟨⟨(R u116 Z1030 116),Z5265,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1860 116),(R Z6088 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2671 116),Z6975,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3688,(R Z7684 u119 119),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3764,Z7801,(R Z87 u74 74)⟩,⟨Z1114,Z5308,Z1114,Z1114⟩,⟨Z1934,Z6142,Z1934,Z1934⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7064 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z336,Z4779,Z336,Z336⟩,⟨(R u89 Z1293 89),Z5537,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u10 Z2146 10),Z6362,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3037,Z7170,Z3037,Z3037⟩⟩,⟨⟨Z590,Z5019,Z590,Z590⟩,⟨(R u89 Z1504 89),Z5744,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2313,(R Z6616 u119 119),Z2313,Z2313⟩,⟨Z3226,Z7446,Z3226,Z3226⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5146,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5950,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z6840,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,(R Z7592 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z185,Z3848,Z185,Z185⟩,⟨(R Z1147 u118 118),Z5418,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1998 u35 35),Z6244,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u113 Z2924 113),Z7083,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z380,Z4862,Z380,Z380⟩,⟨(R u89 Z1342 89),Z5584,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2193,Z6410,Z2193,Z2193⟩,⟨(R u116 Z3092 116),Z7322,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z647,Z5053,Z647,Z647⟩,⟨(R u32 Z1533 32),Z5800,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2337,(R Z6680 u118 118),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7480 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z923,Z5185,Z923,Z923⟩,⟨Z1756,Z6004,Z1756,Z1756⟩,⟨(R u112 Z2477 112),Z6894,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3572,(R (R Z7623 u118 118) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3873,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1195,Z5453,Z1195,Z1195⟩,⟨(R u48 Z2045 48),Z6284,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2976,Z7105,Z2976,Z2976⟩⟩,⟨⟨(R u10 Z478 10),Z4911,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u89 Z1402 89),Z5644,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u99 Z2233 99),Z6462,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3140,Z7370,Z3140,Z3140⟩⟩,⟨⟨(R u10 Z678 10),Z5070,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1576 32),Z5832,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z6734,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,Z7502,Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5237,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1840 u35 35),Z6050,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6957,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3641,Z7660,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z293,Z4741,Z293,Z293⟩,⟨(R u96 Z1232 96),Z5490,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6322,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2998,(R Z7147 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z542,Z4969,Z542,Z542⟩,⟨(R u96 Z1451 96),Z5702,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),Z6492,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3179,Z7415,Z3179,Z3179⟩⟩,⟨⟨Z745,Z5116,Z745,Z745⟩,⟨(R u32 Z1628 32),Z5857,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),Z6786,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,Z7550,Z3434,Z3434⟩⟩,⟨⟨Z1042,Z5280,Z1042,Z1042⟩,⟨(R (R Z1892 u33 33) u53 53),Z6096,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6993,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3703,(R Z7743 u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3816,(R Z7812 u119 119),Z160⟩,⟨Z1122,Z5314,Z1122,Z1122⟩,⟨Z1950,(R Z6155 u119 119),Z1950,Z1950⟩,⟨Z2796,Z7068,Z2796,Z2796⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4811,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5558,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2168,Z6374,Z2168,Z2168⟩,⟨(R Z3047 u115 115),Z7297,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z616,Z5026,Z616,Z616⟩,⟨(R u89 Z1509 89),Z5749,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2318,Z6628,Z2318,Z2318⟩,⟨Z3236,Z7452,Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5152,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5958,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),(R Z6858 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3498,Z7596,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3859,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1160,Z5430,Z1160,Z1160⟩,⟨(R u99 Z2010 99),Z6254,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u113 Z2933 113),(R Z7090 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z403,Z4871,Z403,Z403⟩,⟨(R Z1381 u25 25),Z5597,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2211 u35 35),Z6422,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3108,Z7330,Z3108,Z3108⟩⟩,⟨⟨Z654,Z5058,Z654,Z654⟩,⟨(R u96 Z1547 96),Z5805,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R Z6690 u119 119),Z2341,Z2341⟩,⟨Z3328,(R Z7484 u119 119),Z3328,Z3328⟩⟩,⟨⟨(R Z931 u81 81),Z5197,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1760 u97 97),Z6020,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2481 112),Z6919,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3613,(R Z7627 u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z261,Z3878,Z261,Z261⟩,⟨(R Z1199 u119 119),Z5463,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2058 112),Z6292,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,Z7111,Z2985,Z2985⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4926,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1419 32),Z5650,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),Z6466,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3150,(R Z7378 u118 118),Z3150,Z3150⟩⟩,⟨⟨Z717,Z5078,Z717,Z717⟩,⟨(R u32 Z1582 32),Z5838,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z6740,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3397,Z7510,Z3397,Z3397⟩⟩,⟨⟨Z1016,Z5257,Z1016,Z1016⟩,⟨(R u99 Z1846 99),Z6062,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6964,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3661,Z7665,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4751,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1241 96),Z5499,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R Z6334 u119 119),Z2110,Z2110⟩,⟨Z3006,Z7151,Z3006,Z3006⟩⟩,⟨⟨Z550,Z4982,Z550,Z550⟩,⟨(R u96 Z1458 96),Z5707,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),Z6544,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3191,Z7420,Z3191,Z3191⟩⟩,⟨⟨Z749,Z5125,Z749,Z749⟩,⟨(R u32 Z1642 32),Z5862,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z6798,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,(R Z7563 u119 119),Z3454,Z3454⟩⟩,⟨⟨Z1072,Z5284,Z1072,Z1072⟩,⟨Z1911,Z6110,Z1911,Z1911⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7014,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3719,(R Z7750 u119 119),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3756,(R Z7764 u119 119),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R (R Z1093 u69 69) u81 81),Z5296,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6120,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2731 u118 118) u119 119),(R Z7033 u119 119),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨Z308,Z4761,Z308,Z308⟩,⟨(R u89 Z1281 89),Z5505,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2131 u97 97),Z6344,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u51 Z3017 51),Z7157,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z562 u67 67),Z5001,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1489 u25 25),Z5724,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2300,Z6564,Z2300,Z2300⟩,⟨(R Z3208 u118 118),Z7427,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z772,Z5138,Z772,Z772⟩,⟨(R u96 Z1647 96),Z5870,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z6817,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,(R Z7573 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3829,(R Z7825 u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨Z1133,Z5368,Z1133,Z1133⟩,⟨Z1959,Z6164,Z1959,Z1959⟩,⟨Z2840,Z7075,Z2840,Z2840⟩⟩,⟨⟨Z357,Z4839,Z357,Z357⟩,⟨(R u10 Z1324 10),Z5567,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2184 u74 74),Z6392,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3073 u52 52),Z7304,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z622,Z5039,Z622,Z622⟩,⟨Z1519,Z5788,Z1519,Z1519⟩,⟨Z2329,Z6642,Z2329,Z2329⟩,⟨Z3264,Z7466,Z3264,Z3264⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5161,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5978,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R Z6880 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3521,Z7610,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3864,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1175,Z5435,Z1175,Z1175⟩,⟨Z2030,Z6264,Z2030,Z2030⟩,⟨Z2946,Z7095,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),Z4898,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5621,Z1394,Z1394⟩,⟨(R u99 Z2226 99),Z6440,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7338 u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z666 u69 69),Z5063,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1558 96),Z5812,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2346,(R Z6700 u119 119),Z2346,Z2346⟩,⟨Z3339,Z7491,Z3339,Z3339⟩⟩,⟨⟨(R u51 Z945 51),Z5213,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6030,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2487 112),(R Z6941 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3619,Z7644,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z285,Z3883,Z285,Z285⟩,⟨(R u32 Z1210 32),Z5478,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),Z6302,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,Z7117,Z2991,Z2991⟩⟩,⟨⟨Z531,Z4953,Z531,Z531⟩,⟨(R u32 Z1431 32),Z5676,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R Z6480 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3155,Z7404,Z3155,Z3155⟩⟩,⟨⟨Z724,Z5093,Z724,Z724⟩,⟨(R u96 Z1603 96),Z5847,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6747,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3420,Z7530,Z3420,Z3420⟩⟩,⟨⟨(R u116 Z1024 116),Z5262,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6076,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 Z2668 116),Z6970,(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3675,(R (R Z7678 u118 118) u119 119),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3761,(R Z7798 u118 118),(R u65 Z67 65)⟩,⟨Z1102,Z5305,Z1102,Z1102⟩,⟨Z1930,Z6130,Z1930,Z1930⟩,⟨Z2754,Z7060,Z2754,Z2754⟩⟩,⟨⟨(R Z325 u3 3),Z4771,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u89 Z1287 89),Z5511,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2136,Z6353,Z2136,Z2136⟩,⟨Z3031,(R Z7167 u119 119),Z3031,Z3031⟩⟩,⟨⟨(R u10 Z567 10),Z5012,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1500,Z5741,Z1500,Z1500⟩,⟨Z2308,(R Z6611 u118 118),Z2308,Z2308⟩,⟨Z3223,Z7432,Z3223,Z3223⟩⟩,⟨⟨Z777,Z5143,Z777,Z777⟩,⟨(R u96 Z1651 96),(R Z5934 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),(R Z6824 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3467,Z7577,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z181,Z3842,(R (R Z7844 u118 118) u119 119),Z181⟩,⟨(R Z1144 u118 118),Z5397,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1976 u118 118),Z6238,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u116 Z2885 116),Z7080,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z377,Z4854,Z377,Z377⟩,⟨(R u89 Z1337 89),Z5581,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2188 u74 74),Z6401,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u116 Z3080 116),Z7312,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u5 Z633 5),Z5049,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1523 32),Z5797,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,Z6650,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7471,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z5177,Z920,Z920⟩,⟨Z1751,Z5992,Z1751,Z1751⟩,⟨(R u112 Z2474 112),Z6888,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3531,Z7615,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3869,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1186,Z5439,Z1186,Z1186⟩,⟨(R u48 Z2039 48),(R Z6278 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7102 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u10 Z471 10),Z4904,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u89 Z1399 89),Z5636,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u99 Z2230 99),Z6453,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3134,Z7355,Z3134,Z3134⟩⟩,⟨⟨Z671,Z5067,Z671,Z671⟩,⟨(R u32 Z1573 32),Z5816,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z6712,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3355,(R Z7497 u119 119),Z3355,Z3355⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5227,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1818,Z6044,Z1818,Z1818⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6946,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3635,Z7649,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z290,Z4733,Z290,Z290⟩,⟨(R u32 Z1219 32),Z5486,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),Z6312,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2995,Z7134,Z2995,Z2995⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4962,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5692,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),Z6486,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3163,Z7410,Z3163,Z3163⟩⟩,⟨⟨Z738,Z5101,Z738,Z738⟩,⟨(R u96 Z1607 96),Z5852,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),Z6781,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3427,Z7545,Z3427,Z3427⟩⟩,⟨⟨(R u116 Z1031 116),Z5266,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1871,Z6090,Z1871,Z1871⟩,⟨(R u116 Z2672 116),(R Z6978 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3697,Z7685,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3810,Z7802,Z141⟩,⟨Z1116,Z5309,Z1116,Z1116⟩,⟨Z1941,(R Z6150 u118 118),Z1941,Z1941⟩,⟨(R u51 Z2792 51),Z7065,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z346,Z4790,Z346,Z346⟩,⟨(R u89 Z1296 89),Z5554,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u10 Z2156 10),Z6364,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3041,Z7172,Z3041,Z3041⟩⟩,⟨⟨(R Z612 u74 74),Z5020,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u89 Z1505 89),Z5745,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2314,Z6620,Z2314,Z2314⟩,⟨Z3228,(R Z7449 u119 119),Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5147,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5951,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z6841,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,(R Z7593 u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z186,Z3849,Z186,Z186⟩,⟨Z1148,Z5423,Z1148,Z1148⟩,⟨Z2001,Z6245,Z2001,Z2001⟩,⟨(R u113 Z2927 113),Z7085,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z386,Z4863,Z386,Z386⟩,⟨(R Z1359 u74 74),Z5585,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2199,Z6412,Z2199,Z2199⟩,⟨(R u116 Z3093 116),Z7324,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z648,Z5054,Z648,Z648⟩,⟨(R u32 Z1534 32),Z5801,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,(R Z6684 u118 118),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7481 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z926,Z5186,Z926,Z926⟩,⟨Z1757,(R Z6012 u118 118),Z1757,Z1757⟩,⟨(R u112 Z2478 112),(R Z6896 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3578,(R Z7624 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3874,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R Z1196 u119 119),Z5455,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u48 Z2047 48),Z6286,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2978,Z7106,Z2978,Z2978⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4916,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1404,Z5645,Z1404,Z1404⟩,⟨(R u99 Z2235 99),Z6463,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3141,(R Z7372 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z695,Z5071,Z695,Z695⟩,⟨(R u32 Z1578 32),Z5833,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),Z6735,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3393,Z7504,Z3393,Z3393⟩⟩,⟨⟨Z989,Z5240,Z989,Z989⟩,⟨(R (R Z1843 u35 35) u52 52),Z6052,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u113 Z2556 113),Z6959,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3654,(R Z7662 u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4744,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1235 96),Z5491,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6324,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2999,(R Z7148 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z544,Z4972,Z544,Z544⟩,⟨(R u96 Z1452 96),Z5704,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),Z6538,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,Z7416,Z3181,Z3181⟩⟩,⟨⟨Z746,Z5117,Z746,Z746⟩,⟨(R u32 Z1629 32),Z5858,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),(R Z6788 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,Z7551,Z3437,Z3437⟩⟩,⟨⟨(R u5 Z1050 5),Z5281,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z1899,Z6100,Z1899,Z1899⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6997 u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3704,(R Z7744 u119 119),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3817,(R Z7813 u119 119),Z161⟩,⟨Z1124,Z5342,Z1124,Z1124⟩,⟨Z1951,(R Z6156 u119 119),Z1951,Z1951⟩,⟨Z2797,Z7069,Z2797,Z2797⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4812,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5561,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2170,Z6376,Z2170,Z2170⟩,⟨(R Z3049 u115 115),Z7299,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z617 u74 74),Z5027,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1510 89),Z5750,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2319,(R Z6634 u118 118),Z2319,Z2319⟩,⟨(R Z3258 u119 119),Z7461,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5154,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨(R u48 Z2458 48),(R Z6859 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,Z7605,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3860,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1161,Z5431,Z1161,Z1161⟩,⟨(R u99 Z2014 99),Z6256,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7091 u119 119),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z404,Z4874,Z404,Z404⟩,⟨(R Z1383 u25 25),Z5601,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2214 u35 35),Z6424,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3109,Z7331,Z3109,Z3109⟩⟩,⟨⟨Z656,Z5059,Z656,Z656⟩,⟨(R u96 Z1548 96),Z5807,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,(R Z6692 u119 119),Z2342,Z2342⟩,⟨Z3331,(R Z7485 u119 119),Z3331,Z3331⟩⟩,⟨⟨(R Z932 u81 81),Z5198,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1761 u97 97),Z6022,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2482 112),(R Z6928 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3614,(R Z7629 u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z262,Z3879,Z262,Z262⟩,⟨(R Z1200 u119 119),Z5464,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u112 Z2061 112),Z6294,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2986,(R Z7113 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z512,Z4927,Z512,Z512⟩,⟨(R u32 Z1420 32),Z5652,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),Z6468,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3151,Z7398,Z3151,Z3151⟩⟩,⟨⟨(R Z718 u74 74),Z5083,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1599 96),Z5840,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6741,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3399,Z7523,Z3399,Z3399⟩⟩,⟨⟨Z1017,Z5258,Z1017,Z1017⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6063,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6966 u118 118),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3665,(R Z7668 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4752,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1242 96),Z5501,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2113,(R Z6336 u119 119),Z2113,Z2113⟩,⟨(R u51 Z3007 51),(R Z7153 u118 118),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z554,Z4984,Z554,Z554⟩,⟨Z1466,Z5712,Z1466,Z1466⟩,⟨(R u112 Z2285 112),(R Z6552 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3194,Z7421,Z3194,Z3194⟩⟩,⟨⟨Z761,Z5127,Z761,Z761⟩,⟨(R u96 Z1643 96),Z5864,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z6806,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,Z7566,Z3455,Z3455⟩⟩,⟨⟨Z1077,Z5287,Z1077,Z1077⟩,⟨(R Z1918 u97 97),Z6113,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2680 116),(R Z7018 u119 119),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3733,Z7751,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7765 u119 119),(R u65 Z62 65)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5298,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1924,Z6121,Z1924,Z1924⟩,⟨Z2748,Z7054,Z2748,Z2748⟩⟩,⟨⟨Z309,Z4763,Z309,Z309⟩,⟨(R u89 Z1283 89),Z5506,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R Z2133 u97 97),Z6346,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3018,(R (R Z7163 u118 118) u119 119),Z3018,Z3018⟩⟩,⟨⟨(R Z563 u67 67),Z5002,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u89 Z1497 89),Z5727,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2301,Z6568,Z2301,Z2301⟩,⟨(R Z3210 u118 118),(R Z7429 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z773,Z5139,Z773,Z773⟩,⟨(R u96 Z1648 96),Z5871,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z6819,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3463,(R Z7574 u119 119),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z178,Z3830,(R Z7827 u119 119),Z178⟩,⟨Z1138,Z5375,Z1138,Z1138⟩,⟨(R Z1971 u118 118),Z6168,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2843,(R Z7077 u118 118),Z2843,Z2843⟩⟩,⟨⟨Z359,Z4848,Z359,Z359⟩,⟨(R u10 Z1327 10),Z5577,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2185 u74 74),Z6396,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3075,Z7305,Z3075,Z3075⟩⟩,⟨⟨(R u5 Z627 5),Z5040,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1520 32),Z5792,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2330,Z6644,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7467,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5163,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5981,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6885,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3525,Z7611,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3865,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1177,Z5436,Z1177,Z1177⟩,⟨(R u48 Z2032 48),Z6266,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,Z7097,Z2958,Z2958⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4900,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1395,Z5624,Z1395,Z1395⟩,⟨Z2227,Z6442,Z2227,Z2227⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7339 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z5064,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1559 96),Z5813,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2347,Z6704,Z2347,Z2347⟩,⟨Z3341,Z7493,Z3341,Z3341⟩⟩,⟨⟨(R u51 Z954 51),Z5217,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6038,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2507 113),(R Z6942 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,Z7645,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z286,Z3884,Z286,Z286⟩,⟨(R u32 Z1215 32),Z5479,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z6304,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2992,Z7129,Z2992,Z2992⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4956,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5678,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),Z6482,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3156,(R Z7406 u118 118),Z3156,Z3156⟩⟩,⟨⟨Z735,Z5097,Z735,Z735⟩,⟨(R u96 Z1604 96),Z5848,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6767,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3422,Z7539,Z3422,Z3422⟩⟩,⟨⟨(R u116 Z1025 116),Z5263,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1856 116),(R Z6084 u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2669 116),Z6972,(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3677,(R Z7682 u119 119),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7799 u119 119),(R u65 Z68 65)⟩,⟨Z1105,Z5306,Z1105,Z1105⟩,⟨Z1931,Z6132,Z1931,Z1931⟩,⟨(R (R Z2756 u50 50) u53 53),Z7061,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z334,Z4773,Z334,Z334⟩,⟨(R u89 Z1290 89),Z5516,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2144,Z6354,Z2144,Z2144⟩,⟨Z3032,(R Z7168 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R u10 Z569 10),Z5014,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1502,Z5742,Z1502,Z1502⟩,⟨Z2310,(R Z6612 u118 118),Z2310,Z2310⟩,⟨Z3224,Z7433,Z3224,Z3224⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5144,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),(R Z5938 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R Z6825 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3488,Z7589,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z182,Z3845,(R Z7849 u119 119),Z182⟩,⟨(R Z1145 u118 118),Z5414,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1977,Z6240,Z1977,Z1977⟩,⟨(R (R Z2890 u118 118) u119 119),Z7081,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z378,Z4859,Z378,Z378⟩,⟨(R u89 Z1338 89),Z5582,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨(R u116 Z3086 116),(R Z7316 u119 119),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z634,Z5051,Z634,Z634⟩,⟨(R u32 Z1531 32),Z5798,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,Z6652,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7472,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z921,Z5183,Z921,Z921⟩,⟨Z1753,Z5998,Z1753,Z1753⟩,⟨(R u112 Z2475 112),Z6889,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3533,Z7616,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3871,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1188,Z5440,Z1188,Z1188⟩,⟨(R u48 Z2041 48),(R Z6280 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7103 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u10 Z472 10),Z4905,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u89 Z1400 89),Z5637,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2231,Z6454,Z2231,Z2231⟩,⟨Z3137,(R Z7358 u119 119),Z3137,Z3137⟩⟩,⟨⟨(R u10 Z676 10),Z5068,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1574 32),Z5819,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),Z6718,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3359,Z7499,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5230,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1831,Z6046,Z1831,Z1831⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6947,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3637,Z7650,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z291,Z4734,Z291,Z291⟩,⟨(R u32 Z1221 32),Z5487,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨Z2996,Z7135,Z2996,Z2996⟩⟩,⟨⟨Z539,Z4964,Z539,Z539⟩,⟨(R u96 Z1446 96),Z5697,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),Z6488,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3175,Z7411,Z3175,Z3175⟩⟩,⟨⟨Z739,Z5104,Z739,Z739⟩,⟨(R u96 Z1608 96),Z5855,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,Z6783,Z2401,Z2401⟩,⟨Z3430,(R Z7547 u118 118),Z3430,Z3430⟩⟩,⟨⟨(R u116 Z1034 116),Z5267,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1873,Z6092,Z1873,Z1873⟩,⟨(R u116 Z2673 116),Z6979,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3699,Z7687,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3813,(R (R Z7808 u118 118) u119 119),Z158⟩,⟨Z1119,Z5310,Z1119,Z1119⟩,⟨Z1943,(R Z6152 u118 118),Z1943,Z1943⟩,⟨(R u51 Z2794 51),Z7066,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4800,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u89 Z1299 89),Z5555,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2164,Z6370,Z2164,Z2164⟩,⟨Z3044,Z7293,Z3044,Z3044⟩⟩,⟨⟨(R Z613 u74 74),Z5022,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1507,Z5746,Z1507,Z1507⟩,⟨Z2315,Z6622,Z2315,Z2315⟩,⟨Z3234,Z7450,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5148,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5954,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R Z6844 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,Z7594,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,⟨Z1149,Z5427,Z1149,Z1149⟩,⟨(R u99 Z2004 99),Z6246,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7087,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z391,Z4865,Z391,Z391⟩,⟨Z1360,Z5586,Z1360,Z1360⟩,⟨Z2205,Z6418,Z2205,Z2205⟩,⟨Z3101,Z7325,Z3101,Z3101⟩⟩,⟨⟨Z650,Z5056,Z650,Z650⟩,⟨(R u32 Z1535 32),Z5803,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R Z6686 u118 118),Z2339,Z2339⟩,⟨Z3318,(R Z7482 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z927,Z5189,Z927,Z927⟩,⟨Z1758,(R Z6014 u119 119),Z1758,Z1758⟩,⟨(R u112 Z2479 112),(R Z6897 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3589,(R Z7625 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R Z1197 u119 119),Z5459,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u48 Z2048 48),Z6288,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2983,Z7108,Z2983,Z2983⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4919,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1406,Z5648,Z1406,Z1406⟩,⟨Z2238,Z6464,Z2238,Z2238⟩,⟨Z3146,(R Z7373 u119 119),Z3146,Z3146⟩⟩,⟨⟨Z706,Z5072,Z706,Z706⟩,⟨(R u32 Z1580 32),Z5836,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),Z6736,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3394,Z7505,Z3394,Z3394⟩⟩,⟨⟨Z992,Z5242,Z992,Z992⟩,⟨(R Z1844 u52 52),Z6054,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2557 113),Z6961,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3656,(R Z7663 u119 119),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4746,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1236 96),Z5492,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6330 u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3004 51),Z7149,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z545,Z4974,Z545,Z545⟩,⟨(R u96 Z1456 96),Z5705,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),Z6540,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3182,(R Z7418 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z747,Z5118,Z747,Z747⟩,⟨(R u32 Z1633 32),Z5859,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R Z6789 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,(R (R Z7557 u118 118) u119 119),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5282,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1900,Z6106,Z1900,Z1900⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7009,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3706,Z7746,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3823,(R Z7814 u119 119),(R (R Z162 u2 2) u3 3)⟩,⟨Z1126,Z5353,Z1126,Z1126⟩,⟨Z1954,Z6158,Z1954,Z1954⟩,⟨(R u51 Z2804 51),Z7070,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z353,Z4821,Z353,Z353⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5563,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2176,(R Z6384 u118 118),Z2176,Z2176⟩,⟨(R Z3050 u115 115),Z7300,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z618,Z5028,Z618,Z618⟩,⟨(R u89 Z1511 89),Z5752,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2326,(R Z6636 u118 118),Z2326,Z2326⟩,⟨Z3260,(R Z7463 u118 118),Z3260,Z3260⟩⟩,⟨⟨Z883,Z5158,Z883,Z883⟩,⟨Z1723,Z5968,Z1723,Z1723⟩,⟨(R u48 Z2461 48),Z6861,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3505,(R Z7607 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3861,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1164,Z5432,Z1164,Z1164⟩,⟨(R u99 Z2016 99),Z6261,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 Z2936 113),Z7092,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z405,Z4875,Z405,Z405⟩,⟨(R u89 Z1388 89),Z5603,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u99 Z2217 99),(R Z6432 u118 118),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3115,Z7333,Z3115,Z3115⟩⟩,⟨⟨Z657,Z5060,Z657,Z657⟩,⟨(R u96 Z1549 96),Z5809,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,(R Z6694 u119 119),Z2343,Z2343⟩,⟨Z3333,Z7486,Z3333,Z3333⟩⟩,⟨⟨(R Z933 u81 81),Z5203,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1762 u97 97),Z6024,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2483 112),Z6933,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3615,Z7630,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z263,Z3880,Z263,Z263⟩,⟨(R u32 Z1203 32),Z5474,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),Z6296,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R Z7114 u119 119),Z2988,Z2988⟩⟩,⟨⟨Z518,Z4932,Z518,Z518⟩,⟨(R u32 Z1425 32),Z5658,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),(R Z6476 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3152,Z7399,Z3152,Z3152⟩⟩,⟨⟨(R Z720 u74 74),Z5089,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),Z5843,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),(R Z6743 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3412,Z7524,Z3412,Z3412⟩⟩,⟨⟨Z1018,Z5259,Z1018,Z1018⟩,⟨(R u99 Z1848 99),Z6064,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6967 u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3666,(R Z7669 u119 119),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z299,Z4757,Z299,Z299⟩,⟨(R u96 Z1244 96),Z5502,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2116,Z6338,Z2116,Z2116⟩,⟨(R u51 Z3008 51),(R Z7154 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z557,Z4986,Z557,Z557⟩,⟨Z1475,Z5720,Z1475,Z1475⟩,⟨(R u112 Z2286 112),(R Z6556 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u118 118),Z7422,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z764,Z5128,Z764,Z764⟩,⟨(R u96 Z1644 96),Z5865,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z6808,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,Z7568,Z3456,Z3456⟩⟩,⟨⟨Z1083,Z5288,Z1083,Z1083⟩,⟨(R (R Z1919 u69 69) u97 97),Z6114,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),(R (R Z7027 u118 118) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3735,Z7753,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z3759,Z7766,(R u65 Z64 65)⟩,⟨Z1095,Z5303,Z1095,Z1095⟩,⟨Z1925,Z6122,Z1925,Z1925⟩,⟨Z2749,Z7055,Z2749,Z2749⟩⟩,⟨⟨Z310,Z4767,Z310,Z310⟩,⟨(R u89 Z1284 89),Z5507,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2134 u97 97),Z6348,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3026,(R Z7164 u118 118),Z3026,Z3026⟩⟩,⟨⟨(R Z564 u67 67),Z5005,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u89 Z1498 89),Z5733,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2303,Z6602,Z2303,Z2303⟩,⟨Z3211,(R Z7430 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z774,Z5141,Z774,Z774⟩,⟨(R u96 Z1649 96),Z5872,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z6821,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3464,Z7575,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z179,Z3831,(R Z7828 u119 119),Z179⟩,⟨Z1142,Z5386,Z1142,Z1142⟩,⟨Z1972,Z6234,Z1972,Z1972⟩,⟨(R Z2865 u52 52),(R Z7078 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z374,Z4849,Z374,Z374⟩,⟨(R Z1329 u25 25),Z5579,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2186 u74 74),Z6398,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3077 u52 52),Z7306,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z628,Z5041,Z628,Z628⟩,⟨(R u32 Z1521 32),Z5793,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2331,Z6646,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7469 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5164,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5982,Z1749,Z1749⟩,⟨(R u112 Z2472 112),Z6886,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3527,(R Z7613 u118 118),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3866,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1180,Z5437,Z1180,Z1180⟩,⟨(R u48 Z2035 48),(R Z6274 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,Z7099,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z450 65),Z4901,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 Z1397 89),Z5633,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2228,Z6444,Z2228,Z2228⟩,⟨Z3132,Z7341,Z3132,Z3132⟩⟩,⟨⟨(R Z669 u69 69),Z5065,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1560 96),Z5814,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,Z6708,Z2348,Z2348⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5220,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6040,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2508 113),Z6943,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R Z7647 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z287,Z3885,Z287,Z287⟩,⟨(R u32 Z1216 32),Z5480,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),Z6310,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2993,Z7130,Z2993,Z2993⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4957,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5679,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),Z6484,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3157,(R Z7407 u119 119),Z3157,Z3157⟩⟩,⟨⟨Z736,Z5098,Z736,Z736⟩,⟨(R u96 Z1605 96),Z5849,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z6771,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3424,(R Z7542 u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u116 Z1028 116),Z5264,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1858 116),(R Z6086 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2670 116),Z6974,(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3684,(R Z7683 u119 119),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3763,Z7800,(R u65 Z71 65)⟩,⟨Z1112,Z5307,Z1112,Z1112⟩,⟨Z1932,Z6138,Z1932,Z1932⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7063 u118 118),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z335,Z4774,Z335,Z335⟩,⟨(R u89 Z1292 89),Z5534,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u10 Z2145 10),Z6356,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3035,(R Z7169 u119 119),Z3035,Z3035⟩⟩,⟨⟨(R u10 Z581 10),Z5016,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u89 Z1503 89),Z5743,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2312,(R Z6614 u119 119),Z2312,Z2312⟩,⟨Z3225,Z7445,Z3225,Z3225⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5145,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5946,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),Z6827,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3489,Z7590,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z184,Z3847,(R Z7851 u119 119),Z184⟩,⟨(R Z1146 u118 118),Z5417,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1993,Z6242,Z1993,Z1993⟩,⟨(R u113 Z2921 113),Z7082,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z379,Z4861,Z379,Z379⟩,⟨(R u89 Z1340 89),Z5583,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2192,Z6404,Z2192,Z2192⟩,⟨(R u116 Z3087 116),Z7320,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z645,Z5052,Z645,Z645⟩,⟨(R u32 Z1532 32),Z5799,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,(R (R Z6676 u118 118) u119 119),Z2336,Z2336⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7479 u118 118) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z922,Z5184,Z922,Z922⟩,⟨Z1755,Z6002,Z1755,Z1755⟩,⟨(R u112 Z2476 112),Z6893,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3564,Z7617,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3872,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1191,Z5442,Z1191,Z1191⟩,⟨(R u48 Z2044 48),Z6282,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7104,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u10 Z475 10),Z4910,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u89 Z1401 89),Z5638,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u99 Z2232 99),Z6456,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3139,Z7359,Z3139,Z3139⟩⟩,⟨⟨(R u10 Z677 10),Z5069,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1575 32),Z5831,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),(R Z6727 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3385,Z7500,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5236,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1833,Z6048,Z1833,Z1833⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6955 u119 119),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3639,Z7651,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z292,Z4740,Z292,Z292⟩,⟨(R u96 Z1229 96),Z5489,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,Z6320,Z2084,Z2084⟩,⟨Z2997,Z7145,Z2997,Z2997⟩⟩,⟨⟨Z541,Z4965,Z541,Z541⟩,⟨(R u96 Z1450 96),Z5700,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),Z6490,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3176,Z7413,Z3176,Z3176⟩⟩,⟨⟨Z740,Z5105,Z740,Z740⟩,⟨(R u32 Z1627 32),Z5856,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),Z6785,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,(R Z7548 u119 119),Z3433,Z3433⟩⟩,⟨⟨Z1036,Z5272,Z1036,Z1036⟩,⟨(R u5 Z1880 5),Z6094,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u116 Z2674 116),Z6980,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3701,Z7741,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3814,(R Z7810 u118 118),Z159⟩,⟨Z1121,Z5312,Z1121,Z1121⟩,⟨Z1946,(R Z6154 u119 119),Z1946,Z1946⟩,⟨Z2795,Z7067,Z2795,Z2795⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4803,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5557,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2167,Z6372,Z2167,Z2167⟩,⟨(R Z3046 u115 115),Z7295,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z614 u74 74),Z5025,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1508,Z5748,Z1508,Z1508⟩,⟨Z2317,Z6624,Z2317,Z2317⟩,⟨Z3235,Z7451,Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5151,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5956,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z6856,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3496,Z7595,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3858,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1155,Z5429,Z1155,Z1155⟩,⟨Z2007,Z6248,Z2007,Z2007⟩,⟨(R u113 Z2930 113),Z7088,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z392,Z4866,Z392,Z392⟩,⟨Z1380,Z5591,Z1380,Z1380⟩,⟨(R Z2210 u35 35),Z6420,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3105,(R Z7328 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z651,Z5057,Z651,Z651⟩,⟨(R u96 Z1546 96),Z5804,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,(R Z6688 u118 118),Z2340,Z2340⟩,⟨Z3326,(R Z7483 u119 119),Z3326,Z3326⟩⟩,⟨⟨Z928,Z5192,Z928,Z928⟩,⟨(R Z1759 u97 97),(R Z6016 u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2480 112),Z6899,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3596,(R Z7626 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3877,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R Z1198 u119 119),Z5462,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u48 Z2050 48),Z6290,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,Z7110,Z2984,Z2984⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4921,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1411,Z5649,Z1411,Z1411⟩,⟨Z2242,Z6465,Z2242,Z2242⟩,⟨Z3147,Z7375,Z3147,Z3147⟩⟩,⟨⟨Z707,Z5077,Z707,Z707⟩,⟨(R u32 Z1581 32),Z5837,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z6738,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,(R Z7508 u119 119),Z3395,Z3395⟩⟩,⟨⟨(R Z1015 u52 52),Z5253,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u99 Z1845 99),Z6056,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2558 113),Z6963,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3660,Z7664,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4750,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1238 96),Z5493,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6332 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z7150,Z3005,Z3005⟩⟩,⟨⟨Z548,Z4981,Z548,Z548⟩,⟨(R u96 Z1457 96),Z5706,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),Z6542,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3184,(R Z7419 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z748,Z5122,Z748,Z748⟩,⟨(R u32 Z1640 32),Z5860,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2406 48),Z6792,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,(R Z7562 u119 119),Z3452,Z3452⟩⟩,⟨⟨Z1070,Z5283,Z1070,Z1070⟩,⟨Z1905,Z6108,Z1905,Z1905⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7012 u119 119),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3716,Z7747,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3827,Z7815,(R (R Z163 u2 2) u3 3)⟩,⟨Z1127,Z5362,Z1127,Z1127⟩,⟨Z1955,Z6160,Z1955,Z1955⟩,⟨(R u51 Z2805 51),Z7072,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z354,Z4828,Z354,Z354⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5564,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2179,(R Z6386 u119 119),Z2179,Z2179⟩,⟨(R Z3051 u115 115),(R Z7302 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u5 Z620 5),Z5036,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨Z1512,Z5760,Z1512,Z1512⟩,⟨Z2327,(R Z6638 u119 119),Z2327,Z2327⟩,⟨(R Z3261 u119 119),(R Z7464 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z894,Z5159,Z894,Z894⟩,⟨(R (R Z1733 u33 33) u50 50),Z5970,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6865 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3510,(R Z7608 u119 119),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3862,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1166,Z5433,Z1166,Z1166⟩,⟨(R u99 Z2021 99),Z6262,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7093,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4878,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1389 89),Z5610,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u99 Z2223 99),(R Z6434 u119 119),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3121,Z7335,Z3121,Z3121⟩⟩,⟨⟨Z660,Z5061,Z660,Z660⟩,⟨(R u96 Z1556 96),Z5810,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,(R Z6696 u119 119),Z2344,Z2344⟩,⟨Z3335,Z7488,Z3335,Z3335⟩⟩,⟨⟨(R Z934 u81 81),Z5209,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1763 u97 97),Z6026,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2484 112),Z6934,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3616,Z7631,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z267,Z3881,Z267,Z267⟩,⟨(R u32 Z1206 32),Z5476,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),Z6298,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,Z7115,Z2989,Z2989⟩⟩,⟨⟨Z519,Z4942,Z519,Z519⟩,⟨(R u32 Z1426 32),Z5661,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),(R Z6477 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3153,Z7401,Z3153,Z3153⟩⟩,⟨⟨Z721,Z5091,Z721,Z721⟩,⟨(R u96 Z1601 96),Z5845,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),(R Z6744 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3417,(R Z7527 u119 119),Z3417,Z3417⟩⟩,⟨⟨(R u116 Z1019 116),Z5260,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6070,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 Z2665 116),Z6968,(R u116 Z2665 116),(R u116 Z2665 116)⟩,⟨Z3668,Z7670,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z300,Z4758,Z300,Z300⟩,⟨(R u96 Z1245 96),Z5503,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2121,Z6340,Z2121,Z2121⟩,⟨Z3009,Z7155,Z3009,Z3009⟩⟩,⟨⟨(R Z559 u67 67),Z4989,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1486,Z5721,Z1486,Z1486⟩,⟨(R u112 Z2287 112),Z6558,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3206 u118 118),Z7424,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z765,Z5133,Z765,Z765⟩,⟨(R u96 Z1645 96),Z5868,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6810,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3458,Z7570,Z3458,Z3458⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5291,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6115,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2725 113),(R Z7031 u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3739,(R (R Z7759 u118 118) u119 119),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35136 ok35136)
