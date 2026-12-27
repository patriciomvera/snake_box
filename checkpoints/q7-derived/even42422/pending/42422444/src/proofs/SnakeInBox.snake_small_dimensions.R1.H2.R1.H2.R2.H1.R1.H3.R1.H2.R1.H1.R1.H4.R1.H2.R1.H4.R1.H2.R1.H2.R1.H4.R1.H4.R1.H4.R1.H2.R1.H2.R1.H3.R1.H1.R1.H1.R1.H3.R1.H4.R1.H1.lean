import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s37026 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3326245) (lf 6051225687487578062860) (lf 1138821)) (node (lf 1417261) (lf 954862087988478004) (lf 9224263840848648126502) (lf 1417261)) (node (lf 7969930299079227113608) (lf 7379481342685233922078) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 747686058359308302) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046280383705464964) (lf 3359055) (lf 1044913185855193102) (lf 7527046280383705464964)) (node (lf 64325524299813) (lf 1135043456478969976) (lf 9224471026222716846154) (lf 64325524299813)) (node (lf 14966972559) (lf 7822320299542938452008) (lf 14966972559) (lf 14966972559)) (node (lf 139654084542638) (lf 90168610930724) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 972878685320454280) (lf 3375485) (lf 13288128562) (lf 972878685320454280)) (node (lf 137451571470490) (lf 6346391613663047041048) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901719) (lf 9150548926545760272430) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 1157536168062566468) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 1080953531236483100) (lf 9002902905366661087258) (lf 1351717)) (node (lf 1548465) (lf 9371864807339775852568) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 9372026965513663807564) (lf 6376087639) (lf 6376087639)) (node (lf 17114816735) (lf 7305604282303086018568) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 1188989886728896521) (lf 3326251) (lf 891789696731332620) (lf 1188989886728896521)) (node (lf 34637770743847) (lf 1135007172595253302) (lf 1107993268392067114) (lf 34637770743847)) (node (lf 981897982156300426) (lf 7527172388865490616350) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 66527500509225) (lf 1098966829294845966) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124972175) (lf 3539291) (lf 9076689875064563744782) (lf 113810124972175)) (node (lf 65425170161715) (lf 6420169578360718196752) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027448465) (lf 9150666016837537234984) (lf 14027448465) (lf 14027448465)) (node (lf 7986913395) (lf 1157560355171254308) (lf 7986913395) (lf 7986913395))) (node (node (lf 120407060603019) (lf 734173610343907344) (lf 137452242026566) (lf 120407060603019)) (node (lf 16980091067) (lf 6641584554839210524696) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 9150485879449511854132) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 1157552661139882058) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8412526040113556504708) (lf 1080953531370700830) (lf 9002758795676143108132) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 8043492070646436053020) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 630578723279699976) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652559497) (lf 3375425) (lf 111060204470286) (lf 900812294652559497)) (node (lf 7583703087) (lf 981894680869027912) (lf 1098986069003108402) (lf 7583703087)) (node (lf 112713566560397) (lf 7379472340983537303592) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 13154656324) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 79724190736521) (lf 3211625) (lf 127553684439066) (lf 79724190736521)) (node (lf 3825639449) (lf 6420241635954756255760) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230532) (lf 9371756731943835041836) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13724936101522781667380) (lf 1157560355305472038) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 121506572230797) (lf 1144003925214478352) (lf 8560027925209495666714) (lf 121506572230797)) (node (lf 4228243487) (lf 7895981166252251250712) (lf 4228243487) (lf 4228243487)) (node (lf 16846151899) (lf 9150485880549023481910) (lf 16846151899) (lf 16846151899)) (node (lf 67627146502203) (lf 6124949611188743929864) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 22542605918217) (lf 1116985077504344104) (lf 7305793448880598712356) (lf 22542605918217)) (node (lf 127008023060679) (lf 7600869292068403839004) (lf 127008023060679) (lf 127008023060679)) (node (lf 729121) (lf 909815644542287880) (lf 729121) (lf 729121)) (node (lf 3293455) (lf 8560181037701221892104) (lf 3293455) (lf 3293455)))) (node (node (node (lf 95117487743115) (lf 3260743) (lf 7305649321597894688782) (lf 95117487743115)) (node (lf 16174686353) (lf 981901277938794580) (lf 1126034055449444402) (lf 16174686353)) (node (lf 12322848423588720623630) (lf 7600869298665473605672) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 138554573095116) (lf 84671052791834) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 14429708441) (lf 3342709) (lf 107763280150566) (lf 14429708441)) (node (lf 1531963) (lf 9372026932528314974224) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 7379508373079091216430) (lf 135804250415303) (lf 135804250415303)) (node (lf 65428660084791) (lf 108860308766770) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 122608365592731) (lf 1116982327987077144) (lf 1044919782924959770) (lf 122608365592731)) (node (lf 516129) (lf 9371756720948718764056) (lf 516129) (lf 516129)) (node (lf 6241820701) (lf 9150666026733141884986) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227422780) (lf 84671522357256) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 128104447402121) (lf 837765199141748782) (lf 91262820892710) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 9372080982320913285148) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 88520081686540) (lf 1712289) (lf 1712289)) (node (lf 3391773) (lf 8559928838321111941132) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 9463472261) (lf 3260711) (lf 8559982881516640485388) (lf 9463472261)) (node (lf 33538124898317) (lf 1116991674574110772) (lf 9224416963235979001894) (lf 33538124898317)) (node (lf 8560262142083443753096) (lf 6862999530218191224862) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 78068681285646) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3490127) (lf 891790796242960398) (lf 1171471)) (node (lf 134702591025317) (lf 5829855753602429288464) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465225) (lf 7600977385056530694184) (lf 5436465225) (lf 5436465225)) (node (lf 1657395039200673840) (lf 882795695575695396) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 50029859676187) (lf 3473789) (lf 16509747250) (lf 50029859676187)) (node (lf 4094124077) (lf 7379409281792660979736) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 9372026949020989390894) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 1157552660737228868) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 160532187643941) (lf 756694358199435294) (lf 9003056027753991962650) (lf 160532187643941)) (node (lf 1515681) (lf 7896161310237346398232) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 9372081009808703979598) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099733975230) (lf 6125057697579801018376) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110510650499205) (lf 3506477) (lf 1107962482066341900) (lf 110510650499205)) (node (lf 11142112670088899641358) (lf 927843788759089210) (lf 1098987168514752554) (lf 11142112670088899641358)) (node (lf 1679437) (lf 9150485867354883948574) (lf 1679437) (lf 1679437)) (node (lf 1621361843598065704) (lf 10805788698) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198697611) (lf 3440993) (lf 9224281842053018107918) (lf 113811198697611)) (node (lf 12416639143) (lf 6346391609265000529936) (lf 12416639143) (lf 12416639143)) (node (lf 16174948553) (lf 9372062974519473537064) (lf 16174948553) (lf 16174948553)) (node (lf 7986896947) (lf 141298384584742) (lf 7986896947) (lf 7986896947))) (node (node (lf 120409073901723) (lf 810737552788455440) (lf 137452510462026) (lf 120409073901723)) (node (lf 12684992669) (lf 7527028270378879615000) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978123) (lf 8043699249423435006004) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827377979499) (lf 1157560357721391178) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 161631296618535) (lf 774711505823563816) (lf 882795691481841700) (lf 161631296618535)) (node (lf 1026937276964864197) (lf 7379454319987958022172) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9371950412022486253726) (lf 738665108095639560) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3482023) (lf 891787497708011528) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10403045515) (lf 3506497) (lf 137448483930126) (lf 10403045515)) (node (lf 3288670225) (lf 1144024267454660680) (lf 1044943972181000242) (lf 3288670225)) (node (lf 14027432133) (lf 7895981175048344272936) (lf 14027432133) (lf 14027432133)) (node (lf 8255266891) (lf 15570575464) (lf 8255266891) (lf 8255266891))) (node (node (lf 114908697059465) (lf 3285391) (lf 91270471270436) (lf 114908697059465)) (node (lf 8120639513) (lf 7379481334988652527632) (lf 8120639513) (lf 8120639513)) (node (lf 16443482325) (lf 7600959372857044434988) (lf 16443482325) (lf 16443482325)) (node (lf 136905641074869) (lf 141300398063658) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 990895282853224602) (lf 774708756306296856) (lf 747682203357724698) (lf 990895282853224602)) (node (lf 12819325103) (lf 6715398552731947221016) (lf 12819325103) (lf 12819325103)) (node (lf 16846119115) (lf 9372026953419035902006) (lf 16846119115) (lf 16846119115)) (node (lf 140204713140443) (lf 78074452492296) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 26940786647049) (lf 810742501865848876) (lf 7453376408669798318116) (lf 26940786647049)) (node (lf 126458200129735) (lf 8043618171436002656284) (lf 126458200129735) (lf 126458200129735)) (node (lf 1827033) (lf 1098966828892192776) (lf 1827033) (lf 1827033)) (node (lf 3457297) (lf 9224281838754483224584) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112711552835723) (lf 3457353) (lf 747675606287958030) (lf 112711552835723)) (node (lf 63225878454323) (lf 1144030864524427348) (lf 9224281871739832057924) (lf 63225878454323)) (node (lf 114912858300559) (lf 7379517376979811090472) (lf 114912858300559) (lf 114912858300559)) (node (lf 138553767592108) (lf 891797397272313882) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 14362591384) (lf 3277175) (lf 134151559610406) (lf 14362591384)) (node (lf 67624193450027) (lf 6198808653873847435288) (lf 67624193450027) (lf 67624193450027)) (node (lf 16577716439) (lf 9371756733043346669614) (lf 16577716439) (lf 16577716439)) (node (lf 13798705064518622036022) (lf 141300800766002) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 8191210140627843104910) (lf 756694358065217564) (lf 882790193923768346) (lf 8191210140627843104910)) (node (lf 466993) (lf 7822239225953552613400) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 7600977402648716738632) (lf 14832853205) (lf 14832853205)) (node (lf 16980599005) (lf 9127215112) (lf 16980599005) (lf 16980599005))) (node (node (lf 128104984289417) (lf 954858789453594670) (lf 1044926379994726438) (lf 128104984289417)) (node (lf 128106595147973) (lf 7600815249972386922526) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892581) (lf 1157532865769537548) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 84671790792716) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 13221601413) (lf 3408169) (lf 747674507313201164) (lf 13221601413)) (node (lf 11068316686594672459788) (lf 900819991971561526) (lf 111055640870954) (lf 11068316686594672459788)) (node (lf 58829979639883) (lf 7896017198347805163550) (lf 58829979639883) (lf 58829979639883)) (node (lf 1892519) (lf 882794047180668942) (lf 1892519) (lf 1892519))) (node (node (lf 43433863667727) (lf 3490133) (lf 1107963581577969678) (lf 43433863667727)) (node (lf 134153036562613) (lf 6641512492847125954576) (lf 134153036562613) (lf 134153036562613)) (node (lf 7583965261) (lf 9371864816135868874792) (lf 7583965261) (lf 7583965261)) (node (lf 1974505) (lf 1157533966891794468) (lf 1974505) (lf 1974505))) (node (node (lf 3959676955) (lf 3383707) (lf 127556503011396) (lf 3959676955)) (node (lf 4094074909) (lf 7895918115857467949080) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 9371765743541136310324) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456473) (lf 1157562556342026308) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125905692598437) (lf 819744752982736926) (lf 9224470999834437779482) (lf 125905692598437)) (node (lf 2105505) (lf 9372080980121890029592) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 9372026973210245202010) (lf 6375989279) (lf 6375989279)) (node (lf 1056889) (lf 7305649318299359805448) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92919001391241) (lf 3277107) (lf 9003056020057410568204) (lf 92919001391241)) (node (lf 12819226791) (lf 1080966176089964602) (lf 1107996566926999594) (lf 12819226791)) (node (lf 12249052440094493458500) (lf 8043735266125826129950) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 128108608430249) (lf 17248321572) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927837190414786698) (lf 3539297) (lf 9224480000436622770190) (lf 927837190414786698)) (node (lf 16577388711) (lf 7379409277394614468624) (lf 16577388711) (lf 16577388711)) (node (lf 14698602709) (lf 7527055302971760164908) (lf 14698602709) (lf 14698602709)) (node (lf 64329148440629) (lf 141298384650278) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 981886983818403978) (lf 918823943845543952) (lf 135256305746036) (lf 981886983818403978)) (node (lf 1564735) (lf 9371702677753190219800) (lf 1564735) (lf 1564735)) (node (lf 12765696389844770185290) (lf 8855392017465150701620) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 68727732068411) (lf 1108013059601661985) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 127005875314855) (lf 837761900606865448) (lf 1125990074983727140) (lf 127005875314855)) (node (lf 1026937276964839556) (lf 7527046286976412385308) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1056863) (lf 1157516372826439688) (lf 1056863) (lf 1056863)) (node (lf 3178761) (lf 882780298319118344) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155085) (lf 3195205) (lf 7305604285601620901902) (lf 1155085)) (node (lf 11879702697) (lf 1135019267223158860) (lf 1044946171204288562) (lf 11879702697)) (node (lf 14832738445) (lf 7600842277067709333544) (lf 14832738445) (lf 14832738445)) (node (lf 16175112397) (lf 16375619700) (lf 16175112397) (lf 16175112397))) (node (node (lf 6493974569610265067656) (lf 3457393) (lf 108862657576996) (lf 6493974569610265067656)) (node (lf 16711622839) (lf 9371765723749927010320) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 7822338316140471222316) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135043461982617780) (lf 127554154201130) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 34636696870927) (lf 837759151089598488) (lf 8560036932408750424090) (lf 34636696870927)) (node (lf 12819292319) (lf 7600842268271616311320) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 9150485882748046737466) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139654890217690) (lf 639585916695986184) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 89464347826477860678582280) (lf 918828892922937388) (lf 9224263839749136498724) (lf 89464347826477860678582280)) (node (lf 48933166964805) (lf 7822320292945868685340) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810649) (lf 639588115115261964) (lf 1810649) (lf 1810649)) (node (lf 3424531) (lf 9076897037348888281096) (lf 3424531) (lf 3424531)))) (node (node (node (lf 112710479126669) (lf 3195211) (lf 8560036925811680657422) (lf 112710479126669)) (node (lf 7717969971) (lf 1144031964036055126) (lf 9224480030123436720196) (lf 7717969971)) (node (lf 13893198023) (lf 9150404808059149271080) (lf 13893198023) (lf 13893198023)) (node (lf 17114734799) (lf 1157562553523453978) (lf 17114734799) (lf 17114734799))) (node (node (lf 1253401) (lf 3424633) (lf 13153894442) (lf 1253401)) (node (lf 67623924949019) (lf 6862891440528599253016) (lf 67623924949019) (lf 67623924949019)) (node (lf 2023639) (lf 9297996778346138517550) (lf 2023639) (lf 2023639)) (node (lf 136905775440087) (lf 141303619682354) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 270361) (lf 819744752848519196) (lf 1098962979258777626) (lf 270361)) (node (lf 1056817) (lf 7896044216647034552344) (lf 1056817) (lf 1056817)) (node (lf 14832804045) (lf 9371900862525073948744) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 127552476479496) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8560118005452542083208) (lf 1116988376039227438) (lf 909818389160411174) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 6862963501421172195358) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908965) (lf 1044912086343491596) (lf 1908965) (lf 1908965)) (node (lf 3473695) (lf 9395650572) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 22541666230281) (lf 3162411) (lf 891789696731267084) (lf 22541666230281)) (node (lf 11611185293) (lf 963870386754863158) (lf 137447141163050) (lf 11611185293)) (node (lf 120410416455883) (lf 7527109338470707314718) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 909805198712061966) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 3473751) (lf 9224254820455253835790) (lf 87420906365067)) (node (lf 1499191) (lf 8043465042451602014224) (lf 1499191) (lf 1499191)) (node (lf 7583965201) (lf 8043735271623384268840) (lf 7583965201) (lf 7583965201)) (node (lf 16174948529) (lf 1044925284308811812) (lf 16174948529) (lf 16174948529))) (node (node (lf 87421711769739) (lf 3506559) (lf 111063962566726) (lf 87421711769739)) (node (lf 8389107741) (lf 9297870665461944008728) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 7527172400960118521908) (lf 14564368585) (lf 14564368585)) (node (lf 136905641238713) (lf 1157552660871446598) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6641602578041397330052) (lf 927831144039825438) (lf 7231871364596804927524) (lf 6641602578041397330052)) (node (lf 1459212463857270853) (lf 6862900449926877265948) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 9372081032898448162936) (lf 17114587355) (lf 17114587355)) (node (lf 2105593) (lf 9224110701968642834440) (lf 2105593) (lf 2105593)))) (node (node (node (lf 756688309946753156) (lf 3506485) (lf 9529802766) (lf 756688309946753156)) (node (lf 1450033) (lf 918844286085726280) (lf 1126035154961088554) (lf 1450033)) (node (lf 14027432139) (lf 9298140884738121613342) (lf 14027432139) (lf 14027432139)) (node (lf 132506789159081) (lf 1318954) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907356971112272592904) (lf 3260771) (lf 10335174682) (lf 82209907356971112272592904)) (node (lf 3825655849) (lf 6346436645261274316816) (lf 3825655849) (lf 3825655849)) (node (lf 1786070) (lf 7379508371979579588652) (lf 1786070) (lf 1786070)) (node (lf 68727329169461) (lf 909818394999078950) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020239958042) (lf 981874338628845584) (lf 738675004102967322) (lf 10478164998020239958042)) (node (lf 8523341883) (lf 7379472332187444281368) (lf 8523341883) (lf 8523341883)) (node (lf 16846135515) (lf 9372080995515052818484) (lf 16846135515) (lf 16846135515)) (node (lf 69827243696187) (lf 1157562559563251828) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 1035927981531652258) (lf 954855490918711336) (lf 1044925280483164196) (lf 1035927981531652258)) (node (lf 179225630408775) (lf 7600842270470639566876) (lf 179225630408775) (lf 179225630408775)) (node (lf 1056861) (lf 882794046778015752) (lf 1056861) (lf 1056861)) (node (lf 3293453) (lf 1098953083654127624) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42334217805837) (lf 3342661) (lf 9224065669270903930894) (lf 42334217805837)) (node (lf 11879686289) (lf 1080977171206242382) (lf 1099005860212703282) (lf 11879686289)) (node (lf 44535523106831) (lf 9150368779262130241576) (lf 44535523106831) (lf 44535523106831)) (node (lf 16174915757) (lf 738675003700289562) (lf 16174915757) (lf 16174915757))) (node (node (lf 7674638256168252833928) (lf 3178869) (lf 135250937036836) (lf 7674638256168252833928)) (node (lf 12416524441) (lf 7822320286348798918672) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822150) (lf 8043735273822407524396) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827109511255) (lf 141304022384682) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10671579279) (lf 954852741401444376) (lf 84665751126042) (lf 10671579279)) (node (lf 17114325151) (lf 7379508360984463310872) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 9371864826031473524794) (lf 8389369947) (lf 8389369947)) (node (lf 139654822838458) (lf 7453124191697502322696) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 92919941079177) (lf 1116987276527599660) (lf 9076843009546522525732) (lf 92919941079177)) (node (lf 48933166964745) (lf 9150566931048665137180) (lf 48933166964745) (lf 48933166964745)) (node (lf 1777873) (lf 17248124940) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 639588115719241740) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112711552835717) (lf 3391821) (lf 78068681359374) (lf 112711552835717)) (node (lf 33538661834789) (lf 1144034163059310682) (lf 9076897071433748742214) (lf 33538661834789)) (node (lf 13893197967) (lf 9150422822457658785832) (lf 13893197967) (lf 13893197967)) (node (lf 17114456239) (lf 90170758348836) (lf 17114456239) (lf 17114456239))) (node (node (lf 10330573028833030774792) (lf 3187075) (lf 16375513130) (lf 10330573028833030774792)) (node (lf 138001528610971) (lf 7895909108658213191704) (lf 138001528610971) (lf 138001528610971)) (node (lf 16577650887) (lf 7822320302841473335342) (lf 16577650887) (lf 16577650887)) (node (lf 1144050661371723990) (lf 891820483057057825) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1319065) (lf 927831143905607708) (lf 9002893898167406329882) (lf 1319065)) (node (lf 1564849) (lf 9298059816646293913624) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 9298276015816687157320) (lf 14832738461) (lf 14832738461)) (node (lf 14093889002893577273406) (lf 6051225685288554807304) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 58827026571307) (lf 837768497676632116) (lf 1125991174495420454) (lf 58827026571307)) (node (lf 128106595131529) (lf 7822194193255813709854) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007269) (lf 17248141326) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 127552744914956) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1335429) (lf 3162407) (lf 6125012663782550487052) (lf 1335429)) (node (lf 26941055131685) (lf 963869287243235380) (lf 9002920926362240368678) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 7527055295275178770462) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 1157516373229092878) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582794) (lf 3408207) (lf 1098956382188945422) (lf 7527046286980976582794)) (node (lf 11363464596172608782372) (lf 1144050655733727352) (lf 9224480033421971603530) (lf 11363464596172608782372)) (node (lf 8191291231262545068174) (lf 8043681228427855724584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139653413453998) (lf 141298250432548) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 1269787) (lf 3391869) (lf 13556596786) (lf 1269787)) (node (lf 137451705688218) (lf 6420178589958019465240) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973401625) (lf 9371909855430677545006) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393833) (lf 1044942872669356065) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29140078370853) (lf 1116982328255512604) (lf 9076689881661633511450) (lf 29140078370853)) (node (lf 1548449) (lf 7822347312344609701912) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 9372062994310682837068) (lf 6376087631) (lf 6376087631)) (node (lf 17114816703) (lf 8559982879317617229832) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1188989886728962057) (lf 3375405) (lf 909804095509250060) (lf 1188989886728962057)) (node (lf 25841409253391) (lf 1144014371850010678) (lf 1126007667169984554) (lf 25841409253391)) (node (lf 113263389532298) (lf 7600959365160463040542) (lf 113263389532298) (lf 113263389532298)) (node (lf 1621361844068098120) (lf 1107974028549603342) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113811198713999) (lf 3318163) (lf 8560199055398266290190) (lf 113811198713999)) (node (lf 65424633258023) (lf 7379400270195359711248) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 9298239969427482083368) (lf 14027432137) (lf 14027432137)) (node (lf 8255348851) (lf 1125990074983677985) (lf 8255348851) (lf 8255348851))) (node (node (lf 120409073885339) (lf 756694357259911184) (lf 127556905664586) (lf 120409073885339)) (node (lf 12685058221) (lf 6715371531134182948888) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 9371846808334429126708) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302006923448) (lf 1098989367538040865) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1368103) (lf 1116982328389730334) (lf 9076545771971115532324) (lf 1368103)) (node (lf 112713432342661) (lf 8855148809891132719132) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587343) (lf 725157614459142152) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 9224119709167897591816) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 3408193) (lf 127552879132686) (lf 9597722763)) (node (lf 3288703017) (lf 1080973872671359048) (lf 1107993268392067122) (lf 3288703017)) (node (lf 14832738507) (lf 7527046293573482151976) (lf 14832738507) (lf 14832738507)) (node (lf 9150634525732254580904) (lf 13288128545) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 97316511015053) (lf 3260777) (lf 134150754304026) (lf 97316511015053)) (node (lf 8120639541) (lf 7379472327789397770256) (lf 8120639541) (lf 8120639541)) (node (lf 14564368581) (lf 7527109346167288709164) (lf 14564368581) (lf 14564368581)) (node (lf 139104933028053) (lf 1157562554328760358) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121508719730843) (lf 734172511369134104) (lf 9002749782979330211866) (lf 121508719730843)) (node (lf 8523341871) (lf 8043555118842196099096) (lf 8523341871) (lf 8523341871)) (node (lf 14967070875) (lf 9371846809433940754486) (lf 14967070875) (lf 14967070875)) (node (lf 114248139091603013227069498) (lf 630578717978099720) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 57727112241189) (lf 1134999476013858856) (lf 7453367401470543560740) (lf 57727112241189)) (node (lf 1035945575865450695) (lf 7822230220953321111580) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 663585) (lf 1044909887320236040) (lf 663585) (lf 663585)) (node (lf 3375377) (lf 9076689871766028861448) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112709673787531) (lf 3293511) (lf 7453223274187839537166) (lf 112709673787531)) (node (lf 32439284441139) (lf 1080980469741125716) (lf 1126035154961088562) (lf 32439284441139)) (node (lf 12322848423588720590862) (lf 7822230227550390878248) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 138554573095084) (lf 141297579343898) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14429905049) (lf 3162487) (lf 108862791794726) (lf 14429905049)) (node (lf 67624059232299) (lf 9372062961325334003728) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384967) (lf 7527082325669036064814) (lf 14564384967) (lf 14564384967)) (node (lf 69826975031351) (lf 111055640870945) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12819095695) (lf 1134996726496591896) (lf 1098962979258712090) (lf 12819095695)) (node (lf 1056831) (lf 7379517368183718068248) (lf 1056831) (lf 1056831)) (node (lf 8389369933) (lf 9372026955618059157562) (lf 8389369933) (lf 8389369933)) (node (lf 14020102025498824769596) (lf 90169080578056) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 97318121808009) (lf 900815593925050414) (lf 882796790993469478) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 6420223629252828135454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 76974471397388) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440925) (lf 9002650696090946486284) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 11074084997) (lf 3309863) (lf 9224065668171392303116) (lf 11074084997)) (node (lf 26941055082509) (lf 1135006073083625524) (lf 9224480013630762303526) (lf 26941055082509)) (node (lf 1663051) (lf 7379508364282998194206) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 88520215904270) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3539279) (lf 909805195020877838) (lf 25840603766799)) (node (lf 134702859460773) (lf 6198790635077291409424) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965263) (lf 7822338313941447966760) (lf 7583965263) (lf 7583965263)) (node (lf 1657395039200477232) (lf 1157532867380150308) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 3959660571) (lf 3506557) (lf 16778215474) (lf 3959660571)) (node (lf 4094124061) (lf 7526983234382605828120) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 9372062977818008420398) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 1157559257807093828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 160532187676709) (lf 774708756708950046) (lf 9076843004048964386842) (lf 160532187676709)) (node (lf 2105529) (lf 9371900836136794882072) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 9372081013107238862932) (lf 8523604055) (lf 8523604055)) (node (lf 2105473) (lf 738665108498317320) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001325701) (lf 3359023) (lf 1125976880844259340) (lf 92919001325701)) (node (lf 97318524477583) (lf 954865386523361338) (lf 1126008766681628714) (lf 97318524477583)) (node (lf 44535388921925) (lf 9298059819944828796958) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 17248239642) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113811198828687) (lf 3473761) (lf 9003056021156922195982) (lf 113811198828687)) (node (lf 16577405111) (lf 6420178585559972954128) (lf 16577405111) (lf 16577405111)) (node (lf 14027399313) (lf 9372080988917983051816) (lf 14027399313) (lf 14027399313)) (node (lf 8255332403) (lf 91262820859937) (lf 8255332403) (lf 8255332403))) (node (node (lf 837756402579759242) (lf 819744752043212816) (lf 134155988795496) (lf 837756402579759242)) (node (lf 16980091053) (lf 7600815246673852039192) (lf 16980091053) (lf 16980091053)) (node (lf 51133398212635) (lf 9371864822732938641460) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827377979483) (lf 1157562556744679498) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 161631833489447) (lf 783718705078321192) (lf 891802890870800420) (lf 161631833489447)) (node (lf 954875284611965060) (lf 6420241642551826022428) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778333) (lf 738678858701897736) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 909801896485928968) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 3522881) (lf 6051225688587089690638) (lf 13624270987)) (node (lf 7583703081) (lf 981896879892283468) (lf 1098987168514752562) (lf 7583703081)) (node (lf 114912724033677) (lf 6715398561528040243240) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255266859) (lf 17248878696) (lf 8255266859) (lf 8255266859))) (node (node (lf 114910844559503) (lf 3375473) (lf 11006197796) (lf 114910844559503)) (node (lf 12416639157) (lf 7600842263873569800208) (lf 12416639157) (lf 12416639157)) (node (lf 16443416773) (lf 7822320301741961707564) (lf 16443416773) (lf 16443416773)) (node (lf 139104664330421) (lf 108862456250410) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414157133615939724) (lf 783715955561054232) (lf 747682203894595610) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 6862972505321892069400) (lf 12819325087) (lf 12819325087)) (node (lf 14698504347) (lf 9372062982216054931510) (lf 14698504347) (lf 14698504347)) (node (lf 140204713140411) (lf 5682236760618164142088) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 31338833158153) (lf 819749701120606252) (lf 8560181053094384680996) (lf 31338833158153)) (node (lf 126458200178887) (lf 9150422815860589019164) (lf 126458200178887) (lf 126458200178887)) (node (lf 1827025) (lf 1157559253780561928) (lf 1827025) (lf 1827025)) (node (lf 3490065) (lf 9003056017858387312648) (lf 3490065) (lf 3490065)))) (node (node (node (lf 86321394720901) (lf 3490121) (lf 747675606824828942) (lf 86321394720901)) (node (lf 7717953587) (lf 1080981569252753494) (lf 9076843027138708570180) (lf 7717953587)) (node (lf 14027448519) (lf 7527091329569755938856) (lf 14027448519) (lf 14027448519)) (node (lf 17114734823) (lf 909811792090505242) (lf 17114734823) (lf 17114734823))) (node (node (lf 117659959279768) (lf 3309943) (lf 135251071254566) (lf 117659959279768)) (node (lf 67624193450011) (lf 6346382606463792283672) (lf 67624193450011) (lf 67624193450011)) (node (lf 1827031) (lf 7896026214343152943150) (lf 1827031) (lf 1827031)) (node (lf 13798732086116386258998) (lf 127554154201138) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1318945) (lf 774708756574732316) (lf 891797393312727066) (lf 1318945)) (node (lf 466977) (lf 9371765728147973521432) (lf 466977) (lf 466977)) (node (lf 14832853197) (lf 7822338331533634011208) (lf 14832853197) (lf 14832853197)) (node (lf 16980598973) (lf 107761266884616) (lf 16980598973) (lf 16980598973))) (node (node (lf 6789194545579406164104) (lf 963865988708352046) (lf 1125991174495354918) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 7895963155152276619294) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876131) (lf 891789696731193356) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 90169349013516) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13221798021) (lf 3424553) (lf 7305658327697637818380) (lf 13221798021)) (node (lf 11879686309) (lf 918834390481076278) (lf 127550328553514) (lf 11879686309)) (node (lf 1486246156383649867) (lf 8043591150937750011934) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16577781959) (lf 1157533965415399438) (lf 16577781959) (lf 16577781959))) (node (node (lf 1216014782356914191) (lf 3539285) (lf 1125977980355887118) (lf 1216014782356914191)) (node (lf 134152768102564) (lf 6862873421732043227152) (lf 134152768102564) (lf 134152768102564)) (node (lf 5436448785) (lf 7896134297435675148328) (lf 5436448785) (lf 5436448785)) (node (lf 1974481) (lf 909817295487451172) (lf 1974481) (lf 1974481))) (node (node (lf 6107160603) (lf 3408255) (lf 134153572876356) (lf 6107160603)) (node (lf 8389107765) (lf 8043492068447412797464) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 7379535397975390371892) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456441) (lf 909835981346619425) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99517145063557) (lf 837759151492251678) (lf 9224480007033692536858) (lf 99517145063557)) (node (lf 9445588753034933305504) (lf 6198817663272125448220) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 9298276037806919712880) (lf 8523603999) (lf 8523603999)) (node (lf 1056881) (lf 7453223270889304653832) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110511187435657) (lf 3309875) (lf 84671925010446) (lf 110511187435657)) (node (lf 11745419407) (lf 1116994973108994106) (lf 1126010965704917034) (lf 11745419407)) (node (lf 12249052440094493458444) (lf 8043744273325080887326) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835899561) (lf 11141390374) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927837191354310794) (lf 3162467) (lf 90170288537626) (lf 927837191354310794)) (node (lf 1107989974287311014) (lf 7526983229984559317008) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14631485652) (lf 7600842279266732589100) (lf 14631485652) (lf 14631485652)) (node (lf 68727597867093) (lf 882796790993436705) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 981886983952621706) (lf 927831143100301328) (lf 137455329034356) (lf 981886983952621706)) (node (lf 4228341815) (lf 6420241640352802766872) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185242) (lf 9298113875234985246772) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727732002875) (lf 1157560359734657128) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 8486322024707362447522) (lf 900812295390167080) (lf 882795691481907236) (lf 8486322024707362447522)) (node (lf 1630279) (lf 7822194192156302082076) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 88519813185544) (lf 778273) (lf 778273)) (node (lf 3211529) (lf 891787497708077064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 24740957921293) (lf 3227973) (lf 7453178238191565750286) (lf 24740957921293)) (node (lf 11879702673) (lf 1144026466477916236) (lf 1098989367538040882) (lf 11879702673)) (node (lf 8117504253868195217548) (lf 7822203205952626606120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175112365) (lf 17248977012) (lf 16175112365) (lf 16175112365))) (node (node (lf 7674566190327676371080) (lf 3482023) (lf 111061680865316) (lf 7674566190327676371080)) (node (lf 12416622761) (lf 9150422809263519252496) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822150) (lf 8043699245025388494892) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1117027413064843444) (lf 141302814277674) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10551960982613844549658) (lf 900809545872900120) (lf 9002758790178584969242) (lf 10551960982613844549658)) (node (lf 17114325175) (lf 7822203197156533583896) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 9298059835337991585850) (lf 1810525) (lf 1810525)) (node (lf 139654890217658) (lf 639585917232857096) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 89464347826477860678565896) (lf 927836092177694764) (lf 8560199067492894195748) (lf 89464347826477860678565896)) (node (lf 57729259987013) (lf 8043699236229295472668) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 725157614727577612) (lf 1810641) (lf 1810641)) (node (lf 3522835) (lf 78074720927756) (lf 3522835) (lf 3522835)))) (node (node (node (lf 112711552868493) (lf 3244363) (lf 9002758783581515202574) (lf 112711552868493)) (node (lf 7718002739) (lf 1080983768276009050) (lf 9002920943954426413126) (lf 7718002739)) (node (lf 113813078204559) (lf 9371765736944066543656) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114734767) (lf 747687700647411745) (lf 17114734767) (lf 17114734767))) (node (node (lf 48932092846089) (lf 3449251) (lf 13288128554) (lf 48932092846089)) (node (lf 67623924883483) (lf 7379400274593406222360) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804653068487) (lf 9371783754641110941742) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440055) (lf 141303753916466) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 270353) (lf 837759151358033948) (lf 1107970178647736346) (lf 270353)) (node (lf 96718788214909369626001440) (lf 7527172385566955733016) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 9150566955237920948296) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 134149546344456) (lf 2089087) (lf 2089087))) (node (node (lf 8560118009301034123400) (lf 1135002774548742190) (lf 1044926379994791974) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 7379472335485979164702) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 1157552656979132428) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 107761535320076) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 40133852274697) (lf 3195179) (lf 909804095509184524) (lf 40133852274697)) (node (lf 12684992653) (lf 981884785264377910) (lf 909834881834975274) (lf 12684992653)) (node (lf 113813212455051) (lf 7822257243650597011486) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 1044913185855119374) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96216999387275) (lf 3359067) (lf 7453376396575170412558) (lf 96216999387275)) (node (lf 31339772796967) (lf 9297843639466133225488) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448525) (lf 9371900844932887904296) (lf 14027448525) (lf 14027448525)) (node (lf 16175145169) (lf 1157552658589745188) (lf 16175145169) (lf 16175145169))) (node (node (lf 102815008792731) (lf 3539327) (lf 127556637229126) (lf 102815008792731)) (node (lf 12685107381) (lf 9371657641756916432920) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 7600959377255090946100) (lf 16711885013) (lf 16711885013)) (node (lf 136905641107641) (lf 1157559257941311558) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8412526040113757855906) (lf 954852741804097566) (lf 7305658340891777351716) (lf 8412526040113757855906)) (node (lf 178125984563269) (lf 7379409283991684235292) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070879) (lf 88520082333708) (lf 14967070879) (lf 14967070879)) (node (lf 2105585) (lf 747672308289945608) (lf 2105585) (lf 2105585)))) (node (node (node (lf 900803498022609028) (lf 3359031) (lf 9529868302) (lf 900803498022609028)) (node (lf 3288719405) (lf 927851485340483656) (lf 891820483057057842) (lf 3288719405)) (node (lf 114912724082829) (lf 9371927861033094037534) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 2105386) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849072140) (lf 3309923) (lf 107762474844186) (lf 82209907429036952849072140)) (node (lf 3825655833) (lf 6420223621556246741008) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 7527082324569524437036) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681428) (lf 1044926379994693665) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 85837127663781805736280076) (lf 1080953530431176720) (lf 738675004639838234) (lf 85837127663781805736280076)) (node (lf 4228309039) (lf 7527046284777389129752) (lf 4228309039) (lf 4228309039)) (node (lf 14832853147) (lf 8855274924974350483510) (lf 14832853147) (lf 14832853147)) (node (lf 69827243630651) (lf 1157562559697469558) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1384489) (lf 963862690173468712) (lf 1098968476816916516) (lf 1384489)) (node (lf 179226167279687) (lf 9371729701549977747484) (lf 179226167279687) (lf 179226167279687)) (node (lf 761889) (lf 1157532865501102088) (lf 761889) (lf 761889)) (node (lf 3326221) (lf 1107960283043086344) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1207006484530069517) (lf 3162439) (lf 6125057700878335901710) (lf 1207006484530069517)) (node (lf 16174686381) (lf 1117005968225271886) (lf 1108013059601662002) (lf 16174686381)) (node (lf 52232104534087) (lf 9371729708147047514152) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980418765) (lf 738678859909857306) (lf 16980418765) (lf 16980418765))) (node (node (lf 417819) (lf 3195253) (lf 137449960325156) (lf 417819)) (node (lf 16711622825) (lf 8043681215233716191248) (lf 16711622825) (lf 16711622825)) (node (lf 14564384967) (lf 9371900847131911159852) (lf 14564384967) (lf 14564384967)) (node (lf 69827109511223) (lf 107762944606258) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12819095707) (lf 963859940656201752) (lf 882790193923702810) (lf 12819095707)) (node (lf 516157) (lf 7527082313574408159256) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 9150566947541339553850) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 8559928836122088685576) (lf 2072701) (lf 2072701))) (node (node (lf 128104447402149) (lf 1135001675037114412) (lf 9224416962136467374116) (lf 128104447402149)) (node (lf 57729259986953) (lf 9298140883638609985564) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105561) (lf 693631310643806220) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 639588116256112652) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552966797) (lf 3440973) (lf 882783596853936142) (lf 112711552966797)) (node (lf 64325524299827) (lf 1117024659922944112) (lf 9224471024023693590598) (lf 64325524299827)) (node (lf 14966972615) (lf 9371783751342576058408) (lf 14966972615) (lf 14966972615)) (node (lf 139654084739278) (lf 141298250367012) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 12416393353) (lf 3219847) (lf 16509747242) (lf 12416393353)) (node (lf 104466222637210) (lf 8043483061248158040088) (lf 104466222637210) (lf 104466222637210)) (node (lf 1777753) (lf 8855337970971087274030) (lf 1777753) (lf 1777753)) (node (lf 1144050661371723958) (lf 891820489163980868) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1319057) (lf 954852741669879836) (lf 9076680874462378754074) (lf 1319057)) (node (lf 1564833) (lf 9371846792941266337816) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 9372062992111659581512) (lf 16980353181) (lf 16980353181)) (node (lf 14093889002893308837950) (lf 6125012661583527231496) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1342130966160048171) (lf 900818892459933748) (lf 7305793449980110340134) (lf 1342130966160048171)) (node (lf 128107132035209) (lf 7895981169550786134046) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876165) (lf 693632416597884942) (lf 1876165) (lf 1876165)) (node (lf 3227941) (lf 134149814779916) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1335435) (lf 3211559) (lf 693631311784656908) (lf 1335435)) (node (lf 33538124898341) (lf 981883685752750132) (lf 9224281855247157641254) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 7822203200455068467230) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908967) (lf 88520215838734) (lf 1908967) (lf 1908967))) (node (node (lf 7527046286980775231620) (lf 3440975) (lf 1125977980355821582) (lf 7527046286980775231620)) (node (lf 11363716799950966136882) (lf 1144052854756982908) (lf 9224480056511715786868) (lf 11363716799950966136882)) (node (lf 1712209) (lf 9150485872852442087464) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 882795691481792545) (lf 1974385) (lf 1974385))) (node (node (lf 2080612379) (lf 3416479) (lf 15570108466) (lf 2080612379)) (node (lf 1548349) (lf 6641539518842936737816) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 9371927869829187059758) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 1044942876494856260) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1315079681447624741) (lf 1134996726765027356) (lf 9224263834251578359834) (lf 1315079681447624741)) (node (lf 2105533) (lf 7896134288639582126104) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 9372081008709192351820) (lf 8523604059) (lf 8523604059)) (node (lf 17114783967) (lf 9076491713382424199176) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 84122371432581) (lf 3391789) (lf 1044912086343630860) (lf 84122371432581)) (node (lf 34637770711055) (lf 900822190994817082) (lf 909835981346619434) (lf 34637770711055)) (node (lf 119860459298954) (lf 7822320294045380313118) (lf 119860459298954) (lf 119860459298954)) (node (lf 1621361844068098088) (lf 1157560353694859278) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 96217938911371) (lf 3375457) (lf 9002920913168100835342) (lf 96217938911371)) (node (lf 65425170161703) (lf 7600761199080276983824) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948557) (lf 9372026945722454507560) (lf 16174948557) (lf 16174948557)) (node (lf 7852679219) (lf 1157562554194542628) (lf 7852679219) (lf 7852679219))) (node (node (lf 102815008776331) (lf 774708755769425936) (lf 134153975529546) (lf 102815008776331)) (node (lf 12685058205) (lf 6862945483724127797272) (lf 12685058205) (lf 12685058205)) (node (lf 9150562459341049888920) (lf 7600977391653600460852) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854496202495295672) (lf 1098989370558283850) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 30239724216359) (lf 1134996726899245086) (lf 9224119724561060380708) (lf 30239724216359)) (node (lf 125908377215173) (lf 9150296715071022415900) (lf 125908377215173) (lf 125908377215173)) (node (lf 14966972575) (lf 10805641224) (lf 14966972575) (lf 14966972575)) (node (lf 3416479) (lf 74770146476040) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10403029131) (lf 3440961) (lf 134149948997646) (lf 10403029131)) (node (lf 3288702993) (lf 1117002669690388552) (lf 1126007667169984562) (lf 3288702993)) (node (lf 121509793849485) (lf 7600833269868454576168) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579047833768) (lf 13288874054) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114908697059469) (lf 3309929) (lf 135250265948186) (lf 114908697059469)) (node (lf 3825541145) (lf 7527046280379342618640) (lf 3825541145) (lf 3825541145)) (node (lf 16443449557) (lf 7822257251347178405932) (lf 16443449557) (lf 16443449557)) (node (lf 139104933028021) (lf 10804936746) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 846764701413228684) (lf 734173610880778264) (lf 9076536759274302636058) (lf 846764701413228684)) (node (lf 8523341855) (lf 9371720692151699734552) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 9371900852629469298742) (lf 122610245001371) (lf 122610245001371)) (node (lf 114248065300118170422165562) (lf 7305541231908302716936) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 26940786663433) (lf 1144006675268616232) (lf 8560172045895129923620) (lf 26940786663433)) (node (lf 117661570236615) (lf 9371756723147742019612) (lf 117661570236615) (lf 117661570236615)) (node (lf 106390194915959185433296928) (lf 1044923633363648520) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408145) (lf 8560199052099731406856) (lf 3408145) (lf 3408145)))) (node (node (node (lf 95118293049483) (lf 3342663) (lf 8560027918612425900046) (lf 95118293049483)) (node (lf 3691421747) (lf 1117009266760155220) (lf 8560181070686570725444) (lf 3691421747)) (node (lf 114912858300615) (lf 7896017203845363302440) (lf 114912858300615) (lf 114912858300615)) (node (lf 131956697825452) (lf 882790193923629082) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14429905055) (lf 3211639) (lf 111061815083046) (lf 14429905055)) (node (lf 34638576115755) (lf 9372080975723843518480) (lf 34638576115755) (lf 34638576115755)) (node (lf 16577667287) (lf 7600869301964008489006) (lf 16577667287) (lf 16577667287)) (node (lf 13798732086666477846614) (lf 111061479538738) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14966579343) (lf 1144003925751349272) (lf 1107970178647670810) (lf 14966579343)) (node (lf 499769) (lf 7527091320773662916632) (lf 499769) (lf 499769)) (node (lf 6241755165) (lf 9372062984415078187066) (lf 6241755165) (lf 6241755165)) (node (lf 16980599029) (lf 91268592222216) (lf 16980599029) (lf 16980599029))) (node (node (lf 101716168319113) (lf 918829992434565166) (lf 891803990382428198) (lf 101716168319113)) (node (lf 114912455614661) (lf 6862945487022662680606) (lf 114912455614661) (lf 114912455614661)) (node (lf 942187) (lf 882782497342234636) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 9076437672385918910476) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 13221568645) (lf 3326247) (lf 7305649320498383061004) (lf 13221568645)) (node (lf 11068316686594672508964) (lf 1144013272338382900) (lf 107756703334442) (lf 11068316686594672508964)) (node (lf 50033081294923) (lf 7600869293167915466782) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023655) (lf 78073983025166) (lf 2023655) (lf 2023655))) (node (node (lf 43432789811215) (lf 3391829) (lf 1044913185855258638) (lf 43432789811215)) (node (lf 103366442524836) (lf 6346364587667236257808) (lf 103366442524836) (lf 103366442524836)) (node (lf 5436465169) (lf 7896125290236420390952) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161131920359472) (lf 891802890870751265) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 6107144219) (lf 3539325) (lf 108864805060676) (lf 6107144219)) (node (lf 8389107771) (lf 7600770210677578252312) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 9372080992216517935150) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554777) (lf 1107993268392067105) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99517413531813) (lf 783715955963707422) (lf 9224416956638909235226) (lf 99517413531813)) (node (lf 1450145) (lf 9371909843336049639448) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 9372026971011221946454) (lf 6376054815) (lf 6376054815)) (node (lf 1056895) (lf 738665109035188232) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110511187370117) (lf 3457327) (lf 8560181039900245147660) (lf 110511187370117)) (node (lf 11879702695) (lf 963872585778118714) (lf 1044946171204288554) (lf 11879702695)) (node (lf 51132458688581) (lf 8043699237328807100446) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404841) (lf 11006148641) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 783713206245908618) (lf 3490145) (lf 9224416950041839468558) (lf 783713206245908618)) (node (lf 12819292327) (lf 6641539514444890226704) (lf 12819292327) (lf 12819292327)) (node (lf 16174948497) (lf 6641611587432091074604) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 91270270042150) (lf 2007157) (lf 2007157))) (node (node (lf 981871590655615114) (lf 837759150552727568) (lf 135255500439656) (lf 981871590655615114)) (node (lf 16980091037) (lf 7822176175558769311768) (lf 16980091037) (lf 16980091037)) (node (lf 52232909840411) (lf 7822347327737772490804) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827377979451) (lf 1099005863232700520) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 161631833538599) (lf 810740302842593320) (lf 909817289648717860) (lf 161631833538599)) (node (lf 1026932878649892996) (lf 6641602571436743295004) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 778329) (lf 747672307484598280) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 1044909887320309768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624369291) (lf 3547567) (lf 6125012664882062114830) (lf 13624369291)) (node (lf 7583703057) (lf 1080976071694614604) (lf 1107994367903711282) (lf 7583703057)) (node (lf 14027432077) (lf 7379481348182792060968) (lf 14027432077) (lf 14027432077)) (node (lf 7181262891) (lf 16375513121) (lf 7181262891) (lf 7181262891))) (node (node (lf 97316510998665) (lf 3408241) (lf 11006263332) (lf 97316510998665)) (node (lf 12416639145) (lf 7379508356586416799760) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716100) (lf 9371846803936382615596) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1135043461982748884) (lf 141300532297770) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 990895282853224588) (lf 810737553325326360) (lf 7231871359099246788634) (lf 990895282853224588)) (node (lf 17114325179) (lf 7379481339386699038744) (lf 17114325179) (lf 17114325179)) (node (lf 16846119067) (lf 9372080996614564446262) (lf 16846119067) (lf 16846119067)) (node (lf 139105067032763) (lf 6051171642093026263048) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 57727112224777) (lf 837764099630121004) (lf 9002902910864219226148) (lf 57727112224777)) (node (lf 1646665) (lf 9371783744745506291740) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 1107974028146950152) (lf 2105567) (lf 2105567)) (node (lf 3522833) (lf 9076842994153359736840) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112709673787525) (lf 3539273) (lf 7305658328797149446158) (lf 112709673787525)) (node (lf 3959873587) (lf 1117010366271782998) (lf 9076897070334237114436) (lf 3959873587)) (node (lf 114912858267791) (lf 7822239234749645635624) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175128783) (lf 1157552657918656538) (lf 16175128783) (lf 16175128783))) (node (node (lf 14362787992) (lf 3375481) (lf 137450094542886) (lf 14362787992)) (node (lf 32439015923739) (lf 6420169582758764707864) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577650887) (lf 9150404811357684154414) (lf 16577650887) (lf 16577650887)) (node (lf 140204444672215) (lf 141302814277682) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270367) (lf 783715955829489692) (lf 909811792090644506) (lf 270367)) (node (lf 1056825) (lf 7379535382582227583000) (lf 1056825) (lf 1056825)) (node (lf 16980353243) (lf 9371864833728054919240) (lf 16980353243) (lf 16980353243)) (node (lf 16980549853) (lf 108860778528776) (lf 16980549853) (lf 16980549853))) (node (node (lf 8560118009301034123428) (lf 981880387217866798) (lf 882796790993535014) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 8043537107742221467678) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 1157533965281181708) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 91268860657676) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 882795696314450053) (lf 3457321) (lf 8560036924712169029644) (lf 882795696314450053)) (node (lf 11879686285) (lf 927841589735833654) (lf 134148203626538) (lf 11879686285)) (node (lf 1486246157188956235) (lf 8043600158137004769310) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16577781927) (lf 909805195020738574) (lf 16577781927) (lf 16577781927))) (node (node (lf 1216014783430656015) (lf 3359063) (lf 8560172033800502018062) (lf 1216014783430656015)) (node (lf 134153036538020) (lf 7379382255796850196496) (lf 134153036538020) (lf 134153036538020)) (node (lf 7583965257) (lf 9371873823335123632168) (lf 7583965257) (lf 7583965257)) (node (lf 1974449) (lf 1157536165915082788) (lf 1974449) (lf 1974449))) (node (node (lf 50031738740763) (lf 3441023) (lf 135253084520516) (lf 50031738740763)) (node (lf 4094009373) (lf 8855148807692109463576) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 7527109350565335220276) (lf 16711885015) (lf 16711885015)) (node (lf 136905775325369) (lf 909835987185123398) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99517413499013) (lf 900809546275553310) (lf 747687700915863588) (lf 99517413499013)) (node (lf 1613893) (lf 6346391615862070296604) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 9372063014101892137072) (lf 14967070935) (lf 14967070935)) (node (lf 2105599) (lf 8560027915313891016712) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261177481) (lf 3326259) (lf 90169483231246) (lf 110512261177481)) (node (lf 12819226767) (lf 1135009371618508858) (lf 1126027458379579434) (lf 12819226767)) (node (lf 12249052440094493409292) (lf 8855419026968287068190) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803273) (lf 17248337958) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187857) (lf 3195235) (lf 91269800181786) (lf 1187857)) (node (lf 1515577) (lf 8043492064049366286352) (lf 1515577) (lf 1515577)) (node (lf 1753300) (lf 7822203208151649861676) (lf 1753300) (lf 1753300)) (node (lf 68727597867061) (lf 1157532867514368038) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478020867438799962124) (lf 954852740864573456) (lf 137455463252086) (lf 10478020867438799962124)) (node (lf 4228341807) (lf 6641602569237720039448) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357895706) (lf 9371900851529957670964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727731871803) (lf 1157562558757945448) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1035923583082487970) (lf 918826693899681832) (lf 891802890870865956) (lf 1035923583082487970)) (node (lf 47834058006599) (lf 6641611578635998052380) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 88519813251080) (lf 761945) (lf 761945)) (node (lf 3293449) (lf 909801896485994504) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42333143965709) (lf 3260741) (lf 8559982882616152113166) (lf 42333143965709)) (node (lf 16174686383) (lf 963883580894396494) (lf 1107996566926999602) (lf 16174686383)) (node (lf 1695823) (lf 7895990182247599030312) (lf 1695823) (lf 1695823)) (node (lf 16980517069) (lf 16510099574) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674638256168252850316) (lf 3506545) (lf 127554355527716) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 7527172381168909221904) (lf 12416622745) (lf 12416622745)) (node (lf 1540282755513507910) (lf 9371864818334892130348) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 1135041811574325428) (lf 141303619682346) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 86441664369572614550798350) (lf 918823944382414872) (lf 9076545766473557393434) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 9371729699350954491928) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 9371846811632964010042) (lf 6241869909) (lf 6241869909)) (node (lf 1144052860663316666) (lf 7231763262812585050120) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 97318121824421) (lf 954857689941966892) (lf 9076707901557701165092) (lf 97318121824421)) (node (lf 40136939708425) (lf 9371864809538799108124) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 10805673996) (lf 2105565) (lf 2105565)) (node (lf 3408153) (lf 5682236762817187397644) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95118293049477) (lf 3293515) (lf 9076545759876487626766) (lf 95118293049477)) (node (lf 11289920815357227335731) (lf 1117012565295038554) (lf 9224281872839343685702) (lf 11289920815357227335731)) (node (lf 14966972619) (lf 7379535391378320605224) (lf 14966972619) (lf 14966972619)) (node (lf 16174932143) (lf 747687708901818404) (lf 16174932143) (lf 16174932143))) (node (node (lf 1261056277933719577) (lf 3473785) (lf 13556596778) (lf 1261056277933719577)) (node (lf 94905178124558541550665754) (lf 7526974227183351070744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967038151) (lf 7527172397661583638574) (lf 14967038151) (lf 14967038151)) (node (lf 136905775308983) (lf 137447141163041) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319071) (lf 900809546141335580) (lf 1125984577425653786) (lf 1319071)) (node (lf 1564861) (lf 7600959361861928157208) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 9298239987019668127816) (lf 14832803997) (lf 14832803997)) (node (lf 14093889002893577470014) (lf 135249057988616) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 8560118009301034107016) (lf 1144009973803499566) (lf 1098969576328544294) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 7527046288075924013086) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1157559254048997388) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 108861046964236) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 40134926016521) (lf 3244331) (lf 1125976880844193804) (lf 40134926016521)) (node (lf 846773498580074636) (lf 1080963977066709046) (lf 1044942872669356074) (lf 846773498580074636)) (node (lf 120410282221707) (lf 8043618172535514284062) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642281) (lf 1044923633766301710) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113809185431691) (lf 3391835) (lf 8560181040999756775438) (lf 113809185431691)) (node (lf 65424767508519) (lf 5829873768000938803216) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027448521) (lf 9371909852132142661672) (lf 14027448521) (lf 14027448521)) (node (lf 16175145137) (lf 1157559255659610148) (lf 16175145137) (lf 16175145137))) (node (node (lf 120407194837147) (lf 734170311808974864) (lf 134153707094086) (lf 120407194837147)) (node (lf 12685107373) (lf 6346436649659320827928) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 7822320306140008218676) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812360920) (lf 1157562556476244038) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8412490009117514285188) (lf 963859941058854942) (lf 7453232293481722200100) (lf 8412490009117514285188)) (node (lf 178126521434181) (lf 7600770212876601507868) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038159) (lf 1319041) (lf 14967038159) (lf 14967038159)) (node (lf 3219847) (lf 7231871349203642138632) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294115631236) (lf 3391803) (lf 107761669537806) (lf 900812294115631236)) (node (lf 3288719401) (lf 954873083104755784) (lf 909834881834975282) (lf 3288719401)) (node (lf 121509793849541) (lf 9372026940224896368670) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063176) (lf 1318962) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 82209907429036952849072136) (lf 3342691) (lf 108861986488346) (lf 82209907429036952849072136)) (node (lf 8120639543) (lf 7379454313390888255504) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045637) (lf 7600869300864496861228) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681396) (lf 1044926383820439590) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10478164998020239958028) (lf 1116982327450206224) (lf 7231862351899992031258) (lf 10478164998020239958028)) (node (lf 4228309023) (lf 7600833261072361553944) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 9150422830154240180278) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243499579) (lf 76974940848136) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 26940786663461) (lf 981877088682983464) (lf 1107975676205875236) (lf 26940786663461)) (node (lf 179226167328839) (lf 7379508363183486566428) (lf 179226167328839) (lf 179226167328839)) (node (lf 729169) (lf 891801246032773128) (lf 729169) (lf 729169)) (node (lf 3211535) (lf 1125974681821003784) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1207006484530167821) (lf 3211591) (lf 738668407033200654) (lf 1207006484530167821)) (node (lf 11879653521) (lf 1135020366734786638) (lf 1126027458379579442) (lf 11879653521)) (node (lf 43435743043599) (lf 7379508369780556333096) (lf 43435743043599) (lf 43435743043599)) (node (lf 15369609389) (lf 1157516374034399258) (lf 15369609389) (lf 15369609389))) (node (node (lf 18388238362) (lf 3277173) (lf 11140415526) (lf 18388238362)) (node (lf 16711622809) (lf 9371846788543219826704) (lf 16711622809) (lf 16711622809)) (node (lf 16577667287) (lf 9372026947921477763116) (lf 16577667287) (lf 16577667287)) (node (lf 66528440148023) (lf 108856349179937) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14966579355) (lf 981874339165716504) (lf 891797393312661530) (lf 14966579355)) (node (lf 516153) (lf 7600869289869380583448) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 9298140900131284402234) (lf 6241820749) (lf 6241820749)) (node (lf 14020102025499227619388) (lf 9002650693891923230728) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 97318121824393) (lf 1144008874291871788) (lf 9224471005331995918372) (lf 97318121824393)) (node (lf 57729259970569) (lf 9371927859933582409756) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 88520081621004) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 7231763265011608305676) (lf 3522841) (lf 3522841)))) (node (node (node (lf 6346382602072256233604) (lf 3457357) (lf 891790796242894862) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 1135039058432458864) (lf 9224480031222948347974) (lf 64324987412517)) (node (lf 122609439662223) (lf 7527172394363048755240) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654084739246) (lf 90163309215777) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 14563877001) (lf 3244411) (lf 16778215466) (lf 14563877001)) (node (lf 137451705696443) (lf 8855139800492854706200) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 9150485876150976970798) (lf 5973401685) (lf 5973401685)) (node (lf 1117028512710705334) (lf 891820487016497220) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1351843) (lf 963859940924637212) (lf 9224254827052323602458) (lf 1351843)) (node (lf 2105535) (lf 7600977376260437671960) (lf 2105535) (lf 2105535)) (node (lf 9298154428528259072156) (lf 9372081006510169096264) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816759) (lf 693629112224530440) (lf 17114816759) (lf 17114816759))) (node (node (lf 1342130966965354539) (lf 918833290969448500) (lf 8560172046994641551398) (lf 1342130966965354539)) (node (lf 128107668906121) (lf 8043555122140730982430) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876133) (lf 1157509776159227918) (lf 1876133) (lf 1876133)) (node (lf 3260709) (lf 135249326424076) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 10872766596) (lf 3227943) (lf 7305604284502109274124) (lf 10872766596)) (node (lf 24741897609229) (lf 1080962877555081268) (lf 9076843010646034153510) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 8043564129339985739806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 141296773971982) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582788) (lf 3457359) (lf 882783596854001678) (lf 7527046286980976582788)) (node (lf 11363716799950966136868) (lf 5756068777307456864272) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465229) (lf 9371846801737359360040) (lf 5436465229) (lf 5436465229)) (node (lf 1657395039200673872) (lf 882795697723179044) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 32437673631771) (lf 3441021) (lf 16375513138) (lf 32437673631771)) (node (lf 4094124085) (lf 6862900447727854010392) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 9150666020136072118318) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 1044942874347372612) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 160531650773029) (lf 1144003926019784732) (lf 9224281848650087874586) (lf 160531650773029)) (node (lf 1515697) (lf 9371873814539030609944) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 9372026966613175435342) (lf 6376087583) (lf 6376087583)) (node (lf 17114783935) (lf 9224065665972369047560) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 92918464454789) (lf 3457325) (lf 1098955282677383180) (lf 92918464454789)) (node (lf 11142112670088899674126) (lf 918836589504331834) (lf 1044943972181000234) (lf 11142112670088899674126)) (node (lf 119860593516682) (lf 8043681222930297585694) (lf 119860593516682) (lf 119860593516682)) (node (lf 1621357445551554600) (lf 1157562552718147598) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113810124955787) (lf 3408225) (lf 9076707889463073259534) (lf 113810124955787)) (node (lf 11437512784544570728498) (lf 6198817656675055681552) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14027432081) (lf 9298275998224501112872) (lf 14027432081) (lf 14027432081)) (node (lf 8255365235) (lf 91270269976614) (lf 8255365235) (lf 8255365235))) (node (node (lf 120407194820747) (lf 783715955024183312) (lf 135253487173706) (lf 120407194820747)) (node (lf 16980091061) (lf 7379454317788934766616) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 7822338320538517733428) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 1157559258209747018) (lf 2056315) (lf 2056315))) (node (node (lf 1324087980348211239) (lf 1144003926154002462) (lf 90163309264932) (lf 1324087980348211239)) (node (lf 117111478853765) (lf 9371657643955939688476) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 17248092168) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 882780298319052808) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624254603) (lf 3473729) (lf 135249460641806) (lf 13624254603)) (node (lf 7583703085) (lf 1135017068199903304) (lf 909835981346619442) (lf 7583703085)) (node (lf 13758980237) (lf 7822194198753371848744) (lf 13758980237) (lf 13758980237)) (node (lf 9150666052578913616040) (lf 13557309514) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 97316511015049) (lf 3342697) (lf 137449289236506) (lf 97316511015049)) (node (lf 8120639529) (lf 7600833256674315042832) (lf 8120639529) (lf 8120639529)) (node (lf 14832804037) (lf 7527172396562072010796) (lf 14832804037) (lf 14832804037)) (node (lf 136905641205973) (lf 17247387690) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 990879889489084556) (lf 756694357796782104) (lf 9224110711864247484442) (lf 990879889489084556)) (node (lf 12819325111) (lf 6641611576436974796824) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356763) (lf 9150666024534118629430) (lf 138003676356763) (lf 138003676356763)) (node (lf 114248139087094465260372026) (lf 8559919828922833928200) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 57727112241161) (lf 783720904101576748) (lf 9224254832549881741348) (lf 57727112241161)) (node (lf 126457663258823) (lf 9371765730346996776988) (lf 126457663258823) (lf 126457663258823)) (node (lf 1827037) (lf 1157552656710696968) (lf 1827037) (lf 1827037)) (node (lf 3440913) (lf 9002920909869565952008) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112710479093899) (lf 3424585) (lf 9224110705267177717774) (lf 112710479093899)) (node (lf 63225610018867) (lf 1135023665269669972) (lf 9076689904751377694788) (lf 63225610018867)) (node (lf 14027448523) (lf 6863008542915004121128) (lf 14027448523) (lf 14027448523)) (node (lf 138554572898476) (lf 891797393312587802) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 12215107736) (lf 3252619) (lf 127554489745446) (lf 12215107736)) (node (lf 34638576050203) (lf 5829873772398985314328) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038151) (lf 7822230230848925761582) (lf 14967038151) (lf 14967038151)) (node (lf 13798732086666477846582) (lf 111059332055090) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 14966841503) (lf 734173611149213724) (lf 1125984577425588250) (lf 14966841503)) (node (lf 499745) (lf 7600878297068635340824) (lf 499745) (lf 499745)) (node (lf 8389369885) (lf 9372080998813587701818) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245757) (lf 9127149576) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128104447385737) (lf 927837191689322542) (lf 909818389160345638) (lf 128104447385737)) (node (lf 119310502125765) (lf 7379454321087469649950) (lf 119310502125765) (lf 119310502125765)) (node (lf 23757471850) (lf 882794047046451212) (lf 23757471850) (lf 23757471850)) (node (lf 3490077) (lf 9224011624975863758860) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 11074117765) (lf 3375401) (lf 8560027917512914272268) (lf 11074117765)) (node (lf 11068316686594672508940) (lf 837769597188259894) (lf 108856349179946) (lf 11068316686594672508940)) (node (lf 58829174317131) (lf 7822230222052832739358) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892551) (lf 141296774037518) (lf 1892551) (lf 1892551))) (node (node (lf 43433863553039) (lf 3424597) (lf 1098956382189010958) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 6420151563962208682000) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436448841) (lf 8043699242826365239336) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161131920359472) (lf 891802896977936420) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 50031738724379) (lf 3359103) (lf 111063828348996) (lf 50031738724379)) (node (lf 4094074925) (lf 7822131139562495524888) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 7379517383576880857140) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554745) (lf 1157560357318737988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 95119098552453) (lf 810737553727979550) (lf 9076897047244492931098) (lf 95119098552453)) (node (lf 2105521) (lf 9372026936926361485336) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 9372081014206750490710) (lf 8523604047) (lf 8523604047)) (node (lf 1056893) (lf 7231862342004387381256) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261111941) (lf 3522863) (lf 9224281840953506480140) (lf 110512261111941)) (node (lf 11879702671) (lf 981886984287633466) (lf 1098989367538040874) (lf 11879702671)) (node (lf 42336231399437) (lf 8043708244528061857822) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 11007172644) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927828394321764490) (lf 3514795) (lf 9224470993237368012814) (lf 927828394321764490)) (node (lf 16577454263) (lf 6862900443329807499280) (lf 16577454263) (lf 16577454263)) (node (lf 8855378520966094717072) (lf 7379481350381815316524) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528306159669) (lf 91268122558502) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 981886983952629915) (lf 900809545336029200) (lf 137454523727976) (lf 981886983952629915)) (node (lf 9298010295745849426076) (lf 7895963151853741735960) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072629275) (lf 8043735278220454035508) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732068443) (lf 1157559260223012968) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 100617059377319) (lf 819747502097350696) (lf 1044925280483098660) (lf 100617059377319)) (node (lf 1026937276696404100) (lf 7379472334386467536924) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 778321) (lf 747686057956655112) (lf 778321) (lf 778321)) (node (lf 3383707) (lf 1125974681820938248) (lf 3383707) (lf 3383707)))) (node (node (node (lf 909811796654784651) (lf 3178821) (lf 693632411296284686) (lf 909811796654784651)) (node (lf 11879702701) (lf 1117004868713644108) (lf 1126008766681628722) (lf 11879702701)) (node (lf 13758931085) (lf 7527055300772736909352) (lf 13758931085) (lf 13758931085)) (node (lf 16980517093) (lf 16375881844) (lf 16980517093) (lf 16980517093))) (node (node (lf 114908697043081) (lf 3441009) (lf 107763145932836) (lf 114908697043081)) (node (lf 12416639129) (lf 7822230214356251344912) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 7600977387255553949740) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748852) (lf 141300800765994) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1302559) (lf 819744752580083736) (lf 7305658335394219212826) (lf 1302559)) (node (lf 12819292335) (lf 7527055291976643887128) (lf 12819292335) (lf 12819292335)) (node (lf 138003407790235) (lf 8855337977568157040698) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578660539) (lf 6124958618387998687240) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 89462576903014139050622984) (lf 900814494413422636) (lf 9076689887159191650340) (lf 89462576903014139050622984)) (node (lf 44535120453701) (lf 7527172387765978988572) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826977) (lf 1157560353292206088) (lf 1826977) (lf 1826977)) (node (lf 3391763) (lf 9224416946743304585224) (lf 3391763) (lf 3391763)))) (node (node (node (lf 95118293082253) (lf 3162443) (lf 7453232281387094294542) (lf 95118293082253)) (node (lf 63225878470707) (lf 1135024764781297750) (lf 9224471022924181962820) (lf 63225878470707)) (node (lf 14027448463) (lf 8855256902879259574312) (lf 14027448463) (lf 14027448463)) (node (lf 16175128751) (lf 1098966830100152346) (lf 16175128751) (lf 16175128751))) (node (node (lf 14362787998) (lf 3408249) (lf 409642) (lf 14362787998)) (node (lf 67623924949035) (lf 6641530511643681980440) (lf 67623924949035) (lf 67623924949035)) (node (lf 1761479) (lf 8043618181331607306286) (lf 1761479) (lf 1761479)) (node (lf 140204444672183) (lf 134151224066098) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270365) (lf 810737553593761820) (lf 1044919782925025306) (lf 270365)) (node (lf 401441) (lf 7600896311467144855576) (lf 401441) (lf 401441)) (node (lf 14832853149) (lf 9371873840927309676616) (lf 14832853149) (lf 14832853149)) (node (lf 16980353213) (lf 111059801817096) (lf 16980353213) (lf 16980353213))) (node (node (lf 8560081976655523119240) (lf 1080959579020197934) (lf 891803990382493734) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 6420241643651337650206) (lf 114912455614601) (lf 114912455614601)) (node (lf 15436906658) (lf 909815644810723340) (lf 15436906658) (lf 15436906658)) (node (lf 3440927) (lf 9395585036) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1122313) (lf 3522857) (lf 76969169731596) (lf 1122313)) (node (lf 12684992677) (lf 954863187500105782) (lf 135247849472042) (lf 12684992677)) (node (lf 1486246157188972619) (lf 7379535385880762466334) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15503777959) (lf 909815644944941070) (lf 15503777959) (lf 15503777959))) (node (node (lf 1216014783430770703) (lf 3424599) (lf 9076680867865308987406) (lf 1216014783430770703)) (node (lf 1098981675520925860) (lf 7822104113566684741648) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436416017) (lf 7896161319033439420456) (lf 5436416017) (lf 5436416017)) (node (lf 16175145169) (lf 1044925280483049505) (lf 16175145169) (lf 16175145169))) (node (node (lf 6107389979) (lf 3473791) (lf 137452107808836) (lf 6107389979)) (node (lf 8389107757) (lf 9150296712871999160344) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 7822257255745224917044) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238745) (lf 1044943976006484038) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125906229502117) (lf 918823944785068062) (lf 747687701452734500) (lf 125906229502117)) (node (lf 46734412161093) (lf 6420178592157042720796) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 9372081028500401651824) (lf 14967070927) (lf 14967070927)) (node (lf 2105597) (lf 9076536749378697986056) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261243017) (lf 3391797) (lf 91268994875406) (lf 110512261243017)) (node (lf 855780697969049742) (lf 1144016570873266234) (lf 1126034055449444394) (lf 855780697969049742)) (node (lf 114912724082885) (lf 9150566932148176764958) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 344097) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9346855575561) (lf 3228003) (lf 10335109146) (lf 9346855575561)) (node (lf 3825655861) (lf 9297870661063897497616) (lf 3825655861) (lf 3825655861)) (node (lf 1786068) (lf 9371729710346070769708) (lf 1786068) (lf 1786068)) (node (lf 66528305913909) (lf 1157533967026012198) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164982626875817996) (lf 963859940119330832) (lf 6125057707475405668378) (lf 10478164982626875817996)) (node (lf 4228341791) (lf 6862963498122637312024) (lf 4228341791) (lf 4228341791)) (node (lf 14832853195) (lf 9372026952319524274228) (lf 14832853195) (lf 14832853195)) (node (lf 69827243696219) (lf 1157560360539963508) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1035927981128999074) (lf 927833893154439208) (lf 909817289648783396) (lf 1035927981128999074)) (node (lf 1468220762757857351) (lf 7379481341585722294300) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761937) (lf 141296371384328) (lf 761937) (lf 761937)) (node (lf 3326217) (lf 1044909887320375304) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217707533) (lf 3293509) (lf 9076491716680959082510) (lf 42334217707533)) (node (lf 11879686313) (lf 981897979403911246) (lf 1126010965704917042) (lf 11879686313)) (node (lf 44535523139655) (lf 8855220874082240544808) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980517037) (lf 17248993398) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674638256168252850312) (lf 3539313) (lf 134151425392676) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 7600959357463881646096) (lf 16711622837) (lf 16711622837)) (node (lf 1540295950055702615) (lf 7822347323339725979692) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 2023543) (lf 141303753916458) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613844549646) (lf 927831143637172248) (lf 9224119719063502241818) (lf 10551960982613844549646)) (node (lf 17114325167) (lf 6862999526919656341528) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 8043699252721969889338) (lf 6241869901) (lf 6241869901)) (node (lf 138555311210682) (lf 7305550239107557474312) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 101716168335525) (lf 1080958479508570156) (lf 9224281854147646013476) (lf 101716168335525)) (node (lf 57730333745223) (lf 8855419025868775440412) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810593) (lf 9396297740) (lf 1810593) (lf 1810593)) (node (lf 3424537) (lf 6051171644292049518604) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112710479093893) (lf 3342667) (lf 9224119712466432475150) (lf 112710479093893)) (node (lf 1482805) (lf 1135026963804553306) (lf 9076843028238220197958) (lf 1482805)) (node (lf 122609439694991) (lf 8855274917277769089064) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114652879) (lf 1157516374705487908) (lf 17114652879) (lf 17114652879))) (node (node (lf 10330573028833030774792) (lf 3506553) (lf 15570108458) (lf 10330573028833030774792)) (node (lf 138001394393243) (lf 7600761203478323494936) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577716439) (lf 7600959373956556062766) (lf 16577716439) (lf 16577716439)) (node (lf 140204310192311) (lf 141304022384690) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319069) (lf 918823944650850332) (lf 8560172040397571784730) (lf 1319069)) (node (lf 1564857) (lf 7822320290746845429784) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 9372026963314640552008) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634616894) (lf 137448081276936) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32438747504683) (lf 819754099167117364) (lf 1107976775717503014) (lf 32438747504683)) (node (lf 114912455598217) (lf 7600833264370896437278) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 10805690382) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 111060070252556) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 40134926082057) (lf 3309867) (lf 882782497342373900) (lf 40134926082057)) (node (lf 1433647) (lf 1116992774085738550) (lf 1098986069003108394) (lf 1433647)) (node (lf 119860593524939) (lf 9371783745845017919518) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129453998121) (lf 1157552657113350158) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96217938927759) (lf 3490139) (lf 9002902898769591320590) (lf 96217938927759)) (node (lf 34638307680295) (lf 6198808649475800924176) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948559) (lf 9150566937645734903848) (lf 16174948559) (lf 16174948559)) (node (lf 16174948529) (lf 1107975676944629796) (lf 16174948529) (lf 16174948529))) (node (node (lf 102814874558603) (lf 734172510832263184) (lf 135253218738246) (lf 102814874558603)) (node (lf 12685107357) (lf 6420223625954293252120) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 8043681235024925491252) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 1044946175029739594) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8412526037914533249156) (lf 981874339568369694) (lf 8560036937906308562980) (lf 8412526037914533249156)) (node (lf 178126521466949) (lf 7895918118056491204636) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587351) (lf 141303619682337) (lf 17114587351) (lf 17114587351)) (node (lf 3252619) (lf 7305658325498614562824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812294652502148) (lf 3350935) (lf 108861181181966) (lf 900812294652502148)) (node (lf 3288719377) (lf 963880282359513160) (lf 1044942872669356082) (lf 3288719377)) (node (lf 13758980293) (lf 9372080983420424912926) (lf 13758980293) (lf 13758980293)) (node (lf 9150666052579048063144) (lf 2105394) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 82209907429036952849055752) (lf 3178857) (lf 111061009776666) (lf 82209907429036952849055752)) (node (lf 3825639465) (lf 8043537100045640073232) (lf 3825639465) (lf 3825639465)) (node (lf 1531287651155116117) (lf 7822230229749414133804) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 13724918087124272185396) (lf 1157552658723962918) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 103914386186381) (lf 1134996725959720976) (lf 7305649328194964455450) (lf 103914386186381)) (node (lf 8523341879) (lf 7822194189957278826520) (lf 8523341879) (lf 8523341879)) (node (lf 14967070923) (lf 8855337975369133785142) (lf 14967070923) (lf 14967070923)) (node (lf 67627683373115) (lf 6051162634893771505672) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 31338833174565) (lf 1080956280485314600) (lf 1125990074983792676) (lf 31338833174565)) (node (lf 118211393167559) (lf 7527082315773431414812) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 1157533965012746248) (lf 1056857) (lf 1056857)) (node (lf 3244303) (lf 8560172030501967134728) (lf 3244303) (lf 3244303)))) (node (node (node (lf 86321394720907) (lf 3227975) (lf 738668407570071566) (lf 86321394720907)) (node (lf 16174686377) (lf 1144027565989544014) (lf 1108019656671526962) (lf 16174686377)) (node (lf 52232104534031) (lf 7527082322370501181480) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980222125) (lf 141297579278362) (lf 16980222125) (lf 16980222125))) (node (node (lf 12282224793) (lf 3309941) (lf 11140481062) (lf 12282224793)) (node (lf 9150418326558640242840) (lf 9371864802941729341456) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777879) (lf 9372080991117006307372) (lf 1777879) (lf 1777879)) (node (lf 69826975260759) (lf 108862456250418) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 122606218076303) (lf 1080953530968047640) (lf 909811792090578970) (lf 122606218076303)) (node (lf 516145) (lf 7822230218754297856024) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 9371927876426256826426) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 9076437670186895654920) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289447) (lf 810743601377476654) (lf 9224480012531250675748) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 9372026939125384740892) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105553) (lf 76969169657868) (lf 2105553) (lf 2105553)) (node (lf 3375389) (lf 7453124193896525578252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7526974222789667537028) (lf 3490125) (lf 909805195020812302) (lf 7526974222789667537028)) (node (lf 64325255864357) (lf 1144046257687216240) (lf 9224416983027188301898) (lf 64325255864357)) (node (lf 13893165199) (lf 7600959370658021179432) (lf 13893165199) (lf 13893165199)) (node (lf 131956832059566) (lf 90170758414372) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 14564139161) (lf 3277179) (lf 13153894450) (lf 14564139161)) (node (lf 1126004373065261210) (lf 6198817661073102192664) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401673) (lf 9371846805035894243374) (lf 5973401673) (lf 5973401673)) (node (lf 1144050110474928310) (lf 1157533969039278148) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1368227) (lf 981874339434151964) (lf 8560181047596826542106) (lf 1368227)) (node (lf 1548473) (lf 7896125281440327368728) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 8855419052257054507084) (lf 1826911) (lf 1826911)) (node (lf 140204578889951) (lf 693629112761401352) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1342130966965370923) (lf 927840490224205876) (lf 9224254833649393369126) (lf 1342130966965370923)) (node (lf 8560262142083443769540) (lf 6641611579735509680158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 738678859104550926) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 137448349712396) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p37026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c2c0bf26fb1f1c3d387d701ed35361dd8d4b873a351695b885a8c631e543cc8d4b0f2e35342ed85d5270a18c42fd85f10bf23cbc35984cd1a894b3612684990d1d3526189876298e70c642b387090ec62f1e4778ad1920a240a318c79b0f2e198433193850f2a1e646a58d491a9a1e2c2ea8391070a18c463982c704964df4966870911de23c43d287a71206233c34785b709321d8c568831900e62f1a966d38b03021e6c3cb86610f2a1e646a585db0baa141c2858d451a860e8496684cca7174df43ca879b1a9218c4639824b0f32352c16393850f16176c1c8838b27161c242de850f0d1e2dac46781010f4e005c40981d2a6fb1e5c3ca87991a9635341c583850d5a1ad49be538da53607f29c5c7950f36352412587991a960b1c3cb86610cc64e143c585df07220e3c47888f50f4e1ea446788150d1e074c24c801715a201cc06c46318f361e5c331879907160e14318938b0d9d4c5e96981aa9a231ffc42bc8a310ad18c63ca86310f361e5c331838b070a4c5c9c88d10a62f1e543cc8d4b0f361e5c9c28d4d0d6a4b9c79746318f2a288c98b86310bdd4c5e3ca8a230f361e5c3318661271a4e143cc8d4b1a9a0e2c79786b5262e34429c6c7990f2e177c2ed86cd0bde0e84318938ea70b1e543cc8d4b0f36352451187970bbe176c30c861d0c3631cc6a193850bf2198c33086cd271a0e841ff53878c2e17ba9c2c7950f32352c3cb879b1a921874639838b270e198c98b87950f32352c3cb93851a994e1e3ca87991a961e5c6a6838b070a17f49c35391831a0a5a3eec7ad0fb92f1e0a68bc6a71f0ffc9c6c7990f2e0e3c1c585ef0d9e185c0c681eca7170634146402f805e001a72bce570e06392a9c4c10f0e6a39c29c3c297270b34449c1c6b51ca54e061cd884f8bce213c9bfc8f911654df61488d10a6f7012409953798f361e5c33053778c1a19ea9bac15902594dce0228006a58f10bc96353718bbe176c008800908112b162178207016e2b129b7c1a926db008440187b191f21ec29b5c06b02994da63cb879525db1d442a68e2a901b203497683baa6cf13bc1e553658092001a9b1c7950b46178a9b0c34b024a05a29afc6370e494cfe99e933ea6bb095c0c681eaa6b71e4428085810b894d2e251934aa6b34cd409e535786fa17340b45355823e001a9a9c04501014cbe2e2932f09814d3e2e2934f0eed4d462e29307269f243c452534982ee15bc9a4534d82ee0c7c1a38392a51b0e1c1bb928ca6970e8420053498b2e178a1f3c49d0b2e4d0c1f385e308324d1e28c83b09bcf379c6f48392a68b0e842b88452a68715a42b583b09c5f38c47178392a683210c1b952998bce4a640fd43e7893a0f9c2f14c239846023c0468c009847308c0458cf6a67f07ac0fa860b03714c8e9918372a67b05f40bf81ea87cf0f9c241533b808a01f299cc7ad11614cde3d388f0a66b17143f08905114d312e639834318954cce71a8134a663210c412c90510490a0e199828280f705dc2bc807b02954cbe453888d920a2232456c7ab115a1712996c5c9090521fe457887ea6570adc371932986e64c1c991c841121f24444874283860e0adc131837326460a0a993c905106d4c961438373264720dc4828842a643147c3914e879d163a1c1c9531f85e2483298ec5f5075d4c6e31d8724962f2c6435a8b16a633095c191818d04394c5e0c6931586460a3a989c60b0bdd4c462f885ee9c6b1f9c1b987ab109138ce7198e3507253aa67638ec507253a9e7538ea9072538ee1a382fa9c7338e471d8392a58b104c96281fc900b179c40281a8a61f18342f7530d812e239e40387bf91ce1efa3bdc78d0b161dea985c77d0c1a1bfa984c78d0b1e1dea983c78d0ef54c1648287e0a6071e4c980c68d25ff0dcc46888d3108d4ba647388fc98f318042f7489592222252440c911110131de30686fc98eb1e6c3cc8c7918ea186c63b4863a5d20ee240ec8a310c51e7e3cf881ca5fb088c0ff52fb83124b4e96788029043010c96947a38f46208297cc82107361e8c42c52f78c9a4bd620b92c503fd4bce95e83b8a5e31e8c40652ef901a0ef4976c7a310c91ef647d87bca5d71e6c3cc863d0c7e0f340dd83b903524ba643188a310154b9e302863c9a8f1e6c3cc861f0c42351a972c00d000d4b2e96585e690e7239c43948018f462002971c79b0f2e4b62970c79b0f2e110433052df83164b769678818a5b7179c402c80511f622d296cc43f0cc14b5e0e18188a5ab0f4c1dc52d38022001a958c7990f2a4ac2715ce2b1c7d4b4626586cca59f23e43fb52cd8f321e5c1c58385051a1b3a956d2c108294a5e94b8872906323244184d0b808602c243ac6e31a151e8643a87a125594b2e45d92c9a586105a45bc8b725594b1e20a92b9a5720e6a962c81f2587228c43a52c190ea179c3d0c7a111754afe1de92bd90ba21c295dc415073e4ae643792b791f2213a95ac7990f2a4ace27686f8a56313c437c479d90361e7440281a8a55f010c00352ad8d42179a955c5e7077a4aa645a885d91f6217240ec81d03f94a9e2f3929903fd4a96473881ca5474a540ff52a18f3e4a7e45b85e6a53b13bc25c529b8bce4a6640e929791ce22da94ac1ad2527206c948c8fb100938ae06d8e2aa51f0e3c1be928d82fe08da945c4950496187c3465289835e07b2943c3bf07fd) (ReplayFast.packedGroup 6 0x1d457080d927c200c401993e480eb1e543cc879b1b2a4f8c6c6939f1a6e337403a82c71aee329203ac7950f364e7c69b93e31b1a210c0b787970f2a1e6c6cb83190f1623bc3cc8d950a0233741b988a70bb60e441c58385020235dc03a800b27be0a5c356870880eb0e441c585db020202d43ca879b14fe00f400387950f321e6c6ca85010f2e365c2b3816f0f5e1e2c2ef85cd1ac630f42c683410b8a3424249848d00ea361c6fe80a908360fac2414d638f361e542e6839101be18c4199833b1ac6342405293609aef0e441c585db0202005c3ca87990f36365428088a70f8a1e5c6cb856702de29fc3c58037005635dc24b85c526b602f42c68d91011230f49ab8127000d4f8e3ca879b10861e5c6cb831902de1e646ca878b01c2038c61e8631057a0cf41b987950f364e7c69b87991b2a176c1c8838b02024f8c66e8ae100624f849f2c6451c9533763d7879b0f2a09241228ca5263233729f1c79b0f2a00cc01b8ae1049232929f0c03100664efa9cfc7950f321e6c6ca87971b2e1ad413b939f1ca54f7e016802b277d4e0e161816f0a1e03d23d7c7970f2a1e6c6cb87991b2a01443d78b8f02e2143c16493df0baa0e441c281490f2a1e6c9c18a7f26e5395e72b8e52902b234c40a53cb82e24f2a9dbc38b070a0a42968c7990f2e4b423ebc8f30fad4e0e1c7838b070a003c0049383276e07d42f9828d27454e0e3cb87950f36365c3cc8d9507160e149c153b7802200243d7879b0f32177c2ed93b726e2100430485f30c7d372e6e58f1aa7bf2f7c2b393b90fc203d2422c84506e54f261c8804327914f769ee8006a7070a5c9c18d36a7bb011471553b38bea18f2998d33106e54e860b893848f8f1f5c47987c68f5705c447b87ab276522463d588908fd717dc31e47afa7ba01443cd879514fe0e441c2837d000e010c022804727424d5c5ef8c3d27be4f8c31880e31b1a16349f087970f2a1e6c6cb83190ace05bc3c5838506fa04ec3ef87e70f5e1eac3f5890b02a61d7c19b872705fe358a9f1c7970f2a1e6c6cb83190ace05bc3c585d50b9a0cf49f1813b0fbe1f9c3d787ab0fd6242c0a9875f0b0e1c9c2a88d90a7c71e543cd838506fa4f8241dc91110754f8608382fb1ac54f7e3ca879b0f2e365c3cc8d9507160e1435686b5052234da9eec5db07220e2c0048100a74317541c88385274137f63cd87950bbe17541c8838f070a114c20e804b009a106c6c880d502964d5c6c38ae117be30f404681091bf94f6e47b93d9915e1f6a6e5cdcb07aa3c2a9ebc04b000d4ef630f93bca7ab1e6c3ca8611046619f29dcc3190279352635a8d489b774ee46dd8eff07b63c229e1c7990f2e17e436653bf8f361e549df861b27854efe3cd8795277e35da9e9c79b0f2e17c433153d18b8a05549e788a48f931f5c47988a88f531ea43e448a18f5a22829e7c9110fd54f3604e8006a79703e43f0813c91cb23ec47253c9808a4d5a959c7990f2a0e2c1be82b30c264aca9e3c7990f2e17ac36753b99b760f749dc53c5808e001a688cd1107394f0e3108ca4a78305f4300819ea77f187464353bd803a371a9ddc7970f2a1e646cc879b1b2e177c2ed84091afa186c00d8dc6a7730f5478c53b78f361e6432287951b2a2e3c6528d770c42007c6e353b58f361e642ef85db071e0e2c0f584010c1618f29d9c7db01e94ec61fc83aca75f0e7c9d6cd1103114eae3cd87990c16078431f53a98f5a1f329d3c009000d4e9695485e6a7471e643cb86cea74301140a45399850e4c9c3ea529791ea1c226dfc5f70f361e6430581db0c7d367e14f93029b073bb406d8e6c9b0314043844d598bce4a5c209407580ea2f563cb879b0f4e2b7e2fe86608f4f1e5c3cd8dbf0ccd1d761cd86479a22061a03ac0750f2e1e6c333879514a61e646c18d851b021e2c2ea8391070a014410c87a7002e4e6463986471a560c4c161939f1daa3cbc6cf861b0c3a35b4648803515be093424c80bf0f8a1f243d287a91206211c3b1875d06e6159c1748bd502924d546ac539f8f321e5c2fc86ce8c8f1e5c3cd8647273b17e433046478f2e1e6c33382190c8d4e663cc87951b061e5c6c2838b070a1ab435a82971a551f863f089050fa91e9e3cc87951b061e5c6c287a70d6a4e6469547a78f2e1e6c33382190f2a0e3c1c58c7303ea1e9c6484c738f2e1e6c2f886608f4f1e5c3cd86670f321e546c18d851b021e2c163824b0c3a1e9c0378bd50ace0c6463987630b7a2424347939b8f5223423d3c7990f2a360c3cd8d810c3a092c163878b0bb60e441c58adf09321a3c46787a711e21c24287810117014e663cb838b0f36199c10c8385272f1ab414b40758f2e1e6c33387990f2a360c6c2878b0bb60e441c58385272e01d45ea939b001204049cc8b811a56143c1648c730d5a003c14b539b8f321e546c1879b1b02186430d93711ad94e663cc87951b060b0c3cb8d850d6a1e2c2ed839107164e5c03a8bd5020231cc2878b80a72f1e643ca8d830f2e36143cd8d810f16176c2ea839107160e146df800b032a063c6958c910202053435a82c30c3a2e045ea850f18e536fe1c783850439191e1c58385052d191632385e90c8936ee6df8dbb07a6371a9cac8f510d3234c4345393801e001a9c8c38f07164e3e0f681f30016001a0cbc79b0f32065c0c68646902f1eb440b538b809a)) (q (ReplayFast.packedGroup 6 0x1d43cc8d9901ee186c6be861d195600d457280371abe005c03a84990f2e1e543cc8d991722143c16481710f1603e43ed88af11aa1a2a2dbc02d0f2e1e541c583851ca60a5c7188d3904fa38fa07bc7970f2a1e646cc80f71aca03dc6af8e4b07f216dc3ca87970d1e234446988f50f3236643c58d77195600dc0f38b910a1e34dc384468f80ea1e2c3474d7783761e6c3cc86050be218fa6b3c561279516de00b87970f2a1e646cc80750722177c1c785bd0b6e12642488ae51b0a035401a803300e601c40288cab1722337c5f082c7062a4f2a6afc0750f2e1e54125824d195600d457240f79c961e543cb80f717221e646cc8d7d0a1601d424a802d0f361e2c1c583850c8a079c018829715ca34e412682c30c0a1a3431e88d10bea234c94b8d37805a1e5c3ca87991b32176c2ea838b070a0a5c2668c7b9a721adc6c540f78f2e1e543cc8d990f160b246be850b002e05c407b87db115e01d424a88d50d0d23c646a87cb915e1f2a3aac24d093202ea0c9c8af0fb6013e0b880f6805b064c30c86ad0f2e1e543cc8d990f160e442ea8385009e005c63d814d17c205bc0168b910592143c69b402d8f2e1e541c285d5072231ec0a68be102de064c02788f1005a005c30c85f90f322a142ef803315ca1b340038d5f00aa36143aa93449abf01d424c824d0f16357a6b1c8af11aa4b3263dc193009e23c400b86190f2e1e5403a878b00a231ec5c8803315ca05cc12684991abf02fc3e588af11aa1a3263dc7970f2a1e646cc850f0592013c00b81710d5a064c30c8d5e91e317e40c987990f364b9a016c04f0326186435687970f2a1e646cc80750f361e2c0168d7d0c8a142c015802717222b9416488f0805b1e5c3ca81930c321ab43cc8d9900ea1e2c016802917222b94164850f11e31c2447888f3119e4b32027c5f90722177c2ed838b070a040463d8191274610040278d63001e0a326b1c7950f2e2a142778007279203a263dc7970f320e2c0c985f90f36191431e860b0d9e4d749e941938f2e1e543cc8d99150a01d41c885db0baa0e2c1c28193029205340228c7b02022e446b18d7d0c36371c00d8ae500d6001a6b1c7970f2a0e441c285d5032605340a48045150a4dc40034c7b870a17541c88193029a052402287970f2a2a149d341938f2a1e5c63d8d390f32366454280750722177c2ed838f071606446b1810108122e446be93bb0c3636ec5728dc7009e035c00f8043195607d40c980069ac706443ca879717c205bc3cc8d9900ea177c2ed80171ace0b242878d630c3618746be8cab07fe00d40278ae500a2093424c93849ac71e5c3ca87991b32359c28782c9002e358c5f04d67802e06443cb879517c205bc35687991b3201d43c585df0bb62e446b383ff006600dc0278ae51956014412684990c3a0b1c05f87cb09de22bc6c788f71b01359e3ca87970f32366403a8d7d0c36392a6b2c2c7059232ac01b8b909ac705bc3568d5f8f1634de38488f7115e1f6c07b4c7b8bf21e643cb82770d9d1d563cb8795072217542e6838506fa012c20e804d05f605a40a58d670eaa31ec5f04d0d8be6342630385ee9a0b01d43cb87950bbe176c1c7838b03ea101c65593bd1af933762b393b90f4e1d8a027c04f17bd30f627780e897bb0e2c1c2817d051a4f1a0c8c5ff25a1013e027838f070a17e410e817d03212f3625d86cc8fcf05c4164850f01ea4f6c38447af8ace0c643b181390f4f242c0cbc8af0fcd06563cd8799032906460c88006832b182431f4191832a4e8a0c6c18d17ba2f3408a8ba6831b1e9c60f81091abd029e61e80a705e20bcc76340a79db20bb477b404f8d5a1e542ea8391070a0df40cb814b009e012c5ef85f905f6341468480a7032233743d780a5031a2f745e68ba7022a30f20c6c38506fa0bec6828d090bf21e5463d8d5f183e04249688e6d031a2e3a66ec79b0f2a087c34040a7870a0df417d804b1a0a342404487970f2a029c05487af19ba2f845d38bdd179a1cd408a8e709a131e5c3ca87549a0b1e5c3ca85d50b9a1d4c2a84cdd870a0df417d87970f2a33743aa8c7a99bb05bc3cb87950f16359c6af8c1f0ace0c643b1858706820424652c90d02aa1eb63d687f498f71e543d38c3d9cbe39c41778e6297bf1e6c3cb8bbb8bf2198a5c7c0750f321e546b2861d18f51e9e0878107187506463cd87990c1218fc1e383e9031b177c2ea84530f4e06440c693a2809f065c3cd8797009e17e4330841b15c11ebe3ca87af17752b8e17981fc95c31e6c3ca860f0cf51ebe3cb87951a1a34149c48cf2832f1e6c3cb939d072201342ef838f00920354002879b0f321e5c2fc93c3268a198c36785f9071e0e1410e93190bde065c57086130c2e4acc31887af277e240e75f8f3305463bb23d7c0750f321e546bd8ae3277a32a203ac79b0f2a17541c883850f5e01d40a68bde908705bc07c87e102711e9610e8662850f1e6c3cb866680eb1e5c3ca879b1b2e0c642b387991b2a1e2c1c5838500ea1e9448182871a921d8c9cb8d36906f180c1d74287830201d43d288370f2e1e543cd8d9706321e646ca82871a6e210c35693b6850f1ad4161828695c3002c0c6803c90871e6c3ca80750f4a240c3cb8d970632159c3c5876280eb1e543cd816f0f3236543ea8075171e143c16480f480eb1ebc3ca87990f3636542ef8391071e) (q (ReplayFast.packedGroup 6 0x31d469f86db1946187c6a84d418f321e5c6bc872b1ae534fe76c82231d8534f638186e89133221c46988989a77071c0d54ca78a96109a650c7970f2a15243a84c838f361e643cb8c69034a0a8c36d8ca71942320c3958ef691d3232447448ff919223fa62bc79918ad327e3cb8795070a0df417e82fb0a9e1d42637c1bb1009316694d92fc98af315c6378c590c363132641cc9f0c36320a683cd810bda4e4267eced304463afa1c8c3910bbe0e3c03880d499f711746e54cf383161fde2f3937f0fed218e43181ac99e34a444284cef909e0e7a675c6490a5e105a47ed2a111f9315e3cd879918ad01d603a8dd885ff4da417f4ca380ea1e6c3cc8ca30e5a31d46b086211a9d328e3cd87990f2e328a654c81d077901d63cc879500ea4efc654861f1af531be30e861f19f9315e6838c570c4233ea633c54b09711cee0ac80ee8c6317a43cd87970f2a33cc678872b19de106433042ff99d636043188e0708f2109c2a582fe8e671ccc39d802c85ff0e141be82ff0c1a3b5c1c7838b0c223a9c3028ed31d520acc05382a318cd18c66758c6f0c6122e645c85e698d31e6c3cc8c691a8e34fc30e8d4098df11e41c2837d05fa364c308837d0c1a0e2c159838505fa18140538d8318ce31bc72e80db1d61319e30886051b0217b43cd87991a7634f430e939118cd31c601a80ae98df183c30686110c0a36042f680072722369c63a81c3038e31bc1518e83001636da637cea10016373a318c6110c1e18343028e1f0c62384a634c79b0f3231bc638861b18d118c67018e251c4e1e6c3cc838b070a0df417e8e0f05660a8c1778d3b1a7a18c430e861b0db21faa681d2db035533ae6c085ed0bd21e6c3cb85df0baa0e3c1c286610cc6001c03c845300260872654c7990f2a4efc65448758f321e5443a8d030db61b646754d038f2a1e6443a86310dba340a6fac159016537661c5837d0566240c3184dcba5de06b20c8cf3703223c3a6c9cd810bda0e442ea838502b2001c6c980ae9b8f4b6c0d648bd917a179a45ac8b50bcd364e9b5812a9aeb133c1de4ca39b26328c3108d749b4f36042f685df0bb60ffc97284069b331cf439a802c9b2f08043314d958e721cc40164d91885210526c7c64d258936361e9839a9b0f02340478c069b0336046c38d7c9b17179c95483b89b13113c3304d7d8bbe17346be860f0905361e0248e2a9b0b308c56b4d81809a38aa6bec79b0f2a0e3c1be86810cf635de308823681f305bc16280f89a03006c1228053274133b612c80d490eb33b443a8d00880b12b413080d68807100c2ec84049acb00240a34d63894615ac2f1468d8f261a326afc4ab01a934e6120868a9a6f1b2c2b9877099bf1e5c16b86c50e4105360bb814c99570c643b04ca58ab21e3c2c3816d061a1cd408a8337194a1d8263dc00d0bea4ec261fc5fb07592f862fd83b097ab144c2ce849d0bc52e4631a863700792b961cb848f08692b8608a873504c645d2450c505072e0f7a436c16f0616043c09c47f582a614cc45087f48f93140c07a478b82e601542b2813c87e705bc18a805302790e9e3c7855f0d721d8a143c27d220103de2e287c901e900be0238420805b00b401780f7008630fa017c02f001e0fca016c02f005a1e5c3ca838f070a0a1c1d3800b043a34dc66f8e9d1bea081c76a43a78baa177c0178bd508a603dc0258c3e850f1e5c3cd838f070a0e9c1438adf04390e9e2ef802f01ee175422983a708e62b821d3c7950f2e177c1c7839101b22b94436802f81ee1e5c3cd8799071e0e1401783a7187e010c3c585f507f219140f387a48f1703dc1d38c3f008637640168e530f2e1e542ea8049070a0e440a58be1005e1e2c3cc8d990bbe176c1c7838b01b204046d38ae51722006400d805500a632ac6be8d8519be4d2c98c8c7a874f00b43cb87950f3236641c885df0bb60e3c1c58385001a004400980d9052e04045728d391722394c6d386b70036362c1d38d7c987f1e5c3ca8a85000d1fae40681aa805f1e5c3ca87991b322a1403a85df0bb630fc3f58e4b0c3618746be8cab005e101a682c013000d1fae61f80f701121e5c3ca87991b3201d41c885df0bb617541c280430092052c5f0816f1c96186c30e8d7d1956101c01a80171abe00dc5728b9109320b24287937d01791f6e2fd83ae8f171e6c3cc860907d24eca323c647073916de10e84530ccd0fce0168d371ca503de2db80f70f2e1e543cc879b0722177c1c7878b15ca035c1f98c3f0c121faa3c5c0f70fb60fcc3cb87950fb6005c03a849901ee0ecc3cc8d990f1635f430d850b07c2358c43543f387e630fa3edc7970f2a2a143ed800f27b930fe01687970f2a1e646cc8e570d1f184c95a40f78f2e1e541c885df071e03dc06b8ae50d1e1f6a468c6050c7d21b63cd87990bb610044368d7d1b7617dc973486d8bb6177c200879b0f32341432285f127691f6e6ec8da7016e37e2347c0f70f2e1e5454283910b9a0df43ed8c3f02d21a3c9b947db8f2e1e5402885df071e0e4407b80d715ca1e646cc80750bb617341c5810117221f6c1ca886d1afa101c2fa8df9011a3624970848290db143c24c824d02e6186c00d80bf07c61f363e6884d10d91f6e3ca879707220e2c2ed81011722177c2008d7d0036369a347c02d0f2e1e542ef85db0022003c2008d371b9635f207bc7950f2e) (ReplayFast.packedGroup 6 0x18a29dbc7030d7931be637819d276b080494c53b3a53e179c439881d1a014ec64748808a72f182c9cb53aba10e0f547a953a3840207f29cfc45d08254e761ea8f82a72f076c0da5323a6461de29c8c2d303e50a2614493c0a5734ae443b52b387f24aca043c4ef26ce0f2424e8086a71f12ec25b43f180120352043c3c909720fc42a04083810e00040415389801200fa9c2c2d10e414dfe27784b4a6fb11ac1f683c6a6d70f340dd875c9a031174680479f8f3e1fea680cd0107714d8629384291b254d7e27584b8a6bb038425c535ba53e179c4398857082a4d5e2939356a6b3133c1dd5357896e4d2e25d839ea68b132c1d747f58b0e1fd299cc54d096d4cce22a9366a65713bc1e453218bfe132c1d8531d899e12d298dc4cf19454c66320863d05b61c82986c1c31e8d150629c85410bc54bae28984b4a5cf00441d652e5898e12da970d2cf25694b7626584b4a5a3179c22e8ca8a59b20741dd46eb8ee61baa962c12d02ee05042f152c18be617ba95fc075103d4af6183884aa5731e8c0fd52b58382061a959c00d26394ac62938416a5574cdc48a52a9844606b214ec2a5053a212a950c887114d4a5e9d283baa51714543904f3784fa062a787c5f50bdd3bce15982cf01d13bb694f8223254a07ea763c1c110093b0e1e983ba9d83088c0fd4df59bea1de275bc3db07753ac60dd819c9d530a640dd81b69d430f747c04e9d83b20662741c7030d7d39c60bc817501d139b622e92bf0825398e0248e5f82b202b217cc2f705f134e63018d389cbb129c06b42f985f20e4a72bc57b1ca70cb40a64e4b8c2208b40ea81b49c7f02dc02d4e3184ee1b4a715ce851095389e0e681869c4b08cc0da4e1f837206dc10f81bb03f6384e96e81869c1f4ae42094e078f46061c701c1fb1bfb06ec10f81b49bf31c0c45a88e50dd137d645689189acf180c1d84d498c06004c1d84cdd82fa337269cc0130341340620983cd08520eb263cc17d18f10fae1f5803a99bb003c9b94cab8ee61b92653c45d07792b96345939b114d244619f932a8feb05b43fa490582de4d6247dc16f266523e624b8d0091e705bc66e48dd8a12359a3d7c16f0f5d236602092ea91a7013465340f98a1203e2464c7931a711f9e3c887e69143123c45047c982e21f22460c55d15c922fe3c78caa915f1e446a448a382de4ee244fc79926bd21363cc931a8e131e4438447078f221c1a09dc16f027504e60b78138826b05bc09a413782de04da09ec16f02791dde3c687768ef31e343bc47758f1a1dd205cc17301711c163c88704817f05cc05f40bb82e602ea344c7930d111a1e3c9868681eb05c407a475f8f1e1d7a3b1c78f0ec51d863c787608d171e4c34547d3909a1f4a417c84d105d1fa642687e8911322bc44f486b915e222241fc8af10d51fce45787f2906b20fc41a47bb907e1eea3dbc83f0f6d1ee645187b88f6b228c3da488791a6221a43ec8d310f920b6469882c904f234c41347d191e61f4244bc8f3112d223e479888e90cf23cc43340dd920a037244ec905113921e64828878907b241441e489b9222226a45dc8c911b922c647d88c08f6723ec3d948ab91f22362454c8f9117d179e45d85e68b8b22c42e248a791561712452c8a90b89212645385c4908f22942e2437390920dca3e7c84706e503763e780dc8fa31f4406e47d38fa603726ecc79b00821e5433d415382da054a0aac16d02a902f60b980bc82af05b40ab4d6582ee359269bc7971a6d373e3cc932099db05ec6764d5f82f6357a41bc013106d0e9e18983a68eab05cc3aa486d8ab621b26dbc793259936c60ba93609b4f128c9a240d982f60362069c17b01a503460bd80d081af05ec06b414982ee052206ac17b01a9051e0bb8146828b05dc0a2414b82ee052a6c9c64d0829360e3c9928a820305e408041b582fe06d2392c7990e4906de0bf81b6837305fc0dc41b382fe06ca391c7990e451c863cc87208e3f1e6438f471d8f321c720cec17d0339067e0be819e833305f40cc419b82fa066a0d0c17d034105a60ba81688f131e543c447718f2e1dc2202c17b080901ee194807a902723cc4094d818d0a115433f484b86e6171499c884a908321041b94d7d86e621344254d7382b202ba6b0c043018202026a7c1c30355351e0248df49a8b12ec1ce4d419b7e01043cd87990c7e4eac9da482b922220aa69fc85d0ff1341e3fb8186916722cc2f34cfda582105c29384b9099e4aaa651c5270971327e6a283ba9907009c0564c75a57a105a634c3d318af352c1dc4b8f9a8a0e6a481c15926f521d600493728f830104958418584fa0612318c0410f321e5437d86f90532133c6e542ffa61a06b203ac8a30f8101061c7838b0bda360402080750c12185c9c740758c2201d430c82fe87233b3476983d31d910bfe68380418c2201043078075871e0df417f8089046e1e6c3ca838b0c0a183434080751d7e33f478c8903056611546e584cf10e901060208075871e0df417f8089046e1e6c3ca860d0d0235f476b8ec11de6327c65082231e760bbc31840418c1e1b5c1be838b056618641c782ff011208dc6c08d7d193e32845c780a718ce152c21281330262369c070839100ea315c6348c83008234fc36d8eb71b620f6c6a04b8f85fe022430c86d71afa328464f837d07160acc1c782370f322e3c6d38c5718d2)))) (q (q (ReplayFast.packedGroup 6 0x2b7c6a0840103ce37649bc866308aa10a41008c730eba39dc46c8e9098e7350477f88d91d692b7e639842915be36fc2f8879b00821e6431f81bb014e1e5c6aa8663040235ec6a9875d0c9a3a526bdcf010c9a3b226aacc7308521e643cd80410be218fca078adf035e36fc3cb8d551d923a2c6cb8e1e9aab1e643cd80410be218fc56f8dbf03761e5c6cb8d549af31a842f34d55a81e087c6a992f903f5354e3ae8e7a8f83193494c402d8f8200b20c7c64d031d35460e1818725a606a2650d2f1118d0646a07821f0f361e5c32688bd1ab21e8ca18402d805a4da40c887331e71064601693691e760644a07821f0f361e5c3508ed90c9a4a7c95281fb0402199c2148bdf1ab12f7632692a68dcf17e42f74191814e00b49b48f2a805b1b9c016864b0bf60e540c8940f043e1e6c3cb93b50cc517562148201031f4ae4209402d805a176c2ef861907fe503c0c78bdd000e1c9c05380410f361e542ea85cd0b6e01142a8867b077e12e256fd40f00821e6c3ca838f06fa2b7c11b4bdd80821e6c3ca928f15bf11fc33d418f8bb6177c1ff80a726e2063a0c8c6a303211b9e0168ed70dce3b5435385f926f210a43ca80410f3619ec22a80a71d9e19246ac46e78d4e029c7678649281e01043cd87950bbe173438186e70cf6115456f823309060efc0538ecf0c924a7c45c88731176105c293872b27be1aea56fc455071e0df411b847f0bce50ec76646e78e06503c020879b0f2a0e3c1be88b90bce22d4474881d11621b9c3148299037619ec22a8adf046e11fc1dc8ecc95bf01040db45b7814e1e6c3cb85df0baa114c56f85b68e6717e40208bdd0bdd00b601687a50bf601042f741918d4e0642016c0a70e6600b43538ca11d9e3b2476a86490bf21e643cb942b0d99328632580a7281e087c45985e7117a4adc96187a319423c047938d890f361e5c33393c3085212ec1cc4ca18c96503c10f879b0f2e07ec0ff82011b323644333402d814e503c10f8f291dae19245ef93a31b2a00b497a4bdf80821e6c3ca8bde8e67029c020879b0f2a1a8c3998f291dae19249d18bdf88aa19ea399c6a3281e087c3cc87970f2a1c0c6bc8d7b0e521cb445e87a303fe0e3c1c5838506fa38e2053cef128264b8c65080a717be1ccc6ec4bdf8722192c74d47339de20e141be8ca105fa029c2ed85df25c6504c1ff87970f2a2f7c3998d550e52354a5efc4551de232846f48ef71e3a0ee442d92cf256e50d45ef879b0f2e199c33082010bfa3cdc75240a79bda32845ef8ef128264b8c6f48df30bb6177c1ff8e9b1dee1a9445992b7014e1c0c79d85e7103a3c7402087990f2a4d6437c40a7870a0df417e87991aa2029c026854b286a10926f9cca11e6937b65ef86a325c63bc4a09940f043e1e6c3cb8ded0bfa19843318429040250526f6cbdf0d4637a49718ef12826503c10f879b0f2e3c443338429088e508c45992b7073637b46f982072829508e1c893809e232f7c351872725c63bc4a0986ad281e0e3c1c2821d283211547888ecd0722508a788c201043e4a62785c3d31b1537a69718bdf281e087c3cd87971d9237a433382011e16328478886a325313c2e764864b287937a678592e31d163bc4a098ec917be503c10f8429088e37a41039437287b328478854379d921a8c32594148dcb1c0c3724f1b899a12d2785c04128213bc6020879b0f2a11c433d4bdf9bb211c46ec845525c650dc5ef8f0b28263c6c76a8f2f07a6192c7788d8aa87720741dc4ef18d563bc2a1bd43717bf1e5c3cd85f90cc2111c5ef8041071e0e14a1cd411043950de6508f38a86b10a41cd4d3d8d4234f29bfc4bb26fd384e70981fca867010c9c9c17d272550c60fd941f8402507a0c7c79b0f2e177c2ed85d508a616dc0c78666a85f2b44424542d9b6e23c43aa542b897650a6427839ca5934b2440f468f8d1e3cca9d1c5e7258622f43d1879b0f2e356420b84291b324e8c33341958dce23a445c418f831e002c0ca8408a84f19346ac5425916a22c431452f3a5e6104aa11ced91daa1a8c6c5542182fe20826c4c20103f51e962fd879b0f2e36243d2541f8852199aa0ed39b122d1e963cd8797071e0e140be87a4a83707640da4e9b9e3a3c441e98f34805b1cbc39b802c979b2f341ce4e87899e4b322dbc79b0f2e177c2ea838f070a16da6f9c38f07160e141be8e9b1d0e0f4c7484ded871e0e2c1c2837d1be637b41e98de6a833011c2238422a82f221c48b5415a53e179c952885703f63b241c8839aa8274b8c020879b0f321e5c2ef85db071e0e142f8863d0cc6198431f8401088e079c10e4d07840e341a971c5fb25c52e3e1e98b8f077150460be85fd0bdd503e020879b0f2a19f20cac5f1032950361688722a817094c06a887501ad0da60b988a7114a1ea43eb80bd06d2013aa04c51d0a2e12d2a03c5690aa1501600983aca8070d540b454018a3214441e153ff8e0618929fec3cd0c814fee1a793f9859e0aca9fbc0b3015e094c06c53f5801606829f9c3cd07914fc6568934098df088c63753ef821e01729f6c08f01794fae15181aaa7d30d2c17d53e7899e4f9625d84b4a7c718142f753e1899e4f7e25d84b2a7bb133c9e9c54d09713ac61008eb0a78f4f1c8f653c987020e1c14853c781b645329e0c31b05f54efe2a6929ca77b0c8c1278392a777183c1e353b98e06) (ReplayFast.packedGroup 6 0x6243fc885d076e13bc7224b7982ea05dc0bc8af3161204145bc5465811637da5bcc17902ee2bcc00081751c5204b4a32856116f151960bc817516ee518e25880e896f305d40bb80011baa38a4096854d001e0e241c185d702f2518c35682970ee22d6435c8b78a8c712ec0bc817715e604dc3f287a90fc6223c3ef93cf1c5205d45848001097e16b42de84b528c605541af80baa8c705d40bb812d0a9605e458485cf0bc202240468b7509de120aa30c3190ebd39ee73d813ca8bf13c4159545d82f205d4073545b802237526dec3dd07a636f2a2cc2cf036d503e250940ea8af0b4c16581b6a87b0f74381839d287a18a2a2ac00f04320682a29c04902b2240c09594518ade0532a27c5f127c5513616585fd033d512e01f80390a2612ac1c954498592143c3e3c04f0f8e02f2a23c08b0682055aa22c42b085a2292a21c2cd04a206bc0f954418a3214441e4543f842e084c1814d37864e34daa1ec857118950ee0258473084550de56888109c4b184471254318c2a17baa15c47908450e1615681b881a3392c068402d8c22002c0ec81912836392c0cf8231070a00b2a11c4ab01ad507e0ec800b0bee182c9cb819f032250560db834f059600b297cc603033d0e16005838505aa0b3c97c819e870b00e46af8384a8270d642d38168a6573a74165932aa81f094c05180d4a7ab16643a78788a787168c9dec3530f11359e00986031ace1094a0285190b2e15a424e8392a583165496053b58b42500a9d6c57902994e8e0d082d303394de61ee839aa6e302dc010536980160764999534f8c2208cc0dc534da4920f5491f53498ae20e4a999c19d0646067a995c19103b24be62f481b69d3b002c74e52f58df61bfc28a8724a5db0b6c31981f4a5cf0b640734f279e4e18a2971c5970b3a12e2970c54909714b4e0f081b4a58b14dc1c952c18a26358a95cc2d10dce1c9294cc56b08a54a3e18f812302913cee2d285a70d053ce641588229e6b095c18e83029e6705ec0bc800b03b200e2797c2fd02553cae97088029e53198c33283270aee1dc2793c81d11893c862888f1d8b3a0e4a78cc60d0efa1be2788c85d0f664a441dd80230356133c078829901d93c262a484249e034a4442e83bb0dba06aa77fc32902913bde33d80a30cf93bc637a93849dd314543914ed98c0a4b0276bc4f10969213616d884c9dab0ccc15b93409da7159c5689305104a1d8409d82f3041d3b3e2b380591d9b04ec3d387609d93091c3454ebf8b3e0d4c37b87889d6b10fc2114ea98a460b740804baf975e015402c8ac2975f2ebc02b8aa29d4b098406c4ca1838e18a465081aa9d37144c29080ec9d2b00240a64e91820231ec26684f10ad212e2745c35d06b604d473dc7e101e939de29187249c3f17b42f5863e9be7152425b4ded889e4b9a6f4c6910c0a37641ab867a9bb31814348867e9b7f15ac2b884b69b771a443324445808e1114211402d805a4ef2043c02d010d366601692c48a8300b42a042f9805a0be26b1c02d1ac52f560168bd487cf00b41f34d97805a4d222f1c02d26990e4e01685e2860700b41c9430185de0bcc85c429586020dd41814293852a0dfc1494d958852364622a84228f2f1e5c61c479f8f3e062a6c4c201271935ee42b88de91fb23f43a24d73a75a0e726b0c593068a4d3a6aec3450ef1355e2c9834510952f4e5e98c2d020e355a6aac54d02592ff65ca8bfd021e2fc26a9c08d0116063a6a0c75102521d4a682c13b0eaa31ce3d487e48dd322c447286291d521ba260fc2c90a1e1c1c47ac68d273623d25efc1c703512f6e009819c979b11549654adf85e607fa46cc68d11e202f23e6c2ef254d1e960248d728f371a9c2f3479989f20aca3cbcd5d020e2f6a3cac1af01cd1cce0048d608d1f1f341f046318fee06222efc42f1ab1176e99984168bab22a445945cd83821faa2dbc04d0a9610921d1c1ff257e025a1c8c72b183d0e3e00d93a08717117497943858016076401f419180160e12053c7df279e054a016c0a7005a1e5c3ca819125da3caa1bec2a31b9506460c880a7005a1a8c3998f268323029c0168ecf0c964a7c95280a7005a3b3c325940f043e3ba4054c2ef03fd01060e181a8805b02a4020802d079a4caa054c191005a02a42fe85fb1b7616dc0048dd9032200b41e680a7281e177c2e6838f0716120c051837d03da00f2054c0a906fa37621c2c1d903390df605385df0b9a4f5424140a9832200b4a07821f0f361e5c1c7838506fa08dc6ec93790cc6115405484290402063c1c887a5089e341410e4191805a0f34020879b0f3217c431e402da81e01043cd87990f2e0e3c1c2837d032217ec016863d0f4a198c330844f074608746df82371bb202a4003402d805a029c79081910bf63b4c3268dd926f211542148413014e00b4790864d032217eca07821f0f361e5c43b87a31b2e07ea0c8cbdf0c62029c01685db1e423b4c2ea81911e5d18c6053802d0bb63c84769868f10a63c243cc87970bf22f320c8c63103211a3e326940f043e1e6c3cb92a510e607eca0f84128c631a8434745d5805a176c76980a71e42503c10f85df0b9a3c645ef85d50bf23cbc6ec848304663afc3188f330d4206422eac02d0bb63b4c0538f210c9a503c10f879b0f2e198c2ea86608bb7503c10f80410f361e643cb85df0bb617c431f863d0376)) (q (ReplayFast.packedGroup 6 0x20ea082c12f02ea0414a3981070b5a16d41c8835d05d651ec5ec850f031a1e5ca3a88bf120e1f5c027812f020a041c0ba817b156a51cc2d685b507220d74175818d28ea1e5c45f890b1742309c484939b066a301c1998c15002e00645f694430c3218e46db8bd6831b04bc0829473020e16b42da839128f62f64287817502ee0ce40c68335180e0ccc60a82e702f62ad4185816b109a2f5c24c8bd317fa197c61680550aca307446a87cb10fe22b405d843308be19e46174c1d82f605d455a8c138932523a5e9c49900a6083c41488250f96233405f868d002e006430c944317d921360ba817b156a05dc32a8657185a020c02a8ddc8b6b05ec0ba812f020a041c55a81770f261e3c5eb8c390caa195c616808300aa366a2d6c17b02ea04bc0828107156a09345eb8177048a2ff4329823f180e267c33785ee872305d40978105020e267c185947302d605dc1c185d7072216b42da85030a12143c2868c3318622f64613947d109a06346be94770e4e51bc3618770872305d40978105020e267ca39817707220aec16482c1182a2f646099479031a2f4c3cb947528de22fc4858901121e30742c58c330dea356c66f8bd6983b05ec0ba812f020a041c55a816b115a12643bb8bd70dae356a5e9c3830bae1b143ac8770872305ec0ba812f020a041c55a830b28e617740b581770bc21f3c6be934106e64e6c486930527b22e846138c1d1da60e4442594750aca15845e9804f1862195400b83a117ae102430c8c34872304bc082810702ea05ec55a830b0b561a2c5eb93010f2e1d841c886710ce6361c617530182f605d40978105020e2ad40bb865707e62ff2769c16b020a0c2c9a08c1d0f9e4e6c3d4817b02ea04bc0838ab502ee02ec029805517fa2f4c32c948f17ad30760bd8175025e04140838ab5061605dc249849917a62f5c32a86590f2e2ff40298ed2820b04bc0ba8105183930d6126849926012f5e0ba817717ae041c61a4d5b8bba0e24348872297b304bc5ec8d5a8f2f04bc0ba81770f2d2f660ba817717b11ba638186e8a937181478748e39156238aa4cd29104da06b2a4bc4f10971525634886050cf9524e23c8426a9231b6c6e54d77871a0dec6bb548f849a1a2aa46c7a702752b96126849915c9522e0238447084904be0ba8177025e38a2a44c4cb096d521e0ba817b015952160f3819ca90717cc385863ca903117461dc223031d0e461c887350e5a30ea1c8c391183951fe56887609abb164c6ae4ba1a7b214345d0484d8bba05d416282c117da304c364884ca8ef17741c48175123624343bb86d70e421ab43619476a8fb17741c486ed0e463b64390547b82ea267c0bb833306723054a3c818c99bf05d4083817b156a0c2c2ee838919be1c8c9c2947518721864356875f12124e6c6db54798bba0e2437787231db24e12a3bc75f18712e8600d804e907704445d042a7908220ec1534c37914a225c26b4bd997b2041c61b5475820e159c61c547382ea05dc0bc8b13020e2beaa38c7a90f9d51be0ba81770e7a1cb43cb546da8820e4a77fc56f1dfd4a5e10381869d7717b49b24b9b82de05cc0b68a9d00662e6a6e1c3d3252d36b675d8dc3038636b275dc1c1039a3aea729c5731ca551ae08e94698ade052a9c4c0d52712035aa33c25901b1519621f8424a8bb0ac49a7545b879212741e5479f8bca1e7aa23c3230519500667684a1095a1a029bac32b049e08726a5cd4b076d3c86212849b084d3a2e3b287569cf700341d54e3387ba073471386271c5f22c43fc4d9d80024dd261ec5a70f1130ae36682d70da930a624d8dbf09723c8425b4c258736103c1dc4bb78a7e13b41c9940109692ea626f84b296f300249574adb9d6a165c2124799871205d41bd817901ce1e640744aa38efa4dda3cac29901d51d760bd8179001200ea37bc17b02ea11cc0574365879a00ea1adc1c10eb9069e0ba81791879054676583d51b65029e053813881e705ec0ba80f3156205e454a8177154600041bd8e7102a212c456c85610a12039c0d383650dee054c714859302560d6c56e46f782f605d45588177020a2a8a1b2c7ed0fde4c143eb813d06ca03d21adc6f727a9069e1ad835d1cf505460bd8175156205dc551812d15b6042471441378b260d140aa40f39baa0024007945b00020e241c1838d06f636946ce8e411c5e2de400c879501e616d42ad85611ae6191c1608311048a04dc0828e8b11f504de0ba8179184e518c61240f380023754007800916f21e546d2801907060e241c6837b1c5e516c079813702ea39042ee85d70a12143c6b98647184a30a418883f3099a1b0c0cb86ad1856242c3b140f380023754007800916f21e546d2801928b639041c18389071a0dec7178d9d02ea05ac0bb8179175216b42de850901e60e746b9864710a20c4412283f301d2039c94887df0fca065c14c93cf0f520dcca2380bb068a05440d38e291c6604b409582b109624f546b84ba980023754007800916f21e546d2801928cd1e566d28019071205d40bb838d02f22ea40f5879502ee05d45cd817b015a51945db41379baa00246d28b7900320e0c1c4800f071a36740ba816b28ce2f9c0f5945d035e300411f8e3d051a036c60581371d160b041888e34a8cf0e0c1c4838d06f638bc0ba8179020a04dc74587df0fc603a49e787d7099e054c07a85910582) (q (ReplayFast.packedGroup 6 0xb8414a92c50ce606e40da8299037606243fe92cf106222cc13a906a8fdb0aa497381b6861b17c42f484b7159e4c7418693390a761e2485686930cf50c3625b8acf0be217a40b48c0f061a2fb414a867b0a721a4c856430d896e2b3c69685911a2e0cdc0ab87ed0fe22b4498288871a62154c2b6856f1a662f0c1868107027534c668b8d2d096e17c41ca8f1b215a1c9c6988485089a1d242308d271a6610b41868760a663522c29b843b096242b298ec5e9046206e41a98682a603171c2e484cca5ab174c2ec84cc865f086c19752c58bd219ec32787508ca7194432980829a6317a433d864f0ea508b62f48695045a19fa567c59709061a4c2508d31111a2b3a856c39507fe0e4c3ae8d1d1b7a3872855d03f20c2370c82150a180fe0ca40405083896a420c25c509f872a17a4277929d096a5104841509b84a6035a360c6c12089420e2b484cca0ef0c74041507590b20e7a0d9c299036541be27886fc9e3715442e485951e3541b610d8215060541ae845864d20f1388696792b7115606241ce86210d7d1aee3be86fa8bb70f541ce420fa662083a1ccc5690ae210920fcc1f907324dfc81f41f98bb60e6481a81f90bd21aec8358e2120d941ae0fc90350bb60e6435d906f20ea13bc83550758bd2380483650738a361c72837c5e91c4641b69b384ef253a11ac23d84b50ad251b2835c5e907920f341ce885110ae22c42f3906b20da19342f89080a0db17c4851506b83864ee25dbc64d082d1aee836909b213e42842f8909d03861c0c83e864d117222f445a8cef1176200445884290d76061c9ff875b04021a143334855a76234f22edc399176e40fa1ccd03503f20e642ed84bb263a2154830d0410c9a40e242ac4bb0bce207496183bb072e12dc29384152081176e25d8df7087612d425b859509be4b1221dc04708ce10ec21145ad89be12d21ccc5db0be2215482383992156070c1e9839d10a222c45eb43998be241dc830864d2102070c1e98d7320d6191c1cc8281054a16b2830c5e7116a215c458839d20c20f547ad85eb215921562f880472832115462b83d507a621547ad506183863ce61e993b89d230f546a648558bd64e9a360c27d2075176e83a90730be241c41e9839d10aa22ec79c8cde89f3152478483c39852109a0fcc3c30d8241840fc903f09763a420fcc5f10bd617a42ed903f03f213e484186490c9a42149858f1920cf4ae4831c51b0969214e2b4839283f3428c83f81c309da419c428885910ae4a4440085e7008207e40c345db8bd241bc83684ed20ce214c43990690c9a12e429385daa0c3418c83084ed27ca417432690838bce215c833c5e927e60e72780c4f907913a4627684b48d830f0c2f886c1214a42ac841864d20ce4b52360c5f107861b047808e9126014e1e0c486b70c514df60e1827d03114c0683b92d50c9a42040e183d320d635cc1cc864705020cec2d652d58bd6179c42b839d07aa0f4c7ad90ada11a036c43a9054a0ef428c83f81c307a641ac323839d03f2213a780c5f120c6419482e864d1b86133c9f285f11e0141ae1e9804119e20e72360c6c120b5419e25d84b51d9f133c6e146c18be241ac13e8e9120e20f4c767839d0efa21542f4883111761b0435f875b0e021d4c37d82e1053209d279cc27d20d53c06832864d1d053b56324864d21093b4e45d87fc9d9f41bc83b90710c923a0e1e9942887873a0c1e19419291611c42a580db20a10f0e70583c321113a0e7678ded1d06420c857864b0bce20742f894191da642aa752c2ef03f93a0e76a84470be25064a45845508ce11d4780827d1d0612ec6fb85371d493a0e2f88f391d0635ce0e183d31ae53ce622a85e9117222f42f388bb1002207436086bf03160ef43ad87010402133c37c86710ccd3c0683c9093211a192c7854ef1a6b212d276ad05d20ce192c2f3881d0be250648328ed388aa4b52767d06b088e16dc06d904c9d4b0e4c26e84b49d2312ec76b4e83a102192c8564e77a582109a6f6c54929152ede2389418888b095411b43c3808e17a423884ed0786108c2228427094618345db4ddd8c9a31ba2d6c23b0b591ba635086e89aaf1e346ab49118f1a244261ac17318692b960b98ae49b3714747484d6182da3582043c609010d36660228d9887230ccc1c840d181a200b6799802c9b0f0c1c76a4d679ace108a6adc6a1276d337e3508e8291f3143447c48f3863223ca31fc6050c7d2236126888c987b18343734c39859a513256dc43f15b50c5e18b8ece8f5f1e3c3d7412f8a1e04ba619c607290507c62b3946083df07c41c381ee882719342094c318c1e4df245fc567117d228e2b388a2913f0b6c44f445f8bfa117a37bc04b0ded30be2fe9454985b0d6461e4c279e66507a60ec2dd1ced305628a8ef0980f12b47524bfd8bf637b25f6c34d27a92f66301940497af0f4c5e9cf010c512f261ee839c87330f4c0d5880b2522207442b88b50772103c1cc4ba1894203525ccc17f270d18fe348863e911b126405d88f1291d213630a82b1037120ee285861b0e0d1e5e2b687708b6b093c11b45ad844e3ce4107445f801e08640ce4391860e0adc3e7435d84a20d3c0d78236831b0e1c1c0828c825f0b243834105825e041408b8105025e04340c642eb809e130444687d4831b04bc082817502ee044c5cc410582ee04145e4812f02ea) (ReplayFast.packedGroup 6 0x51c2ba953480cf05cc0b68e591566019c2bc800900ca2aa471b8f1d065e0dd41c08aaf03ee2aac74ed4ed046d39660b9816d1cb254bc5574e5980ca002458d8e3702da05cc55481f715560d7455382cf1cb20c9455681992a8d3966214816b2a2a05242bd866680cb05cc0b683291cb224840a2800900ca001a58dc17102e605b45448b1b1cb30ca403795430ba6052a58dc17302da05c45448e370b860dbc1b583610b6605ac00b8b012a5e2c1c0fb8b0306ba0d3c129823715fe068c9958303064a2c140c181cf10263a7472c8915119e0bcc3bc8ec9163619cc58a532b82da05c45808e3705964cac5829547830639641768e7caa8b0c7c17d554380de33b2aa0c1f71605546e038951a87e3030406683f0aa7f04742b7953d9aca001aa9dc039059a54b2a9cc5d302990fc61a881690b960fc40034bc7978e1c22a9bc57b0299545e2569516aa6b038c0a395338ade12caa96c3290606095ca965531823654be18f8e3aaa5b096401c552b865201940a2552989e24f4a58bc17102da2c5c5825527864a0532a92c4c9096d22460b8816f02e605b45738025153920e60e183d3171e0ee462b885b10ca157496788a925e2062431481ab061e0af428386b704ca0a1441c8891097d548e9cd88c8aa430d040aa4acf85962b3a1c2c6951e5108c61188384a5f3004c97c550987325422a8fc56b08321542a8ec5fd0cc521061838840aa3715e40a54841857e2102a8cc82f1235545e13080d4aa2b0d3c12a8302aa27147c38e55118daa1b3428f82d70e45543e08080e6a9b717c4a6d550d8be21a44a85c6650cc20cac2b9877087870f0c21255098a2208b2a83c5690a2216541c9550589420f1aa81c6cd064e0a32a7ad4f5075d54060bf94ff8a2a1c34a7e4415885e1052a7ec71b0a4603b407494fb86a20acaa7cc29505fa0d2c09654f78b3e1d62a7ac3b1258212daa79c599097153c64fd89ff076a280a9a4c17f21b94c661d783ad0a224d22769c5eb0bda4c6235eced30d7953be0be8292a9db05fc0034f8785de3e1aa75c04d227117361ea85cc9223162c4884ae58f262b9261ac793186935863c68d60a86305fca1846e58d421b92479c78f11e52b8e3258ae2a9d305fc43a4adf8c962b7a31fc5f10c7d0fae00683ea8a9f01342a7544d809a5132780c6131e0111ce0258472a9cf1f2c05d54e5863a0beaa71c7650ea14dc61ee81cd26e111ce23985ed000d49d62fb92748def182c0f081b6833f079c005819e88e7012c23986f6a9c305fc9eb54df8eca19a2a6ec2a32551536e348863ca9b30f4c92d54d78cc219ac3a853fd90ba4a441dc93fd035153561008668a82b1e343c78742a4eb182ca0a5225a44a49d4326922aa44b192c3249224a9a71d9433054d184ba035aa67c6910c814ff60dd93fca99b0b3415954cb807e00ec12e81eca993080433254c78eca1b52a2bc21f1bb150ee0ed819ca83f15b4330541b84ee507c3695369912a136237bc3c70dee0f2a718c7011c613e661778f9883233ccc0c84e77a60e055c3d6c7ad12351bde37b84731cee50ea0ecc70b0df106469b4941b03b206440db819f049e0d3ca2b8302a98b0bbc8ab5415a72e076c0cf94150339530e90b86a724310a2e84986a3211d068614581a0a9831b5436694bf85ae3ba2a5ec3cd078950d61e69434a9770bb417891b0a9731a9c88454b78d521aac89a54b5a1de1aa487d54b3a37a1a9c8df54b1a1221a9c84951f9a3f21a9c8fb54afa2e652b63539174a44f17c491354ab8d424952a54c31f02894e56383939507c111462268450a94f17e484747e98bf2485223ec7e9112511b623e846d072552961118040a9471e9c45f454f8a9e1092a50c5f92495527e060807e83f307e47ed549d869e08daa47c2f12455520e2f8925098eb117463a8ca690f7220423043e387c6219c43d547d8be24302a3dc5f90be244aaa3cc5f1224535d622a8d74a8ef1df43ac547583864a5aa39c579028d5186a308760a8ab5154459546f8072357c01f48899112242a46bc1d1102f205c46b546d84fa43e2a30c901113614d2a2ad2b71b1951362a784269b2310a46c883b8a8871efc049541f8e0218a2a02d22322fa0bb492253f383720b340da53d583b238929dbc2ed03f9237618588dca763139478c53a787a63e529c3c1b503720b340fa537f8d521aac8ef536ba372071c8cb5331839a4e1a98ec5f11ee14c061ea83b8a15b00ec9b58038a1570f5462b509f84a60c0a78ec07d010215e40a4445188a20e4a78dc597280d3b5644686269cbb01f472e80849aaf3b54854864b20fd303e1928323181e0e04192832301ae01f2699c7b50ffd34c60b68d5683f30a4c0fc909f206a12ec25a84b71a62133c2f890aa9a6340fc2f88df72832152c29b854917aa40cc14a86c12086412481c83d305e6344a607c085094e01f2567c34706051fb61f7803a83f3427c0fc4653a5aa3662186c5e906190cbe18f8148861b136ca2084b4855b14bc956422d884e3c8478e41f983f20e542f585e9045a12e425a908325aa4c0428e80e901da0ac4156816927a6152c08e878909061a0c33d940b0ca508b60fc85f1206a1b041ca85eb09e2137c2759331061a12c496a84cd0906175c6df85750ae608b4197887501ae020c100818b259e4184459432fa63a08b42f481690fda0c0c10d832f0cce))))) (q (q (q (ReplayFast.packedGroup 6 0x9c6b280290aea15e41e280652a7e1084033406582e201944a28b4a902f0fc4090805f1c6e05c40b9814507020c7c196949d0a62226a0a2c02b01ca2abc1f8812100be0d4471b817102d651ac5448145060604645568199102e094c559c25100712abe090805f00560e1c1bf82cd28d62aac072946f155b026c74a4aab82b20512544c11b0289266e0cc8817902e001a4a2c17117ea07dc5a78b4d072e2d4a44dca8f151a07dc54943f18242017c015835102d60ca41f8952d02d600ac1a8805f02420ca41f8946b02e205cc1818259153216ec1b38e95028a15ec081811b15362a4c39a87611202226c55946d18bd219821f8c387043a002c61c412181be00aa02fc02b01be00240b8817300be0304021891d000d017e004802b06a238dc0b8816b024201bc02f80cd2a622514181813f03320fc4a768949293a1b424a2ce3700560484a98805f00de00240b88199000e4a3440bc9490da307dc4a5419992a2001a090c00900560d4471b817102d605cca9d8039151a0b341ae8a8f03ee2a4c08d85e3282605a412f85a50d01019e0b88b43167a2d0459d8b39081a0ed4789406582e207dc5b68b2516ae2dc45b78183133500ae0b8802b02da019c032804500122514003406782e205b40158067001630e40b98a8902422c0412c816b06520c0c1a9809d128a01949b294008243019c005816d02e200ac4a280651c6e06649aa8b07024255020ccc20100ce002c71b8c3902e605b40b8802b15122514032816b03320c9404e8b0303ee4d54583406782da05c4015894500ca38dc36881431602019c40b831f064a2c1c58281f7160604845558afe824304841ae48179c6e0194015816d02e21b440a18b0100ce25149aa8e3700ca00ac0b681710da2050c580806702e62a244a2816b160e07dc581809d059a205c5848d5f024304849bd4817879a00fa0a1c3290439019e0b6817102e62a240138aff00522c24006800102d6005c5fa881702860c7c1928b0702662c140fb8183160612cca078b15161a12b40338b0f2a0e2c441e2899b876a3a32033c17302da05c454483971616152c033481782e205b40b98a8900522c2474a93ad102d1b460b9816d02e200ac5448e37070209641298b01160607dc58386d1001a00a474a8bf5275a2c2440bc57516160e5c58746d180ca05b40b8802b128a4d52259c36f06d6187c6c1881703a502761a7909e80cf129c229402b80ce395c015802500ce019404e84b302da15d40a6838106523c74024853181aa545c253866689670274015802500ce0194071816d0a620534194898b024212ca298c0e32a65047e12c821c813b019c071811f064a0274a93411f840200ac0198031004a019c0718e3702da066408f831f1336302c6088c0903ee2ffca078c0d078a1b4208fc02b0062009410081990066019c0328e3702da05349d685d30aea39ec5fa8531000a047c024940b17ee2fc41cb8bf293370c7c100819902da266c5558be4933708040cc81f713362aae0c18e2c933705b45f38be317d6503c1e28be90da30ed46f582071d1900ae03380e3059e019471b817302da005c3688aab13360e04194831f065a0c945548aaf156e2ab455a800b00562a9c9e981831d460bbc73e4ab582da05cc5568aa9069e24842dd836f06d60d9c0909365156a0d7411b8735154e068c0c18b13839e50dc3b0488991121d7a090c121000d2ace2dd85b30e6a14ca4cdc34f02d605349d69515060615ec12786668da3019c0718e3702e605b43688329063e2aa40fb8aae8da3053404ed451013715d4259406780ca011400486d100ca0b3c033809b027e05ac06685e306060d3c0b68e37008a002443a952f03ee263204dc04500124caa033c06502e605b4037892110e901960b9816d00ca019c04d809d1336002406080ad1552087c12783291d91266e033809b013a05cc0b6814506522aa44c58025000d027604d817102e605b45448b0100de027204dc0650402026c1928149028a15e4399409b80ce019404d800901821b4204dc09b028d1b460b9816d1242001a04dc5752a6a026a298c20102da0094018803303320eac5fa85310da20e5c4cb80068da3266c0034531932a001a04dc06700ca38dc0b8817302da2a2458280c729522c1c0fb8b03069e503c04d86d10aea15e4587853116151b46033816d02e22514a9e453182da05c41968b19128a0e9c480889b2a7a05b40b8832d16322c342dd85b30ade2c4c20687350a61026e0b68171161a05cc544816b2a3651a40a583031616108458985750af60b4420686d1162e3c8a033c0651c6e05c40b9816d0086019c5598a8901362c0c0fb94a9160d2fde60b81f718012fd66f282071d092fce60d81f718092fc660181f718312ace03280431565019e032804302e605b40338aa9013b0ca40a24067aa56019404e80c7008605c40b68b01059e00cc2f1947302da2fc45f98bf702e22c04032804b0086000471b8bf500ce0bb40718bfb078a0ed476e4b1b8c060672033cddb1cd610bc61f8e6480cb2c6c033802500ca38dc72c805f019a3a7416785e302da4cac0fb952f9326001a995c16d1e3b262c0034e9d80ce396458d802500be033474e8ec9859e05ac0b68303069e3b2274ecb1b00ce009472c80cd00be05b41ba8e9d1d9326340034e59828a051c1c085d301a9019e58d80671567) (ReplayFast.packedGroup 6 0x71c6d1407982f605d403c43c1878203a22bcc223035101a610c806887c338f41adc0db1c5105466de8dc507aa3c5a03ccc2300f22b240488ab080f305ec0ba8d8480d301a403c81510852111c32e865907c105461ca85e10bae102c229807900d253b40a8427782f605d411980ac84d317742e78175070617841bd81051b320bea0a8c5d70bc20e54205845300f2196432f865d0432080421485cf06f617042da815108aa120c30782691cea39e461d8dfe84d308041c48383071a0dec2bc81eb04d23a9c6d9835b07ba0f343208ed084d319346c7841305c221bc08292cf256e149c0c5839f259612ec13b86b104d21b547774151872a17741c485e11bb219fc306860f0e460ffc3ae85c302a219342f981fd05c204142938d9325764ab443784bb259e4adc366818b07361ac46de8f2c8be7207c40c92a510ae4b3c94f839b073e062c3588dbd097609dc3698f2c8b8739d473c8dff29023a3a2e0c5d70bc20e54205845300d205ec0ba80af085217842eb83950816114c10c807900d2080422a847f290e087c0c78e790af205461c48383071a0dec6d98ea702a20d6a2bcc2010a610f861008e930a6253b41f0453585f60412298c17b02f242b21f0cdc11d260e241c681eb1d720d6c1e683dd07aa3c7c1f08f1489672f246bd8cde833f17dc0cf446387a635321f8c42f25750f863048640877f147c9c2436b8e463ba4831422b836e09440dc41dd83ba08ac0da43618ae61d42142c3ff080e00345f041d38a264a1a0e8c25d01b105ae24e8bd5077e0ffc20385ff001a4d0a0a2c2f3024f0bbc89d41258bee5212090c5110ae60e4a08cc045008e1542066c35101d9031e1938770814b163c3c6824d2651026e63b878880cb1d2c6164063856e098c14240618a160074310868f0179017e2068557109200ae44e8534805300a406f816f005605b40148173153a017c4b38b9b1122170c2d98061110a026c03280628137259c044846300c502661da846280c305b40b7802b002e00a402f8891173605cc54e80311726170c2e0836b266e219c04d8b9d00c202645d386d70dde2e943108706813705bc0b6896702e64f3454e406190ce4cdc015816f02da00a40b98a9d00622e4c02f8b9b01120b3c2e185c106d60d842d9801701321b5c9838917110e118c1da8b9f00c21bd43838ba4813301941f086190c422e94291940c80c74f345ce405f805200ac71b85c306de05bc0b9816d002e017c0318a9d173600c4a8b8b931746187c04c8b9d1742503c12c8b97172a026c40988cf0d19026e1b7836b03a2074c11182071ba1026630f816d02de170c2e0836f0d1a235441f83e100cb0ed403240938b860dbc1b085b30d1a019ea0e877880bf00a406f805f005200ac0b7817302da2a745cd896700622e4c03386190c3e18845d18ba50cda148c95c406782de00ac0b6802902e62a7401880cd00662e6c033805f1c6e005c04981a3293a2e5c1118e1b0d22181432086450be6148c33e86ef2709024e0b7816d17260dbc1b581d1101e204c487882b119e05bc0b68b9308aa0dbc1b085b302e6360c5d186750ce22e5c5d382290ef24c1c32586df01261efc94f405f80be019e0b7816d005600a406f806581c62e7a030c6190c422e9437a8ee880bf133c0308029005605bc0b680631736017c5ce406381be00a2030c02900560f141e680df173500a671b802b00ca05bc0b8816d15ce039457c802906a2250c0b98a87000e018c575825900c203545d08d5f0b96129c57b83c515e605a457a83b5009a049c789840d15f5018e0b8816f0056250c0b68ae71c6e01940728af90052001c0b98a8700ce12ac03180d50702094c57681f715e2049471d406382de05c40b9802b150e250c0b68ae71c6e01940728af90052001c1a8887500c6011c0b48af50b36169457d8af7081a39ac06d8ee280cf05c40b7802b128605b45738e3700ca039457c8029000e05cc5438af3007e09741ae8aed03ee2bc46d885cb0b36169406a8afb15ee0f140318047076a2bd42068f12805305bc0b88173150e170c2e080170012009c014951715d22bcc57e861f00ce2bac25982071be217c4302864080cf545c57e861f04b22e8457b8d83076a235441f83e080cb05bc0b8802b128605cc543816d15ce028404c8af701ca001c57c802915e60f1402fc3b51c8500ae015835100be0194192816b05960c0c04d80c7014a046404e82591c6e54c4090817100ce266a052c1690b8e052a04dc09b024200ac192817102e638dca98835102d60b2c1818ab32a5a226a04dc3250596019e005828c80cb04840158e370b760dbc1b5836702e205cc00b83f100ce068c0bf8145063e0cb404d853100ca2a445468a9311362a2c54d80a5030654fc0e78a9910221cd4a3f40658136051418f802b01ca056403245318136051418f806707e204840158e3702e205cc0d7889b0132009c4cd409b828a0cb418f838107e2019c0bf81a30242017c01583511c6e05c40b9809b06ba226c06a80270b96266c08c8168813700ac090805f0b760dbc1b5836702e205cc00b946f000254fc2988a91151a2a4c54c8a8b1536060c39a8b1280cf017c01588171556205c1f88121005638dc0b88173063e03940ac8065123a226c052953f000e026c6b2406587e2048402f802b1c6e05c404f80a10132266c001800d0016)) (q (ReplayFast.packedGroup 6 0x9a475687991b6a4d946f084831dbe382c11b845d044602dc56543ab84ee01a40098603033a05f4079810500f205d41c1837b02f2039c17d8eeb26ca0d7470583651e6620446da436580f20e241c68ead0f3207cc1b28ede874b21844748d3c86b707040e38e9884ef03cc082817502ee0e0c1bd82fb0dd204b20d8c0b7040e2b020d3c61725f903ce293807902ea05e476283e10a963b9432680f31c1603a42678079034e31d476f4151a5362b8a079c04901e501e603c81a71c8904660bd8177175e2f3c56a8053198d01e603c81190ff639c4267835b000209dc293868e823301e429385cf071205d41c185d706f605e40a880e901ce133c27882b302fe001c08c82fd03620d6c34741f58bee50ea0d8c5cf0706175ca2994e10aa1054620e807987c20e240ba837b02f203a407384f1056618440ba8177025a00040bd8179034e01e41c480e706f603a427882b3036200ec26784b70976013403480050bc2173c2ee8d990092175c0fa81511db213320a8c5d70bc2114c2e7848302a20e947088da31c2e374c2178884874b175c2f08453071205ec0bb8383071a0dec4488baf1bce37bc22e8d4a83eb05d40bb812d000205ec0bc81a700f20e24073837b01d213c415981b100760e341d2941103e90e960ba8177025a001498841b18bba05ec2f081790dbe100203cc38902f605d41bd817900f20eac073800d007203a427882b302fe06c429a84b7074a17ba374c38306f6013417d45358a6a0d6e2a5835a8a6b05e40ba80e9099e149c29a868f9bee0e241c1838d06f638e43748e468a6b0eac006817902ea039c074838906f613c4159817f26ca0f821d5c17502f214d4a3180790bba069c2f08407071205d41c1837b02f2041417d82fd07564f4a29aced7071205d41bd81790d1e17740d385e100f22514203441d8a9a0f821d5c0e709e22514159407982ea05e454380e900f237dc000838306f6012417d875d0fb501e61f08089034e173c2f08a8702f205d4074838906f613c41d5840b09061174267800102f600ec1c1838d008a01e46d28dd51c7202dc326889b1cd90eae1d58535009a391a1d5c001075612dc20e8e468a6b0e0c1bd84b10a692a2621f8c3e950f03cc1ad494582fe182c78748e7812a239c0d4436582f605d40bc800b01ce03a401c8299099e079c1b2489d89963b5a14bc17b02ea0a5c44e894500b22aa40488ac0928b05ec0ba81771542024454e489d82ea05dc02b808d00aa2e5214bc89b00aa0a5a44dc17b02ee2b1c02c8aa4912305ec0ba8ad5184202346b440698ff6203c034488582f605e463e8b7300322b5240bc04902591ba63268c7482a31ba40a88efa901f1844a08407980f203cc1f0407980d21fec44293971e66205c03c8e171b823c7c40781a71e29205e3fd8069272e3ccc7028db31da2203c44840798c9a05e40ba80e9099e1fec0348885272e205c0008f330bba173c2f081a70906101c722889b0c024d1403c489b9e664e5c0d3817902ea03a426780790c0605e40ba80e707120e0c14892f90362226a03cc5dd0bc2101c37480791c46387470886a91b85226e0be85ee9123069c76548859aee5044034483f8c9a07ea40bc20102ea05e47628ee51c16193407484cf102e087c0fd881b10ba069c6538ede902f382c03487fb1e6636d49cb8eeb1023203c0d38ede901f17742e785e107660f6c241840700f11fee1c4817506f605e4073945f01d11e563818ca08dd3054478283db1b710d961c4817b071a05e40dd81f306ca1faa30bd29325510f060ba817910ba4a441de81ad099e1e5214bc17502ee2ee40458b9c81e705d40bb838306f63554797406982f605d40bb8383071a05e410e806901e617ec0088bfd00fe00142f78297078217ec2f786170bba17842038d09071205d41bd81790d1f0acc07346178bba17845cc868e852f05ec0bb801100fe17ec00285ef17fa0e240ba838d02f20fe401c81ed0362039a079ce4100d20e341c1821d00a208042ee838902f605dc2f08179052e03cc03f8005008617bc37487fb007600e41ff861703d91fee6bb85dd0b9e0e240bd85e1071a07d4204860f02a2120c03c8dff1b46387471981cd111a2af2374c38d07060874034817b02ee03cc03f8005289d03ce001944f01e517ce96481fa8b8307ac32040f3871a0e0c10e80091c8201442ee85e101e50a5e7208069071a0e0c10e80510bba05ec0bb85e10be20a5c03f800901e710240798e4907ba369214bc38d07060e241bd8e390be23924100838d0706087472085f90be2000402285f30bd217741c4817b0bc205e42e084bb052e0f3420483ff007206ec0f681870ff21fec952880f096a133c27686e91ca9203e7928e6f0c9a4edc777429787120e0c14b85dd0e4a05ec1c68179007607d47278da5039a0f7462e86b71909191e1118d508b8308041c68383043a39042fc85f10002011402185f30bd217742e7817b02ea17840bc80e9099e069c27883ff090600ec0a88647073a07342e088511b921ba46e645f38be6396a3aec4b102091b7e01c81e107fd01a6034838d070608742278e408d1f182c203465d89764eba2f9c0db1cfd01a61ca817502ee0e0c2f085d706f601a4229865d0832106c2f9465d80d2175c2f0839508a6234c1f04609803e2a5a2f9c1050b8704b417d45c186f616d403c8e011c3a) (q (ReplayFast.packedGroup 6 0x17ac3f1884314ce25ec4dc8a01037a06fc0e1818304fa44144ea89e9156629842b58aba93d305bc18c878f063a27a40818139032e242c1b988bf06622a724f4ce3b05f6285c1a481a513d1210e3f18aa1108612dc29d8539052a442c1808a350d7227e2421c7e3154217ac36a857d0ba2154c13e8a0b12de26b43c783190d6606f40df81c114122b2c4fb8c15270a1bbc5018a0d09fa036c0b78aa10aa604e44218197129a0dcc06f8345131d2b2e0df81bd02de0c643c7829f06e6065c06d8138958b36fc55dc6910cc11f8e55080030bd61b542be85d10b8e05fc002817d1c9a441c7288317037a06fc0e08f730fc625bc4c2897b030609e41d3896b121a35f4198822105ca25b44b985b5049e0c7410e8451293d1f8e55085eb0daa07040df81bd1ca2441c726855302fa2aec5058a67030609e44ed8ac502721f8c0cb87d706e603e4198829f04420b944b18a2113e628d4167824f063a184c10e4ac582060bb451a831d05f638ec1a48a21034a27ca55dc0db0f5d0c5e0be89c312d22aec479810305da014410389b113520c7417d837904390bde55089fd14160c642a9872705ee0c5c45f89c912162ab40cb805102752b0618e86688afb05fc2be8a9b81b6437a2becaa102fe00145608ac5153636fc556831d0afa15a43ab813122ae452c1778ac784fa27e22bec17f0afa14ec85a4a9b954217ac56382071392276c35c8a9b13a92b1e0bf8fec958b01442e885c7000605fc0028451010a080486f8aa10aa609f4505896f063204f40cb890b117e0bbc32581fd10324b3c79b4ac1954217ac0bf90e909921b5255fc31d15592aee4e187af12d12a866df8aa08f4f1e9c0f84ab1800a0c6ca7c4aa195622a8455cc5eb0cd12ade55b902b05da402a55bc2f305de401255ac08b12d92ace5338a2b10da1cd4a514ab182fa1db41494037806e4cf2557c05300aa2742550d4ef0eda0c8c55085eb02fa1b3416b828c955b17ac0be866104b60872550c56915412aae00b804e95530bf40cc48a394ea2a044518197121622fc393873505fa28ca02fc583090e017a552c7270e6a0bf44b94aa182fa54941494a9f8ce21d4254ec72705f92a6e2b88668831b05f40c64a9986964f023edc0030fb52a5e7d08fcd05463eda549c61902fe05f40148dad1ce62a3e0e38da8951b0b1c30e87069517093405e4a878b2e0e4a1c1c0e901de14741c1494582b203a244dc4bb099e118a448c12d063e0bf2442c57b065a0522430cf6310a73da413e8f72902f3f2c7ca827d1f6d20462ce83ad09361b7a406c4b51e3612e23fdc76d0da91fb626580688fb717b41f795050fd901a603484b48f334bbc0d4475d893a12a455146e9947217ba29ec0030bdd10ee21d853d072501a603494f4813b01a404e46df80d24c62090c06902411b1e03495148d1f01a4a84422d80d208b20b5c06902d50f0e03483c28c8b01a4a83463380d22b3a228c06908a1185e034927488db01a423644f980d213e2309c06920d91786034943e8bbb01a4a2545d780d24b022e7c069185115060348f348a6b01a46b3408780d2021a298c0690a810be603482f8883b01a46b1440180d22f521f3c06907cd0fae0349362872701a41c9430380d20c0a186c0690bd20f2c2cb945b096a0c3442943e98bd20ac40db86fd0c660b6c363851b0e490f8602594928783004c58d92f90bee2f641d786590c821914303851b0d920b5c39042138426097c58d43ab8092057c9fb438d82b21cec1c4c0e907070b3c080437b89d6150c25c4365861e35f21adc6130df10a5e3018bda84ef13b49e942698bf610fc75a80010759089600693d6824b002c09241f58a4e05ea0edc5f929bd06c6025942a82f710bc6c94179a5be3b020bbc877082505d622a88d2820b07049b681aa81e707040c44079901a06b2034c07901e601a41348de080d303cc082838306f601a417d817502ee205a08cc64d254501a603c8e0b052e076c13b806901e60e240bd817502ee0e0c1c6837b075608dc0f581191d4e36cc73c81c1016e2afc54f8aa715762ae42ad83150212161c11280a682330e340ed8389052e0eac0f5837b046e0d940fa827700d203cc08282e102f605e408c8e751b560f0411180b71d1e2aec547801f06b60fa456441198c9a05ec0ba8177040e07f440f88190f724b3c08c8daf04462b045f78bab00aa354a08cc2070b9e05ec0ba85e102f202dc0d88e3f1c4e2aa45468ab90122088c214889b1d7a007c24183e902310eae14b836503b603cc08282e100f205fc7628e7f1b6a193410381fd10324b3c713944f1dd50a5e1b281f504ee01a403c85cf02f605d42f0817901ce00341f580e90072120c267835d1d8a382c76f864d052e39b21b2c27700f23b920fac5d70bc209dc028845303b601a4079810500f205ec0ba817707060dec76282fb1dca3b6c73f8e0b025a2b142178207000214c46da41db84ee01a4079810500f217740bd817502ee0e0c2f085d706f6076c1b28f3305f63b941348db51db63784096804908a610bc0008e0b03ea02dc2048eeb07ba2b521b2c17b02f20eac005803903ce0d921d5c17502ee03cc1d5812d07c10eae0be80010801076e0be827700d2004c301819d0756076c09284008783193422e822325fa0f0440d440184ee03cc08280790b9e05ec1c185e1071a0dec76282fb1dca) (ReplayFast.packedGroup 6 0x4c4086817d2165065e2788c2c827b08842ba85730ae215a409e85530bd60c7418b8661155a1c9c3a88051069a0bec08182e70ce2065c4bc898512ee10342c1831328c1065e17382210ae615c409e8553062204ec3f2819710fa242c45f8a5114ba1034243843285cf08842ba85730ad204f42a98a7712fe0c4c7664221844205f455085eb0daa043486b82e7027a043425b853b0a720a541f98a350d7228aa1f9c17d0add0bde086817d21a50b9e086817d219504f617383f305ee04f417b85070b7a14e417b84b68b7b0a5429d84b68a0f2a84086817d13f2141c29c853b0adf0514296c17d237e52ec8a34507954227e44b78a0b021a00140be8a0502621d5c0878735228d0bde0868aa1000a05f42b4857505ee27e428381310eae0bb4177914685ef2a842ba896f0ae215a42f582f68a0f27e44b78a0b000a28140988757021e1cd48ba44c98a5e0bcc517410d8a0e04341f9852d099251b2296c10d21dd141e08683f30a0e51b48774507954217ac3fd43f395420fcc2e985d1096e14c429d829513f242dc87e82f121dd0fce55085eb0ae215cc2ba856912de0fcc17bc2f70cd10fce502896f141600144fc87570262043c39a9166821b04342ba813d8ade12da086c13d0ede0b9c2f5810d0ae215a433483f305ef0c7418b8751069a0bda1f9caa1027a1dbc173810d0ad2281450583190aa627e408787350ec2242c0cb8138821b1dbc173813d021a17ac0bf817d0a0e095c1f9821d06fe2b140f643f3954228042f586d5141617442e3805108a2198444f83f28a0f2a8409e8a010bd61dbc17386d5141604342e886631392227c10383f394121acc47942c382fa0c7410e413d85ce04f42f587de827b1dbc173810d02fe05f412f813d0a0e0b6401b933d03da291c01886190c6e2a0428582c3127e0c442a9852d0e1223bc982878b07e6294432c89da8a5b24fc001800504fa1adc533857114a201fc02a8ff08a0f043412f817f02fa141c34881ec8a0f1dbc09e82e712c60b04550810d0bd605fc1bf82cd05b6288454086cf0a1e141c88390e905464e0c9ed87048a0f143c16083110aa617ac0bf817d0d6e299c2b88669155a01449e58691002e07ba09ec10d04be1dbc1738aa10bd605fc0be813d0c3207b41bb837f05b61b3c29686b50d7229942b885690cd2141c451452d82fa23cc3d7910700a2081c08182ed043a0bec4e6450780a22ab209ec10d04be0b9c55085eb02fe05f409e81ed05b61b3c1d3d12b04fa441209ec78f021a097c3b7831105ce154c31b86390a0e29142de83a7120e242448587d710fa065c2968a4f0cb22764103813c8a5b065c188816f0ba6154c24788ad0fc610cc09d88c10a5a29942b48a748fc7014402a893d03a2005c01889610d130b0402743a78bd60e9c45f8a650e4e15c42b48a750e6a1a2451945bd8ede0c44173810d0376174c2a985bd09fe14142868a6d14ca2584322857105b229d4527933d002e00c449e87e3117e1c9c39a8a3315720c7418b47e380aa242448587a910fa065c05f843302760914326810f1c25141e1888553115e210c485850b0a1e141c0cb8953147a0b642b8933d147200c43c5892e8edf0434550855312de1f8c43689850ede186431b8639130625d428588428edf04343f1886d120215a44bf8aa112de2614189876f04be154c0bf817d03da07bc1bb82b505b60b6400b8aa51306250c3b0850f120e1f5c0274901930a097c550896f0ba2154c2f5817f02fa1b544bd889f074e260c48382c30a0e1f5c421861903da07bc16c8017009e250a436c10d0fc61dbc00180050ada15dc32b808512d61da4103831702622adc4b9476f84be2a844b7855302fe05f41bf81ed0c3218dc31c898312ea142c421876f1309210e16188af0d6a2f1a3f1c5eb05ce1f7e6df8660821b0b9c086457da21609f489942e78ae608862b684b6821b2a842f5857d0fc615c42b4810d05ce282c4b789ad063205bc0de81bf03860884344cac1062d08865508a0b0f1e154c39387510ec22424486939b1afa08844ef86730d12281a17bc2fb02060bda173c10d0fc615a42b88005073215f42a985eb05ce070c33485530bd60c74556831700a21c9c3a8834d05f61984081886d04fa09e4480813b11e61f7c5288a77110219cc33889f310862972480c5eb0cc2154c4c2897712fe1d8448088810ce619c44b689791087088c421486d8bd619842a9886d12ee25fc34892510ce210344bc486d8bd61984188813b032e242c45f8a5114ee1a443389251081a2972173c9c312d20c4c1738ab9063a0c5c39387510ec20d3448582fb032e040c09d4317800a53e2173c051040e2afc4d4410d8fc615a42be8aa1000a1d5c098810d135a270c4b489b1137a043c39a917504fa0c5a086c5710bd619a40df81bd0ad22a842a9810d141625bc4fc831913aa0b94173410d8ae215a40de81bf000a04c44368a3512e628bc513831313d209f485c810d12e527a60b7878f0ba6154c00180050ec623cc3d7890d00a201540848d7d125a54bc1108ced013e2782436c0050ad204c43ab8553060e0b9c17682ef218d0b9e00281310eae0b9c436878f13aa25fc39a87611dea4fc24eac78f02de4d045689305117e0bcc09c486d930a29dc0b7810f10da398471a48438b060ba6243840d08c10b9e17382e922e91f8e2be8aa10aa6)))) (q (q (ReplayFast.packedGroup 6 0x248c2468a51043a26a41878245081226d402b8a610d8610d2530c10d13720534284855d12d2375c4824409821a17b425183930812101c1d083cb1372175c2d0859f0a1226f44c489c50aaa34c2528c2db147a26dc0318923091a0b44299890b0e321c6c2f682dd14c229444da4a6180a20b6c49182d7135a0b444d7817112161c6438d86ad0006001415a837f06ee10a404084350d861d9432b89b905fa26fc284855d13621e4c1268a64886b10a42f58661086a270a51ec97f0a66018c48587190e361ab400185eb000a0b5c16882dd056a0dfc1c38377003224ac4948933147a014453089310102121c53b86c3127e198421ac3130ac612a43b1840912120e5443e843494ef24a40b885eb0daa24d43b286570a12157417e893b125a1e4c1258a6586664af2530c5ed14a3128c2038901079528f649485eb02fe05f410e892503064dac131892d05f60bf4a268a3d1262369ca634a3d8852076a4bfc90b0e1e1c6416d82d112fe26bc5058f6892ff05f44bf8f7103863d8a505ca3912ff05fc7b2455982fa1562299ca0b0bda0f1c031890b0e1e1c640bf82db05a214cc4bf89af1246006c50b8a3d14723d9251ecfb107a63eca51cc2a31ee9285e0bf8a9693e7070c7ce83d31f3d25fe0bf817d014e22247b8897b83863d92444cf91274e3e3a299c90b0e3205f416d82d705a228444d989fb014e14cc51282630ab329447c6453385ae0dfc1bb82fb05fa1d94393810313f61ab452383130a9a29042ac88890a6523ce17882ed1f5d23764db89b3076a26ea053c019003e24ba031c90b0e321c6c0868003000a17b416d82d705a20b741bf8377142e0f1c505806312a6253c4a68947014e1b0c46e839311e6098c0cc82fb05fa4f4c2a189598b3e1d42479ca6514ce294246ec5eb095a129c33040a7942e254c086817f02fa174c4ac8393095a129c4af89550c3e0e5c8fe8fbf03824712031c71b0e32242c50b86ad021a05f416d82d705a20b7415a837f070e0ddc4f98201043a01bca0c805100e628e417e80a70d86174c25b85510206237447980f50faa4c14993813512e625ec1838062826b0c4409a48f38a12143451e48dd935a27ec4b78a01003e2372053c6ad021a17ac36a8661095a10141c98089014e191407640a78972168405388f312e625fc6528966947304342f587650cc212b41c985310f021d424f9c71b0e32242c50b8a0b0bda0f1c387810d05b60b5c16882dd06fe0ddc51c89f305f64f4c2a693390d861d442cf8393095a039c0ac928d0cfd27ce1bb837f05a20b5c16d87190e1e242c38d8a170bda0f1c5058a3913e6153499c86c30ead28e617e8a6113ee26b44fc89fb003e28e45288a7703860a8c7e64a7782fe4d241778fa294a305fc5284a6194c226bc4d989b104c629d65338fb11f660f4c7db4a67a69a0f6c1ee923a94cb05f47c691b507b646e2530c17f02fa29844e68a0f144a060c00f8f8d1f2e0a8c7c44a6182fe05f45308985003e098c4e7818326d529860bf8a390306272c1318a519f36070c7db4a3982fa3e2c7cc8f8c93e71c6c38c890b142e0b6c16b82d105ba27ca50bc10d0956101c273839293e7282c17b89f3135a27e44fd801f1ec23d9c1768f689417000c2f5934493e727cc4e3928d013e039a4f9c17f13e6060c4e589cd139e0694131801f1f3527ce4d789a91362098c0fb90ee938f26ac0c189c693d324040764985935e007c5084901821a24041c9430b92ea25f41da8978814f288453b89a5146a26142ad833d0616041c05349db821a05f4028821d029a252402c894293ab251c0d2894a91bb253446e89f892f7272c037897092170b7416d871b05a20434001803f007212ac1c9890781da24062d080e691df325c2ae8c8c915f097c086817f02fa145c16c83930d2e07b2451c17f2999227e0a987ad0eed22462c6859314e121b60be828c82cf4b8c0b3484381de03a41a393f882cf059c0b284eb02ce001435980b28fcb001414a83491121059e87d817f000a17b43f281670b2a16842cf88430cf6095411b83490eb204cc43684c909ea460a436c4f524f9210e2f681670b3e1a0a0b3c5ed02ce53cc34147e59086059c0bf86b9000a17b426785950b42167c33d8255046e0d243ac81330fca117463a899914be28a439e811523251f9687d90b10992415a0b3c17f0bda1f942d38167088b111433d48438bda1a0c2cf94f287db0fb41c947fb821a17b41e484e308d91f960bf85ed01d21acc0778683059e0d4c15947e3852653c23efca19076a28423d7c251046d1e2e3a486608edf14649754735821a17b41e493bb0b3a1c2623583928d73193487d46b382fe03a49fd80ee8ba712d42ca84b689cf17b427383cb0b2e12e22e3c17f02fa005c00d801913f626b431d81ee8b7b34440c5457382fa05fc0f7810d0006001401882d901fa07b41c98257093602022b7c5eb02fa0a4c16a95028a0f000c0028a2f021254ba18bc5eb0bda128c252863c85ef05fc0be90c9219e3d8c86a83dd038e26ca173c9bf1382186c4d9422184ae4cf2066c0cd02d1057e002815f025a02cc0958547069204f619082fc821b08842b985eb0ae2043409e8668821b08842b98569021a05f43ab82e7062e0bdc264852f234e52ec51742f7844200141cc82f6862f08842b485730eae04340be90da85cf08842b480050aea) (q (ReplayFast.packedGroup 6 0x25066ce93648ae315c4486c4a30725242e18f90769213124434540998b12026246cc1710a1e22b23e0c3b509b11d8e376928a8ebf1264545475d8fba013a3a7c72109d313a425c471b8936365a281c6910cf50f9e75a85fb28ca0f9c54441d189420742204c0db2199072630285f1299d01963a381ff0ee6087c341405f8c1e4d9a01cc2d105ba241c032810d05b60b4416e8039129e07144c2805e838b147c031c49d0725017e16b82d1007227dc16e8063000605f416d803f10c100e6032805f00c604342f585ed05b60b5c16e81c907261214250849d093e00e432080a70a0624a450381c50c3e27ea0e2c24902fe3e840e281a513bd029e053840912391c4e2f687850cf5171e0018005133516ce4ea894e80cb01942d9428392321fcc09b406580be0b5c16e828300ca25342e3801f125212ac4fd428385ba0b6c01c805f000617ac00285ed05ae1d3c4ff8713078e27ec14184ad094e281c3208423075a27f430f8fbf1f823f141cb94f1081a28042588a0485070b7416b82db00721d3c4a6871313f6143416889f7090a017c15a89290506092494680890f8d1c4e16e82d705b600e43a782d113ee1764242805f00c617b425584a91252281c1248283038a19ec30c871d0dda03b2141c92913fe05fc00289df016206940478f4e838b4a3404488d88073000c01c84ab007d019602f8063000a05f42f682db05a20b7438d875f043e4a343b184ab094612a405784230cf61d7438980650382071414187c123aa0a8c8db47c182fa09948de91a72376193435092a6850705f41318e7d1d020a0a032c005084605fc0be934900ca098c8fa91f7232e47c435081830f81019603280191211019600280030bd601940cc49098bd624b4032c0650cc11d7625582dd05a20b6c02f871b0bb2018c001817f000a05f41bf83770e3a14cc3ae826305fa24b400c81988ec70b7416882db00be1c6c2ec806302fe05f41bf837712021c7429982630ec524062f585ed0d2e19023b1c763003e029c51284ad15460bf23b1c003000a254c0cc801d05fa24742568aa28ebf0b7416882db00be1c6c2ec8063000605fc002817d0bda0dfc1bb87150cfe1a0c38e8533095a12a43be8263014e2aa238dc94f130a0064255892a8e2b17b434b867e854f17b434b867a80bf018c16d82d705a20b744d6805f03921c74153871b0b650a9e0e4805f05b6018c2f585ed05a20b743af85d9093a127c320871c80bf1c5416b82db135a0b444d78063021a000c00282dd06fe0ddc153805f007e12ac1c987630efe16642d3877105fa26f44c489c3136204cc57047638e2a043415382dd00060b6c02f803f09560e4c16885ed09ee1bfa02fc05f05ae0b6c4d6874f80c6140e0be8860854f0b6c02f82d7135a018c001817d05ba00e4430405f85b60b744a3817105ae26b416889af056a0dfc1bb85b30ec626dc48086d70e26242425584a30952248c4da89bf049a1e4c9bb86ed1376140c02f89b104c60ccc18382a680bf0bec17e874f02061c9c02f89bc9213251c3b189b702e226bc00185eb0bda0f1c4d9850d0036248c25684a7137e26d41d6879314ce098c4d882fb05fa040c393805f137a04a4073490185b60b744a385b30ec6072416b89ad05a2018c38e871b8c32251c0b889af0bda0dfc1bb86970cfe26fc769928d01ce1e4c255815912460bec1268db713624e6c1c845b385ba0b4407681c905ba0b4448041c985ba0b4428a80ec80c7043416d82d105ba1c6c03181c9128e25fc2d987638942127438cc9230e1f006c4d943138bd619920e4c06312161c3c38c871b05ae0b4416e82b506fe0e1c189875f090a128424e849f0392029c3b180a702fa24ac5088a1d0492143430f8f950306272c9d0805104390c4e08689f7129a16cc250849d093e029c4fd8313140d1d7e08685b38726169407343138c3e285a0e4c0630936128424282dd06262552031c70f0bd60b6c16b837700c615fc0e489b70b1e16242c189c513761d7c4de41c980c615fc38785eb05ae0ddc0e489ff0b1e16242c18a0d14061d7c50241c986ee0ad416e82d105ae0b6c35687190e1e242c03181c90e3604342bf83930b6624342c78908921b1d8c50a490980c6160c2c482d105b61c64387871b021a15fc1c98377056a0b7416b86ad121607242d987630bd6286c5118a190ebf1e243a484b10da916ce0bf817d003e006429985b10b1e160c2d984ab130a2924520826317da28922d9c92b128224e41318bed125916c651d84ab126514ce9b581c1039a47ca0e4c5b30b6216ac2bf800302fe00140be894f129a251c4ab858f0b0625944ae878917da1d24393819912c6098c19983070ab21d7c9b5890d039235f2204c01d12a5018e16d82dd0812251c0318957123a1234189895505a2253c485870f0e321c6c299876394161562299c01d12a6128c4f44435a192071c86a431385ba247416d894705ae2534168894f12161c643568003000a05f415a837f070e0ddc214831313b610d44a4808103063faa21ac00302fe00140be86570eca257c17e819904c60ccc1838559186a07349b54313923a09240b9817d056a0dfc1c389630f1e0c4c2b18435129208740288763121224343d48d7d01760cec044928d129510d621485eb29a91026031890b0e321c6c356817d05b60b5c15a837f070e14cc51e89ad136e) (ReplayFast.packedGroup 6 0x98c6c3883d05e92dbe121830f06e52ace0198ab28c670c6c31944d5908e225426a4b6d8b2e126c1c94b579efa45741ed9160968717dc0be931283b3181c0ec4b41889e31ea592c375070208da58dc60d15412c661e98b1788ba0ee258ac4b7096a14dc26e83929627152c2208437087a01342618393162216846334b11826604b418f93ac961f028c84d4b0b89420e4a584c25103d60ddc11b4b078d421c0ca12483f840e20fa156c64905592c16565804104d64bea570c27104d62bea565c1c311d722d44599291259e2b2c0d548df80720aac37e48db8b4a03a2455c3d311551f3635587cc90b7500c077430d89e24b82115c8db10b608ac2fc85e901b6430c859830d04fa42f4a3e83d315e21ffc46f88eb031206ec0e190b507d206dc57090c496071aa4352918e83a302b40e880b295eb2bd4580c3d327392bd6750917e959709940c4485b81b608ac2fd90ba9067070c1518afa88230f7435f422b8cb610442fc830d0456449488c86a51066133c9e984b5097644a4a3c8e830c9643d2419c5f90cb608ac89286a5061a4464565841111b6434ca3c83d315e20eec3ff883311d6216c0c48e21113606ec0e184bb21ca3b5c57a4afd95e2179a57cc2071d492bd62f481b7053234f413a928305de48c235cc6ab0d4a4a0232ec45d19f908ae57c865d09e24f4c11584110bf22bd489986a50d712bd611584110d56192457a4af98456104435486b995ea192432685f121ee43f49e99339099e12ec35c8ab895eb17ac2f3935b15e210bc1e983d5263a21d43cac5f11ff11ae61e98dc3081e315a32ec4110cba10bc1158acb0bd63ff42fe85f110ea4364896868f1ee9197620885f922621a9435c935a89671aac352928484572b2c18684110bf212cc115879511b6197480685f1205a070c0c492cf15ea22ca32ec30d085e19749ad864d244d1976186865b26b619348d592250386197499c4795845617e418684b3159610442f485f128220c343ca8ff5061a10bc57c935b0c9a46aa57cc30d040e43ca3cac30d21c60c343ca900d19e62bd632690188f2b0fa4186842f0f2a215c1cf90d109764ce4679864922411e5618687ff11be062c8e691cf2396337c9ad84bb0c924ce48e8422b8bd2504411546bf85461e52259c6ab0d521a9493d952924f108ae18685f9223a1a942fc830d223a12cc57a82990bd621d4565830d08220e542fc85e90d7e438c1f481b704564bb41498f6d223e17c4201911b07ba1c0c69046bf853217ac43a8acb061a10441518af903121ffc3fe885711761afc25d8ed7223d1afe35f870115fa3f0c2f88bc924ed2bf62f4906e89670c3486885f9061a44742f5887515960c3420883950bf22bf487183e905263db488f85f10806446c1ee84b30e06343c25d8d21182a12d257ec5eb10ea2be457dd31703112be60e181c10be23f02565c30d0bf22b2c46d8af515ef09f488e4af5861a4342565c5e928222b2a574c4bb0972149c95d4acb95d22b2c13584110bf22bd413e8af715e2179c32690f895ef0f4c57b85f120612bde1ea83d30bd621d42f88fca95eb2ba4565826b082217ac57a83d307aa2bdc43a85f11f292bde2f8900e95eb2bc42f3864d21952b2e5658ae98cb617e45748af384fa4492574c5e928222ba2578c81d10ae2b9c1dd4ae98cb6434a573c4cf27ca0e7244dd3d311364ce2572c4bb08c52b2e1358411085e2b2c572864d26b52b961868ae511b646aca2a85f1235d2b962f48649282246ac8d893d30be2133c55c91ae95971044217826b061a17e413e8acb223a5154a3d4acb8c9251ec217830d223a2ae426793d30af92b16103938c91c70e041c3828e91c3207442b83b91b2a0e6a46dc5e9282122ae4058803103a1ed442b88a907720eec010802307360e7431486270b12143c2ae8ae48f6722d4a2a885d1b211a3e0e683db03121fe442e87b311620eec01180210c4e18a428082c901ea304c9cd87d88823196c20885fb221d196e2a5868f097110462fd88ab0c92445c2a685f10bfa22ac324864d159617e425b84b90976133c278922311c646a490f921d2442196c327827d19be236c470885d10020eec1de81890c3e103c2088d7e91c71d443b991a9243e4874910827d19be238c37248ab8be244442fc8ac5116a239445988ab259e17f42f49113219e09f40c481bb038643841f481b7222a2b8614c8cdf159f4f9c69e4acb8bf60c348864ac58d521a94560952924d90fa627883e91dad2b0635586a524dd0c36277830c8fef1a943fb4abf8d561aa49384abb81b642ea55cc3d3193e3632347c54b009a1a3a55bc0c9015d0c3618684b88d1f1a3c25b4ab384a6508a554c3210af6052c74a9354954b097c166830295431df433e4a9d8a724b9204cc4890131235e6c1801d0c3e235a54bc593012239da545d3072a3208a2540c585067e1b6c3bb92ab0e0d04ee2b38319027529de19e859102ad299600d82bb0a1a013a530c25301a929461ab8788947b19849ba8664940f144c1c94127824e44e2502c4970a1a006c16093a08f8f015479e43719b6e23c43af436d8bca39b21b4c36906da0dc43e34a038a0a0e5c9974a018c6a373a4f4c6c30e49276e32785ee93ab1f7407a47c98fae1f224cdc33702a92616361872092ff160461b495580d6255408085d10bb205341c080d892ab0e1c1bf953901b1))) (q (ReplayFast.packedGroup 6 0x3a1475981c31e0503de02c85bb15dd00a616e82bf061e060c5ff81a5041a03dc5c58b6917061e341a182d1005235f49a08ee9111620940e78b88841b06940c1830f057e0b745c08b7d16ca1e341a182d1005213049a08ee910d620945bf81cf8132088c10640f78a0a0b7424783970aba3a148e08e8901ee2dac5c382d1076a3ba45c640f7868634c4605884b0b1e2e145b380e5161903d616d85e90c1a1b1432b819b181a304432a83a90c22183c337866b0cda082c16e875b0e0203dc00b8433057e0d9407a8b4d16722ddc5bd8b7516e60c3c0c1855d0b1e121c0e78e730052188a0e7c3430f1a0b7414e884b102613ec0e7940d0c4706945b14365848608f465740f582e20b743628c11002e10cc15f80f51ad6331c6b68cf50b7e0c3c3eb829c81eb05c416e86c51822005c21982bf01ea16fc3eb836519ee35bc664830f05390d962df87dd0aba14240b8848706ca182467f43658b7e1f6440a850902e20afc1b28609199a060c13f81cf0d5a069438f82d11a8518263c6858f0b8903d666580f500b22f442ddc32d0af63a5401f436582e21f742dd85bf1ae2332c1a183648b7f142434445bb8b7e1a22219cd1d16b233846918cb91a3634642848171058a08f41a1878d090e163c2ae8849109621e4182831506122ef4689857b2a6e4a3c0288d1f081f103421940f781ee34745ac8ce11a4632e468d8d190a1205c4162823d06861e34243858f0aba4d4442485c51096229c456887927520c2444389190ef21a9c1b48acd180e1014028808908660ba420788fc86d308f400c93ec81ef1a1431280f706d2090c2dd436999962b0c6668caf1992331c2848019011e121c2c7855d06d116ee1878183042216ec7ca8f910c46231440e8ef08b7705c415f8609003216ec2848add15922b5c56a84bd0f1a0d0c243858f109508467c791c5038e466207bcc0700a203dc12180f481ef05c415f8ccb199a332466385090f1a121c2c7855d01ed03d615f830f03060844414882727b21db46b8850901e91db60b8878d0f9e0d0c67c8cf519ee14242ae84870b1e22b2312c2bf169a2ce45bd8b7516e608f41a1830f03061e343128a95180e101402880890422208c412882b268208a45478e968c4b121c11e82bf02e6023c02b94e716dd09fe15f830f030609fa2ddc2bf00322b745648ac30f1a0d0c1878183264916e67b8897b1ec5130615f8b8116762d3c1a18b6e87bf0334074436b858a013a14ec78d0686211213fd3990d1108ee3c693228417183416e8c1105b6303459386c50bd21a1433686550cae19ac337860f0c220ea40cd85b90a2a16ec1058c9b18a6318c6238c9704760c3c4888c6d05a20daa105c2dd182216ec5fb86c50e02082c62f8c4f1652310c6488c8d058208ec187878d06861f24422420b891e157413f820b193a312462a8c6519261e341a1858f15b1082e2ae848f053a082c1da8c45192a3144630830f04760b04605420b872e49948e0926723f63bf431288c710024bc4105429d8b12162c64a420b8aba0e5c2478c01114e061c4348189061e082c1ef829d1a7509fe2ae8397091e2c845958b1d16622c7c597858f04760c3c3c68343076a229442591c1111e09fc26045bb82e22cac5968b29165e0e5c1da8ef88b730b746088bf70d8a1c8c38e940d056a1ab43b68393182e123c2dc88ef02da05c42dd8aff16462cb459885a1072e2fd459745b98f1a16e464d8b31072e0bac77e83db1e0d23be247857f17ee280c2bf8c091936314c6318c47061e08ec477884a97ef14142868b2c91df15745fb8c6d0b2a24444774c178afe30246458c5f189e2ca46448c4318d632442828171091208ec18789110f1a212c646859517ed30363068c110a3e1954307828485b7183436285e904be195c30882da964f2c9c32a8c7c964f183416e8b271822320428481710d8a157433686570cd619bc6064c118d8641ca362c2d70d8a1c7a16ec52305ba1c8a16dc2db03e64fd40f64c0d988231fc6438c4d18ba2c9c2c784870f1a0d0c56cc23b05822b62605c78d0686162c4254c0998960cfc19d8c5a980b123c501c55d1405300e18781831c5530062ae8505114e21f44604bffa332467c1e9919a95b30c3c425460997fe182456c4bff803a00645bb4a9786862a5a5fdc1c103863eb23bdc33f0ef52fde5fb85570aba32625fbcc8f0aaa322a5fac58b0f1a0cfc3718f0d26a12fce3c6858b0dc64d42147c2d70d8a0a3a3d3c3450eed04ee3d3813a97e3175c2ca801108961b7a5f7c0130c2d2fb6289851529b52fae2cf94e297d312941c94be7872614c49af4be5886e0e4a5f1d5130e3a130c1d74bdb9f520e547c5934902fe3eb40f7840303862f661e989b297ab17e4a634afb83862bea5dccf19187a4c3c5dc930a979f165c2cd80b2978f18142814bb98be217ac2f48c1520cd2ebe2a4929c9757012c27c4ba7870612d25d2c07f1dfe02025d1c219089a076a175c50905d52e8624e84ab015d2b9e1e98ae71d852e7e1ea8c25076e105c267852727be0e725cec4df01fa03b2481c94112060c7c0a644e98a8613a25cdc0ed17333aa437e470988f61c22587c4a1161d2e5e551868304aa52725cac5950aa1020e041866926a6221239dcd471aea1cea5c9c5d926592dc62cd9402907b13b42b4c4b9096a0f2ca2d85970ad251041c942f5860e) (q (ReplayFast.packedGroup 6 0x1e3c38f82fb063e261c2b3871d1492128c298471d89fe0ed4244871c8e3f1e3c0868b6d14be151c091841d0726261c52484850ace13fc1da871da6d2211a379c891068a227a34aca551332297c27f8d60886b17ac2f686f900721d4c37f8347086a19a2336c3fb1d51141e2378392886b0c743098aac8477090c11d410f8a0e043c083899e86cb1e4c3c88a7a83bf05f40bf836503be07340e091fc83bf05fc0be86251f7d03ae3b28bd50bf21b3416b81df064610d412d83030d2a0d34a7180eb0b2e127c33685ef02fe0434378d4ff072518ce3bc8d5d0b162672075cbd503be10d412d85f90eca1b3416b832306061a54319834b03be10d42fc8bd506461d9436682d704b60c0c16e80ea844f17bca1c89b5136e26e44d989c500a2089a34ac7650f061d4a16ec35706921d4a075c1df086a17e45ea83230eca1b3416b825b06061a443c186830c1a0b74a5f80ea8c4b27cc444443597aa077c2fc87650d9a10d431286948d8b092c346462f8eae16643a9462586460b5c31786248d2b17e43b286cd086a1c5c25a944f0eca17e433085ed021a190425185d717d60e4a344c16d02e62a9a337c347056510d63b285f90cc22f5436682d71dae1c8ca5f951125c210d22dcc2b301d9083e2c48ad1041d10d65ea81df064617e43b286cd05ae1a54337868885b716e416d84348d3b261c4b68a9712f11a262e885d908a519be10c828c841f05cc27f820e8c5715ac2ca83928c47147c1ff41df83b617e43b28663094a1b345ea862329c615ac33787170c6a18ac1c981df0b361654077466f83b6188ca71856b17aa1d942fc8663094a1b3416b866f0d121c8c1c986f30de2166c07746898bf21d9436686890cdd1a5641b828c8d131c3428a861129f919be3118bd50eca1d4c18d85f90d9a0b5c312462383b617e43b28663094a1b345ea866f0ad616641c985150e1a188c2f7817f29f919be2fc87650cc60b5c745831b069a1a54181462598f20a32311c5f90eca19ac33141df8eca077c2a385990ea60c6c71d41df85ae17e42e494e31d160d4c3bf8633281a0acc34e81df0c8118261088fbf03863e72097c12f0a1e1eaa2dfd2cd0f3516ee2a183928af7152420f455d887e17ec9a38a888aa73fec13e8fea89831bbc9de443387a61eca218c0472725103e111879d1d810f060f383f907810dce3b28bba86d70004175c5ff0fd90b6e0e081cd21cd0a760e683a6851f245444b84d88413157410442818dc61dea13fc2c1097e2754449420f892e2122106c1b903d9082624782088417006c3e34209872e10c20e7c60d28224c3c0bf81ec8337027c9da40f18a2a53f2014c02902fa03c407bc327051d03d64e381831316277454b89d281e300a40be817f007204dc32b80030bd617b407b80f101ea145428d85230a3e25344a4894707920ebc4a9803f033503d601c810d0e460e4c37686ef0b4e03ba078c039021a03c407a872307261bbc483419b83060d9207ac515007205fc07a80f10a2a03e637780ec81ef00a407b810d0336148c60e839309ee03e20cdc02901ee066c01c810d0bda241c97a870d0725066e07b80390dea03e48318724826f097c0f640f98d8612d207bc03902fe3ba439180f5a9fa1c7a014c9db0bd218343628c1105b6303410586950cda195432b866b0cde183c30883a9033603d401481710a1a007c07b8209026e32ec6608cbf197a123c2ae82270c1201443ee80f91cae2eb209bc6c51822073c00f850d058a05c4106878d0686083c6688cd7091e163c09b884b114e0c44183887d176633142bd8e57251e01442078cd8826f0d0c3c685530aae159466c8bb3251e22146628103023a21045fc93cf012204da107c78d0a1a05c42df93d90fba0dcc1888307041e333c5d88cc3091218242bd928f0aaa334a107c3970aba0bac14090ce841b335466d8397222243840e190ce841303dc3628c11039e007c286820d003e1434162817118221b141048d271a6a34b4247878d0686083c3ae8608841f154c2ab85651a5e2f0c9478e571a2e014418481f7041d082600f850d058a05c4362827f0faa1f5c3ee8879053a34ac460805904110a7614e8315061208244608d25177e345424486090af64a3c2aa8d2884ff007c286836a844f12243c6858f180108260288e5717822f145df83430f1a15741cb848f0b1e182445288a7109620bc433887d04122284218845d044d03de3628c11003e05c407b827f19d2339c6718ce50f1a123c2c78c0100a2016472b8bb484ff007c2868c11041b09fc356871d0a2a12d207bc50d02e203da0e7c01f0a1a05c4121823d01ef32d46588cb3195a32dc2df848f0aba1f74304402985ba00a4121823d166500a660886c505ba00a45a98b4716aa2d3c5998b510a0a0afc3c6848f072e15742c78c03039e300419f833900b22d245a58aed05a2178a014cc110d8a0b7401483651b5a08340c18b3b01ee2cfa106cb5f041a2d6a1b2c21111120f741ea91ca841b123c1cb8211039e03dc0c18b6116ba1e342c78c0100a2015c06c8a9081ef15742478505166a2d1459e82bf0f1a0d0c2c78c050502212a014cc110d8a0b740148b3516762cfc5a28b3d057e123c28283970aba1e341a1858f039e3004425805106220c1c5758aa9166d00a660886c505ba00a45af8b6116b62d741cb878d091e163c07b8c01039f) (ReplayFast.packedGroup 6 0x7ba1b3c247194610a460985eb0f1629ca125c5eb2991091e03d803906ca024c1ac85cb03e20dfc1c385d9090a17ac2f68937127624f42808247124a50e4228866112621d2449c85810aae092c46a890911921a1c1b789270c364a3433c85b101121f72125c039127a14041b28485115a23641b3891d059e0b6438f86dd1245091e49d84850bd617b410082470cca1a2c24d84a3119619fc499892f11024a34044809883e312b43e3407b81260d640bf87270566092c34b87c70e421ab43ea941301da022423780cb06060fec3b3866d0c3217b424285eb02fe05f4251864103d6005c0f8807b041f17ac33141f18f56083c49d891f127e24cc497879302de159c0f8858909fe50ba107c371130229f452c8a430ace07c43c7820e8fab024c12583590d2e05fc2f685eb0faa126c251867f0c8209440ac82368fab024c125872106b21a5c2f587d5102a0c0c3b38660902b093c12b8715093a2402336c66d095d1f563ea824a8fdb1a5c2f585ed11a218f4128849d0e291c8634b85d90bd617b43908ed311a20fec24e82510cfd1f562f586970cc91f1e2f684a10de6027c33f42f586660bd23b0c03d0201092e049824b0ebf4f4ca0946f382fe17b425082530cfd135e33f82a589361992150c5b50cc9092e2ec872302fe024c1ac82b30bda516c242817d011211bc06581ed06060c143d9821f0ce6027c3e3824b143229b44dd8a6b126e0af4379861d0ec205cc150424b86ca12140bf817d0faa135c50f8a7b127a0ae412581730ebe1b8415282a1a6060dc41508532854b05cc12582b9000a187c52284a308461fb43e7833305420a940bf934917ba47c23f6d39b18251d7e0bf87ed0ebe47dc06d91548ebf05cc12582b902fa070c0e391bd0ebe204e14f94708fdb05fc0be87ec89af121436e84d7142a205452c46dd858e05fc495893b0dba18741258f31240e367c92d44d7890a135c25188131422290c40ac6dd0ec1204e12483b500c11d860bf817d1025135e0bf817d09ae284c40a8a4c89af05cc2c48501090a1c9c3ee88230e92135c36e8a1d0ec2288226bc501186e135c2b1889514fa23b4546482382fe05f450d8a73102b1b74409c61d0fdb481c8ec81c106e11f561b284850e4e26bc4e089b7137e248c28086dd0b1205cc3ea84a3136a1d844e187dd0e9226f23eec2e90aae4a823eac9b305ce0ed493b47c782b2024a3e0c01706e11ece23780050bda02c4256867e819711bc002822f019602c23d5ca6b126e29bc6db897d119a2b440f843fb8d2e17ac0bf817d0bda234431e83fb03d51e9e0bf800502fa09440f58ab7046d1d862b18793285e1d82047c7a7131a023c49047a7812202344934637807205fc0be86368f3b12b401c800302fe05f43bf8b91026d18de31b81368eff000c25684a900790d4e00280ad094202ca049c09301de05fc1a980e9059e1df4159477b8bd6126c24f866084a7094c11b477787aa26ca3b6c00302fe05f4a65475d89721dbc298474da8120e4a38fc5eb0bda190c2548e1e8e3b05fc0be871d038e073482d471d82fe05f483281c120e11bce11e824b13d619cc535469d946e1b64519466f95ee4342049c09301de19bc07482cf055e1d64a04853101d2502425a80030bd6420c1c183f70d2b11241d6466f812603a407782cf055e1d943a945ab8db21b74511454795061b8c50f43398bda0f2428f8338886b12b433d4339821a17b4a2d8a8707950abe0bf866e851f05fc4214093812610d42f686f9021a03a429184b916da12d4074852300721b0c6cd89e884c3148c07441df800617ac1d68a53149229a407ac39703bd024e2f686f9086a00e437f80930eb20c8434186c71545024e2f686ff055e10d43a6817d0bda1be407b80390dfe1b5c0bf8727051e024c44882610a8e1b5c002817d146e297c5068987138a0cb455186570d8e27744fa80b301ea02440fb905c84c3024c21a85ed0dfe1c9c19c8987065a098219cc8910bda1bfc36b86f3068a1e9c08189190fe6055c044835d110a1a72049c17d0bda1be421a80f700721bfc36b8003000a1c9ca97899d134e259c4c783390b160cb43bb8303121e024c4c48261954a2a8a049c2390f1a0ce442081731526024c490826113410a3e21a874d051d151e1a287a712321fcc0ab8089172d0a3e39386d7051e03a42f686f90dfe05fc00285ed1d5200cc0578b96851f0a3c53889a7146e297c524858d066e041c1da84ff02a6136444b87ee851f16ac34a828f144a151c4ca4695933a28b42a3c1070de50a3e001800509fe151ca97899906720ed414787768a8f13fc37987a7020e245451488970f8110d62f686f90dfe1b5c08687270ea61d441a380e90a4610d45b683cb0e3e16bc2a385ab0e3a1a545238a6f134a297427f83b5051e1e9a38ec96712fa16ac18589750f4e13fc14745af824655122d5c5ab0b5d1a5638f85ed021a1d4437c86ff0ea60d1c0748523086a2db41e586d70e4e159c2a3871d0b5f16bc2c5858f0d2a28fa38ec5ed0df21d4c3a886ff068e03a42918435021a2db41e585470ace0c640b7871f0f1a1b5c393871d0f4e51fc489471d933a266438e89948a8f00e42f584a3083a151c17d94e506361d74392862307421b523aec5eb0c6a198a38fc5ed021a1d4437c86ff0ea60d1c0748523086a2db436b8a71134e2a1452f858d02da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ba09dc30f058205fc5088975125e0914097cdd710263fb414f88fa80b3040c1898003007614cc0bf817d0bda1c9c02c8193063222240f7825f06fe0b4c30c94390ab204ec5228953142225d44978053102604bc7f6413b8a660c4c393810300b2064c18c800300762224169817f02fa07bc30c825f0bda0dfca1c85590276258449e81bf14120914502413b8a660c4c001803b0e4e040c02c81930632222415a82d302fe05f40f7861904be17b41bf94390ab21f9c43487910a16208c48e886b129a091417a89510252257454089650d0e04ec35a8962904705fc0be8813025e4d247f682072191204e0be8ff1219a081c877412f854604ba3f3c94f125623e44b846e982fe05f49a48f89040e3d022b1c17d1f1a3e941038f428ab3000c01d817d13b2273c4e48949048e3d8c7b4827d0fcd0c66001803b10d227044d789b3128e248c4b487910592006c24b8315063226a218ac17f062a091402980bf1e82204c7a143198cae19644e189b50ac60c6445f80552919064e02c8313000600ec2f585ed0376029c3218823032606fc3108975125e015402986e90cb2273a0dfc93d130601540298a4f0cb227620c9c313000600ec2f585ed0376190c053882300b214cc0be8fad1f2a081c0c9892b12e2272c02a86591425064e1898003007617ac2f681bb0c86029c29986bb142d01661898003007614cc2f5817f02fa17b431e8817111e029c3b3855910463e847d68f95037e081c44980591b06064c4678961129e4cdc151883a80b314cc5088059139d224e2998a1d13ae016650b877d00b1064e2868d8303262352447c17f000600ec0be85eb0bda18f40f789af1366251c49182e7137e36dc46a93d914c9208e0bf817d1045205e0bf8003007605f42f585ed0c7a07bc33087d50cca1daca1c88e306cb0b6c40b431380c2168408685eb02fa17b42008513072612a42518313147a19fa189c061000a04342d085130726128c25480030bd601fc33083130006001403085a1021a144c1c984a3010212a42f5866100a2223c1b280e110d2121420083590e92224c0b48089112a22844468a7b12be296444f8a4c914321a449e891d126624c444fc50f0b061f7244ac939111a29ca449c35902fe17b40ac85b50cfd2246120824d124d223e01c8061021a16842898393094612a43ea886789e24a2a09dc9630276250a299c0e500c103fe00185eb0d2a4b52049c3930a3a03b2030c061021a14cc1c980ff012612d4a04851b10cd19be337924b050e46d2445c17d0526256c4b0894d12a6258c4ab86b5076a19bc92548898bd605fc0be85ed267a07bc12f863c90fb005c00f801b135a24a412e933c81f3148c07c48679e32219a420c5ed108219f2435c9431292014c48e486982e605c448e48678eba03b2421c00504b2093c05848418cae096c17c8752904b15544bf475d82fe53ea299c0930b36169c412875106960c840ae82fa81ff1d7429980610126043407f883782ba0e4a3aec53306fe0184049810d27d2209407f83928a6700e41bf838700c2024c00193d327d203b416582cd104e1d7401f853317fa0364417c8290e1f029c491870f128d14ce01c85eb27a6024c1bf93e901da0b342f6875d0c86000c01f83c90596209c0be88290a6620ac4d689b30cde0f6c1d382f6905705fc0be82da905317ac2f6864302fa218450489ad13f627e42ac86211f5a0bb47c1453382fe05f4533853313651d76030875c902f17ac2f68643000600fc0be8947135a26cc17389230036205a413c5eb0eca1b3a412c59b0b4e1d622a9c5531fe1208e7a0930d1e7d0186349806086270c4c44240598cbe1d4c3a8834b0252539202bc05700b227423eac5eb29a50c4e08e811b0eb1018603085ed012605fc33e867b08de0d5424d85b506251f1e25186648f5734fc0c345ab82fe0d449fc45478b56151c53645ab8b5629c436d8a188f170d4445147678ece29ec30f8a448ecf18743108a4280c31df4030412f859204ba3afc49b06251b7630e8c1e8d0f00143a4874b026119b600c94488b63095c332405980ae01644b5424b924626cc4d689470036218202bc05700a6092a02bc91f00ae25da2b3c92b04c624b21b3c9bf135e26c44d68793072103d600185eb076224c449780f512690c5e08e8366849724c402ccaaf00b22492123c925003625220f8c17f02fa097401881ea80f717b446f40618d26024c03080890ebd018603d803900c229ec123837f070e17b40f889d92872014444641f180f600e40308a7b048e024c1ac81f10ace293c12584a3062e36dc522836f1b060b9a2b3c05711190186030824700f6024c1ac81f10bd6092c2b386610e9212e22b3c8d50f96232c4408039090a17b424d84a3062e19fc94680890b620dbc2b389ba86df000c0bf817d06dd16c61bf838702fa092405d80bd00a2007410e89ce849723543e58247012601ec01c837f0bda1214086817f02fa0914125849b09460c5c33f928d011202ec05e805100a6005c0f78159029625a400e89748acf26dc04c89b286cf046c3ab4061848e01846098a6a80c3091c04983590b9607c403d837f070e17642f6836700c2159ca1c8451182629322b3c9d713a236dc251861b139d01861228c1300721214001817f02fa17b4526849b09460c5c33f8a5914864a341da808900c226fc1b7c2d90076) (ReplayFast.packedGroup 6 0xc0bf817d0bda12c4075876309e20acc34986910726083428b851328de20ba02ac01b00c217ac00285ed0cc20caca1c837900aa16542cf875905f604b472985d2820f023c4cc89330116279a02ac5eb0cc2064c030810d00aa0e4c28a85170a26205a02ac17d0faa17b42f58661065650e4471825704720de400d8a3d000a064c0568201021a12142ec829f29ca052c16f831300aa0c54083813b124224ec494816d066e1e4c183413b8036023c030810d02e604ec19b808b12da277c4f789e706220afc2008c350c3e278a09dc01b00c2043439389a1131e26643c9840102760bd40718990820f041c0b98317134226344c78793066a0c1e15f830725fe1a2a083c921020e247a18bc10715690c564c9892d0116278202ac17d0bd61984195810d02960de4a728193062a0c5c7eb905f20ba0bb44b9892d00aa289a18bc17d11c60c5c40a871c862f3d4c7a88f5d05da2b1a18ac17f02fa41347a581c120950c4e4c48923135626d44df89ad136225a40458307020e159402a8d0485bf018408680030bda00f4200867e853f05f42f685eb0cc20caca1c8387147a02e442042538e3a3d6a05cc01b000a1d2c3a4813280370a7c00d80610172094c0cd9413025d094e2a68252853f006c03085a1021a12840c642538006043403085a1003602e414f84a104a60e4c271948b0905094e1c9851704a50a7e05c801b00c214cc2d0810d053e12b42028b9d07250a7e14f8359003602e412382b78bda19fa14fc01b01721d641a58247025d094e06a80d304ba1772123c17f04a502e603084df0171064e0be832b023d04be2f686828173006c04f80610b4204343d9839280370184070801a80b302e4a1687c51486298c52688791181006e00d8059025e0c94086817d02920a4c3658316825f01640be80eb052501f600180050cae1954040405980fa016499c40cb8c7a0dba02cc059062601842d0812101fe1d9402c40a58ebe12ba03ec01b110a016600d8313000600ec03085a1021a17ac0bf817d062e0164288839300fa1b3c01c80a50ea6504c37680cb0e4607ac48040a5821a0cba03ec31700c2144408680030bd6051c19784cd0eae2fc41d64059800600ec030810d0bd605fc0be86d502920cbc1c0837f0ea607ac3b1882e80370c4c001803b0a6601842d085eb000a006c028807f00fa02940c982470daa196402c823904ae04ba123c061021a17ac2f685110726112c25292d50d9e12c401c875104421bb4320872283270014001801b00fa197c03f412f8bda17ac3208003007605fc0be82db128e26bc4df89b312462fdc15d8495071d02960028003003601f403f865f00c2168409780a5003e1444228401f8bd605f400f412f80c2168408685eb02fa2a643ab844d0726191428a801f8d9a0a4a00dc17d0036007c149401b862614cc030801b025e091c0758059800600ec2f5817f02fa17b40c9863d00b207bc16f41938bd605fc0be85ed007214540c9424780060c4c03085a1021a17ac2888393003e1a5426641938b821c9200fc0610b42007c10081be825f01842d0810d025e1a4c1c9412f89be018200dc01b00c21684086800506f205a409782550162127c0c6c4df072504be03085a1070e007c1008313037e01844338059800600ec2f5817f02fa17b4444864306c9007e00d831300c216840978059003e0de412d81691086137c09dc10d0726126c3bd88170faa064a097c3130a6601842d089cb000600ec0df818d135204bc09d418d837e05f4149818c837f018408685eb0eca03ac0ed86630a222fa20c6c9cf048e000c01d817f02fa04ec16d8f651ed2209c3858a38803f007c00d8313000600ec030817f02fa17b402c943905860dfc3b581eb0ea61d5c0c687631052029c38c418d80c2209c07585150dda19144808722803f006c1898003007621a429980610b4205fc0be85ed0e4e253c4a9891d1286007c4a48059129a0adc188818d28720b0c1bf876b12a207ac4b18333128e1e3c45f824927e1063611c8257049e096c4a385b311ae257a02cc17d0646063410e401f92a6247424b8943000600ec434805300b204bc4a380a70572007a097c17f02fa0b4c0c681ea80b324744a18053048a08044a98497000600ec434894d1e7a029c4a38059267a0ddc1bf803902d24fa44b0808912a21e4405d87a9072101661c0825127d2171c4a88263202d006e1898003007614cc0bf817d00b200e4052801b129e24744a1894d056e0c4409780531e7a029c4a3863703d607bc128895f0c32252c19d8c34825f000c1898059014a018428a803b025d006e001831300b202940308515007614cc00d812f825e35043b281938072000c01d85eb0bda1c9409d86570442190209dc003007605f44e789c9048e2182097c0610b42043428a839300720c4c2f586ed0d0e1c8c48086970442198a052c17d05261b2499c401b8b42043428a8393090a00e4001803b10d2006c4fd89f712de24a443e82bb00a6007e6d08314803700e408180030076007c00d897500a624ba00dc5a1021a14541c9820100ae126c252830f0582121443487e70a1a04bc00d80530ac61ba4505897913020a7c15186ed014a261a097c30f0206247c49d89330f26204c2b381291272156c2c193350271007e18782c1000600ec0bf817d02761f9c79e801f0036248c48f81eb0472)) (q (ReplayFast.packedGroup 6 0x145c042837506fe077c1c98101041f000c01e877f01921bca07fc67d093e1a0a042c0f500c2145c08684eb072603fc00f801b021a12dc99c814904361d243bd820f095a129433980848437007c2f585ed0d260a9433d420d8bda1aea0c9c01b00c200142ca819282870d2434140f5828603d20efc29f0642023a08fc32d023d0296250849b0149050e0308c15021a000c2f580e3007e077c28884cd075a13ac1c984a7094a050a0efc00300c2038c01f81df0bd617b460a86430532133c0bf817d075e20ac4d689c11372218435b82f721d244742e6911283bf138c39a41938b86023a0b7c4a90cc9041e2c9815681eb006c07340d781b63fa2052c49f0149033e1938662818300c407340b98a2612ac1c9408f80c21654a7b40858006001404280b3020e015c7ed80db1fa901ce28b80e680ab174c1c9401f803601840868005003e015412c806f00e6100428984ab072616542cf829f0eb204b419582fb1c760d2405980d70066039a039c01b0182000c05c803f00e6023c3b640c1803e015405c80cf0182018408685ed0a2e0e4c2ce829f03be195c33f4073803e015405c80cf000601cc2f583ad00c204342f680f50c7a14541c9829f0eca13342e940f5803e015405c85ed00c2033c0868657053e2fb41c940b982fe05f42f680b903de088401c94da8173007c02a80b9161e077c0628061021a17ac2f680f50c82190c32b8515053e0e4a07ac01f00aa02e458781df018a000c03985eb075a018408685ed105626cc4da80f51dee167c1c985110a2a26e40a58397222103d600f805500de02e4415896902de2c3c0ef80c500e6096403085eb0bda195c339821b0ea2191411340b980aa03d400f805500e6006c030810d0bd605fc002817d0bda0d4c059859d0726144428a80b90c860b6c00185eb075a26e44d989b5072e44447b583db08fe443207ac2590bda101406b84a10cfd02ee2f5817f02fa17b40f78221007218f2047c2cd01cd015600d8005011e087c056806100aa144c0018517007617242f585d90dbe1454288817d0bda02e4321870f01ea063c0a5865701761b3432c8683078e108c083877d1ea23d5c7aa8f4d1eb23d747af83d303861934583418f9f5a088c7ad40f580c2015428b8513000600ec05c870f0bd614542f6864300360014047821f015a05fc7d08f4f020e052c05dc003003e043400286570ce219643a88753251e01fa047c06100aa144c00185170076145400d85eb02fe00142f680f50172023c321870f01763e820a5c76705cd03d603080550a26000c28b803b0a2a006c00280b9011e03d405dc0bb03261d9c33a80af03bd03d6047806100aa145c2898003007602e438785eb0a2a17b4321814b0b92176436f851109f6007c02882010036133c0028fbf041a093c04480af08f211fc33a8fc51f82063c3cc84290856016407a424f849e018402a8517003605fca4e80e6841b1c3c49389e313e2252c4d58249092e0b1c9d0408f80c2015428985eb0a2a17b40018517007602e4321801b000a115405781df1356023c0c9825283bf05fc2f685b505ba1e0c32b867a8327278c4f886211355052e28980030a2e00ec2e485eb0bb21b7c28a817d0bda02e40a586430e1e11547d383c717b5052e28980030a2e00ec28a85eb02fa17b405c86430e1e3eb405d8bfb1f1502ee4db89ab0cea0b9a05cc17f02fa17b45f681ee80ab007c100801b00c2133c08685eb02fe00142f680550eb6195c05c813b0296087c2da83571bd20d243b28455080216743ac87350c8218f4293843b03761c040c981df0f3208340c2920f017648a2106d2730176491a0efc17f2692061490180bb23e1064e0bf817d03261e649a481852339064e0be91c92356061632685f28297018408685ed0cfe19f4550840107d63b4c24d87d481771a9413e86bd030902e600d817f02fa02e412b81ed059a4b9a05cc0550656195c00f801b021a000c0bf80050bda02ec09d85b50cfe19f405c83eb0936052403f413b815e120428340bb8176015432b801f00a2006c030810d000617b4393833106ee1e0c33e867b0eca197c1a4834f080216743928759007a1cd43b38393090a12c407a81df049204ec48b87a9273602fc362801d148504ee6ae877513461b6c4c840bb80aa195c00f8051003605fc0be8689124626fc12680bb049e1d9432f89b5121222349cd80890b6a4a34a4e8349262a0d9a05dc9bf0932093400d89890e4e26ac04580bb0f86243c9e7813b0e961d244d889bd0b0e0454a90413b9aba271202ac10d053e0e4c349829f00aa007a08fc7510b5e1d4a02ac5eb08a2198200fc01b021a05fc00285ed00aa196432f829f023e007c1c9877b015e19fc16e85b4803f047c02a865f0296196403085110a2a007c00180610a2e00ec28a8192823f05f408f820d064604ea0a5c0610a26052a17ac4e107250b7e3b38252853f01842ca895884b70e1c080420d80aa197c0868259094e0b0c31783928327209c0a1414b80c2043425185d712b20e4a0a1c5eb02fe05f42f6863d028504ee0be80550cb201842f5817f0bda176428885150a2e144c075863d0276519c0a1c1ef06c904ee001817d0eda00ec1bf811e80ab05f400d800500aa195c12d8aad0586050c1ba837f06461d4c339813b2a2e19c4059413b8ea61d5c317801b000a02b40958061021a) (q (ReplayFast.packedGroup 6 0x166c2ca83888e431af418090ee8de71bcc36591028de71bcc00d810d0aa2166c2ca84e725ba1c9439091028e4b05f4149801b052a18ac33789f88e4343bc35e801b052a0c040be8293000a28a451689f908ba0ed43608a25015e1c6601980e88de705f4374c40922751b9635e801b052a05f489d91a7099246da365c6bd00360a5485c84c921dd1b16a0484df07bd1af600d910a8d7718440bf86e6881f081c20746b78b32501a35ac21906a91a6658a853f096d1a560238ba4862f107c233831684d3127c254826888d317fc26592dd08020ea210dc5fb0436519434a8664864b11a4192469586561e5a345c4eb02ca0e0a256c4ad01611a26008804707cd14de29b92e48bf3131c17b83930bf212e2343c423084a119c17b466180364f8a1c4c38901dd0366006936480db0e4c28a9062804f0974253806d004e036232cc4c305ed18ae315920f291e4572315c6590c560bcc9274659a2d60bbc8c24645814200ea317c4a307fd18ae17882ed2455188600893c48c1317fca60856d291113ce0be817f03dd0bd627982f480c710f4263857b00c60eb2221c34d29c910f621e8be4845b110c21c862b045917e62ca859d083d0fde22483f7001a30fa2f9c3cd17f9138e27183928baf132c07545cd801a01a22b8ced709e22ba217fc64d04464aa40d382ff10160cdc9618bb70876104a108c609042215c40e691fc8b8f33c49bc44718f1208dc341405f88e2017a17bc53f05ed170e221843907251706a0285b38b660bcc17791688b674c7c8ad45af803617ba14ec29d10a515c60e082108ad74834843822323d9159606d913689eb0f1c1e584f51219075e1118bde83ab07540eb83028ac7081c4008e068abf0b24027455984a24a220cec00b03390e661cc851907250e961d28ec28a6722a496783dd039a4cc4a1e433b8e060cec31445098d4e192445e4503839a50f2270c1c30446201226bc2c709ab34fc75b44cd84563fc2259c1cd07b63c9c75b430f87d20c3a19dc8c51186215c4748acf07390c3e3ca822b202208ac18785f90386409c81083d306761fe44288189073a1adc7938ae689271a8c32588b286774a440d4821f116221742f483d307723604313430f8bf608ac80f424587ba073440288bd116a179c3db880125e222c442b802100464ad469d862726f2091424982c1061e548c19d87ce892f12ec6a6447f90ca2b9a23bc64b0c92406a226c64b18b1112e32582a308830bbc0d3443b8aae1fd221ac04d09f10fee96e9489099e149c63a43ab80364c3a1c8cbb90efa2a8c26e92c50d2614c21c7cb9d21050e1e2f487ff103e4a5c6fe883e86d300249e24367894e18aa1b2c4ff17e50d8e2c8815286b316241da84ff09a906be16681ae864737641aa845506450d562f88dba86634b6c95441958e061a840ca432f9e4210942218392864b11dc1c943238852104a18cc44103610c5e23a839286274afc04a430785b2516217dc64b0c9a49a217cc2e10a4e51da17bc53707250ba600d860f0dcd0b9e2d280cc83d70f6c0e388b117a5019e0338c12835f09440d781ea85bb0ac407742c7839a062215fc34315150a9627e8824853f1a846fc40a5893a029213fc50904fd0a3615f8b6e8507192c3e642598b960eaa07fc0ff1a7109563f683fa84a712341b4402da7aa00b2083c345020d08ee35484b28463146c4c242278a3627a210dc5fb25b1084e009821283a712740e9420d8c0a536a0efc5972a3d06460058190837f15ac5b641938a3215c20b7c60b25a5050e3088230823f1a8469e8cdf0e064ffc6ad86e50c5212542af833f0a0a0ef4459858f0e5237d201ac4ab006a534207fc0130c062f8469b8668811f14541c940858c9a4812030c355069e039a015c0391dd1007e14686d28037006c030801f0b2a2faa00fc01b003e06fa00dc01f00c204342f585ed010a086c015801b0b3e047c1c9825f09ad006e015821b010a006c03085ed011e1a0c2ce80fe8057086c042801b04a200ac08f808f028603fa08fc21b010a006c030810d0b3e1e0c3be819280570214128821b00360184086811f029205bc015859f0f06064e1138392805701840428251021a047c0a4816f04a6040c10d801b0bda1c9c04780ff251e0be40c9857f0b3a0a7c07a80890caa00aa0b7c21b010a1df404782f900720b34106411f8436021400f837f03be047c3be816e8437018428b801b01ce086c042806111460de411d411f86ea047a0b7c10d000600142f6839302de1a641c0825104ba19fc24d80810299094e01c928a81ff043400285ed0726093c07f819382fe064a127c46f086a04ea0c9c3490f5d050e03085ed0b3a077c0a18192847705fc0be85ed059a2fb40f6421b80c214549d8408f811e043410d8392844f228c973816f82fe05f439081ec810b05f41498084805700ac4cb8a5305063572042c01f00360184086817f0bda1c9c042840102de172c2bf85950b3e0a7c04781df01ea1a0c1a482550a06195418182fb046e00a415a8103011200ac11389fc805700ac11d81550fe21fcc44389190ef2297c1748a78805726644cf855705d210340158882847705b41b18345067a297c5418a791446121c3ee82cf0a1e2592113c99713a2294c4da816d061e0d1411d416f80c20214289810d003e17ac1c984a302dd03d62ce859f0cf50216030810d01ea) (ReplayFast.packedGroup 6 0x42604680050a7e109a048c10d0e99023600d810d07fe02342a881df0b32024416880ee81230234086801b0aa21664097408d800a006c14a800307fe54bc51483ef021a12e428b81090b3e0e4c04689e10122043428b8393000617ac0bf817d0bda19fc4578715094a12a44d8877f0e3a0eb41e38a250c4a3d6a046c59f000a000ca978a2900364a343398a5106ae28c437682470f4e28cc38f808d1259042600d8295145e28a4002800307fe54bc2c88a37025e0d1494682d1141e052448c87f30211052600d8295145e1de4983872b0dae1b6c51a8a33046212da084c17f164a0d1400d8295021a0d8c084814912e502364d8808d0e3a18741b843ff87da4d741f7c5ed06ce0f0e1e1868287db006c086859b0aa10f0e0bf85ed00c211121b3c01b28260ce60748ebf01cd0b460bf85ed164a4a34363867a845b036c08741df803604345ca41d982fe05f416d8f711eda2f647b541938fbe2852087c10d000a17b408781d9045a087c0c981df084619fc34184a50b32082e362839283bf064c0ec810f003600142cb81df0d8a1a1a0c9c10f021a064c192940906720764086801b045a087c1b3810f032612d416881df052a000c00283c30c8a028434a81470e42289c5128199125a082c4b943c3867203a20c9c33903b2043400d822d043e0d9c25a810f000611cc14a8005084602c43908193094e28945148a2d07260ed4262872486cf00145e74339845a087c0ec810f000a0ce420c83c30162137c1b343c3845a05fc87790df044640ea19cc10f03b204342ca833903190d662f585ed0c7a000c0bf817d007607bc0a5870f1f6d0ce60028467084508b619c8005021e0d64211822d09be0ce21acc01b052a1c840ec8339021a16542588a2b0bd6000c03484cf13c2043c0bf845503be19e42008467144e28dc51283930d320e5c26d851523da48ec921949114650ce60ec810f021a0d6419c859708ce0e868318392867307641ac810f000a108c19c851f09460bda19cc72100360a545148005021e108c51681d906b20ce435e8a25076a45ac9078adf103e215c25a84290976146c1cf923b086e0bda1acc01b052a1c8451689e103b2043c2f580050bda28cc1ac85990cf219cc21183cb145228c425a8193144a18f41da861b24910d6600d82950e4228b44f081d9021e1af408685ed0df21a748b9921715be206c40f929110ae0e842cb8467072612d432c876f2882490c512835929b249321d0c17f23ee05f48de8a2d000a17b421183cb145210a492683b503520104512839b0382496c9218fbb07424aca1ccca71076a29221acc5eb0bda19d431e42d1800a12741cc41d982ce043a0c1c1831a05059e00283c2821f1af400d8295021e059c0ec8227101a0b448b584c9241d0b4625b8511021a1c22113c01b021a165c2a841d982ce006c086924709ce15441ac4167a206043c086801b101a10042f580030b3a154425b85110726126c1d6849f094212ec26784550d7a0b4414a83ef077a217c952887319d645648b48bb70826118c0ec842f125a28c497e942c821f16cc35e82d100360a542f681670dca12dc087835907de089c5148a2f0a5e10348b58a2709ce064c1e34227897212dc288801b021a17b4315822709ce0fb41e343ef8d7a006c14a817f229613249a44227897212dc28884bb0d7a006c086817f02fa17b4315822709ce0f1c0e18393079a0fbca1481ef0e7e26f21acd29d248d043e0b384b7097612e426785b30d7a006c14a810f06b20ffc264846324a10ffe231921286b3118c8b7410f82ce12e425b85110976133c2d986bd00360a540868005021e076452b835908ba0ffc35186a70e7229e40cb859f0726121c264904f22e210ac8b944878036001483c94c3242a10ae34b8ba118650ffe0b385b30972133c25b84bb021e07641ac86bd05a212ec00d85ed257610a4a1483cd0d2237a4a868bc701ea30cc3c443598d7a45b4179921083b31af4168873f0bce33bc40e83bd081a045c8b6410f82ce12dc25d85b30d7a0b4400d8295145228bc08781d885a3192c324921083b307642c186bd11724a7c677942911fe4a94243840d0aae0f44a0a8ee32422211c97e887a821f006c14a8a2f096e12ec25c84cf0d7a000c00287370e5e28dc51a81971d7e167c090952f141e121419e8d4d07a20b448b6810f110a25ca168c16d0b061174294852f1cc24f420ecc6bd02fe47c4297914a82cf16cc36586bd00360a5408685270aa216642cd85950b96172427385d30976059c8b69211248e192c1798a29145a0ed4a148a250d461a9c1ff925303b249520b3c4bb0b661af400d82950c92059c5388a2d0e7218ac7418bc7044f1af490982f322dd059e35e8649097615fc2e585b30d96006c14a8003000a17b40b386d70df200e45e382270c460b44215878f06b254bc512816d076a13fc2698897288a4aea215c01b052a28d452383b50c550d6635e801b0c561cc431a42d19452297c3968a5c82cf12ec35e801b052a059c1ac8a2914be1cb437186d914ba285452d82d104610d6635e86a70c9216cc31a8edd1dc24ab4a14842b085a0d6231ac3b5285116ce36586bd00360a5408685ed0b6645a491e920d145213242a885990b2a172c2e484e7145a48ec1da8a250cf60ffc31a869d0df2059a365d1030de6000c2f5806909861b2c00d810d0aa2)))) (q (q (ReplayFast.packedGroup 6 0x126403082a5144a1464515422980360a5400c821d146e1bbc5198ebf145a14040158785021a08a4074822d0f661d32116c0190dae00ac00d8295000a19e43398a29015e28c40f8848b13622a3430e88f48453001400d8295000654bc00c821d146e1bbc5198ebf145a1b5c0158089056a0b3c1668199136208a41a089e10cf219cc5148a3109161b72114c58d02ae1f243f7421d80321b5c015808900360a5400180050bda1dcc10586f901ca54bc2c9821c841700ac00d829500321b5c0448003000a1bd4516858b04160594a97821d868a39da105c7730056006c08680050bda12e425a85510a360c9421182f7094a19ea0a4c773005604342f6821f0f661a0c240806d005604342408393003217b426e86f8803300ac00d82950bda006461681490d0611e41058a0f01ca2032105c01b052a00646168a370bda0524341802b08f2089c517858513c20284496823f02e6043479d87b3072613ec1a1867d0f1a043c0bf817d04160a8c14d81a5260e26c448a891b0c6e097c99b8d7d14661c1c382861904f607b416989f88417006c14a8019185a28dc2f681490d0600ac23c8227145e16144f080a1125a08fc3d98f3b0112043415f86db00da28ca0a4c01b052a006401580ab1452027c496848d0112000c00281490b561d743c58199007226c451982490cd9052600d8295003200ac0558a29185a28dc044810d141e052410583931d36289426f8a2d0502505c04c420b80360a5400c8c2d146e0cfc01580ab1452027c496848d02e6163c2f6867b0f1a022400284a9094a28942118a2707da28bc2ab87dd06ca143451680e112a1052600c810782ca00aa00cc01b052a006451b810714a2167c359410780360a5400c8a37000a000ca97802b021a278405980ad06a611e4240867107d6089c9de8789146213ec517837706f209042c3801b052a283c4f08341005602240878003000a05f40ab87ef0fe21f5c4168229053606944d881f1267e2aac0cc4019800a006c14a802b021a1dcc105801901660d4c2408393020e28b407485230d39041e086802b0902063200cc00500360a54001952f005602240bf820b0292283c08387ef0fae1fcc1a2878d02da05f41a786b3045e0acc45180e306fe00e416589b1033228cc4fc850f0abe0a349c18019139a25cc496806f04390526002801b052a000ca9783450b261dcc0158089021a17b437186db020e28b451987f30a2a00e448c824f072616540a4420b800a006c14a80032a5e0d142c9802b011239da0b4c01b1019059e28e856e82a70c94406412f82fe3bca048c10d000a02cc1a9859d072502361cb8a2a80cf1aac2264061892a186c60f402b80ce02340a98091011a04342ce802b08ca138a015c067011a1674001810d00c2177420084cf08aa17ac0bf85ed025e128424f870f0c8213c4015814b1f423f040c78a171b950186046859d00ce059c073816906f20ddc086840100c2000c0bf817d267e07b401d84a1072614541064167811a043420084cf0122019c22a8003025e1764250849f08ca00ec2788167059a4cf41bc88a282cf000c01d82990bd605fc2f686410e1e50340a58fa11f82063c6e5412f811a1674086820a819b4bbc0d540618122019c046810d02fe4a34233806108ea05a41c980e901ce027627282b28123019c0468091013a05fc03085b501490276046810d025e023403388db011a024433c8067013a0334359409180ce02340868091025e054e17380e8825f16742718482813b04342f6848305ea0d6c0e283c88123019c1b3808d093e17b433e4067811a17b403385a52826500c048812f093e19f2033c06701230234233809102cd019e116808d00360a540868003000a089c033809d2a5e28bc4f0816d0b0e0d040a9905320b205546fd8529279e4b8c4068363025e100482884850942127c5128847125a28c41ec83d706e1054e033801b052a0274046831525c61284097409d811a089c116845500362034267809d22be459c324929d09e218ac8b28ca90f350276046801b045a019c0a9812f09360fbc113810f05de0b9404e89ed131a10ec4f24153a5c6023204ec2ef04464162033c22d011a115400d800302fe087c592928d02a60d8c5c9862b07de019c097859d01de0a641ae809d10c60f3401e838880cf0fbc04686750cf2089c250849b04de24c4525899714a62934168833700cd0fbe087801b02fe53149a4426f803610a42f58003011a12741d685c10942121431586750cf2087c22a810f07de0ffc137833301de133c1de879910ba06ec480803d15ea22d45208995148624bc524874100cf161c03343ff9322288c50d886302da0cdc2c3878d0e7a155c1e88df487df023424e821f08aa0a641a7835d10c6083c4808b0086c711ec235812e85a3043c17790b68463014451e415380360a540468005000654bc0a98a2709364b8c097415380360a540468679146e0d140b686751462089c5178557092208c40a9892c846319e451b817f251a2c942508ab3013a04bc5128a0f0b3a0d94516415380360a540468675146219e451b8345045a093400d8295011a089c517858702a61fc49cd8908825f04342f683930906145c29083c88123165c048408d821e006c046812f05da0bc487e412fa16e023408782ef0036431a084c4f114a102361f78005011a108c08484390121) (ReplayFast.packedGroup 6 0x87c04c8089132a28ec03c833702ae133c3f986b312321b5c3c2930907310416048802b02ca027e27580ee806f02440608099003200ac00d8005079a00dc0e181c100c202841fc85c1013e0a640b28907006602ba04fc099003a087c0d6880b10ae0e7425d85d2806f024400e802b000a05f404f8037035e05946384037813e00741288037120e024201bc2d9006d027e0488099003200ac044810f136e041c4c48337013e0a641518a770fe603bc48c859f2612271204fc0050056024408380af016a027c1e685c90182007410f80990032006c08685ed09ea18ac03c8105099e1c64050409f821e027c07cc0db216d027e4da8005084626dc048857f003200ac044810f00360b9417682ef230e10344de81df07da16644c489c513361eb431940918182026400c810f003604340028091013e01840e189b701f2049c17682ef0292108c4da855102a6461a093c0f90182024403080990386043c04f89b70032006c0868005024e0bc40a48423136a15449198153881a26f207cc0990122018406081c3013e007401582350032006c00185eb0bda0f1c4d9862b07a60f6c46e85c101f202820a4c10d09460522093c09100c2030404c81c3003a087c087801b22ce1aac40281270036459c04c809100c203040e1809f003200143a08649137a457c211876f0839049e04c809100c203040e1809f003a00ac11a80190036000c2f585ed078e26cc31583d316ae23742e080f9841e1b7a060c019021e006c0be94bb024e14b2030c019021e006c03082ed05de4632050c019021e006c4798f871ef9027e048801d005608bc0bf817d03da0b3416c80ed021a027c1c9817f003a00ac117809102fa07b416684f30a260dbc0cd80c0813f05fc00e802b045e02440be81ed05b20b3427981bb043e026400c801b00061f6c064862b007606a407683cd1d0e202a048c01d005608d410f80990032043c00d810d02fa02440dd809f07260a9c61887890c5606a4405881d01421bbc31d870b0dda064c13187e281431a5c00d85eb0bda095431e82cd079a4d6404d409f812200740158235013e1a4400d85eb0bda19ec31e87110f11027e00d817d0bda147c31c83fd0a2619ec0d7809a812304342f585ed012200e438f81490c85024600e802b046a08bc08680030bd600140be83030122027c05083930d2e240425190a11479028600e802b046a17ac0bf85ed0142190c28a87110a4616e2050c5ed0a3e3a6c2898e1f0eba19cc37c4091803a00ac11a810d0bd605fc00285ed015e02841c980910566139438880e90a42190a050c4ab1201024600e80910a2a1c443594091821a17ac2f68643017203ba030c019021e006c8b082f124690076015801d08f2006c00e92e300560434113880d096e1444283401d856e00ac00d810d000a17b4030801d01220e4c07c80b302c60284341809b01be054c2928019003617b41e5862b021e05f4262829329e20554177857d07e5055600c810f003605f4a3694bb2271054e0158091021a01840a4c76f072503e6086802b00c202441c9847909be05a2050c02b021a0184048818c81330064087934905da0fba048c02b000a041c97180b2803b00ac00e816500560184086806c80c3001424f84ac803b00ac00d810d000a02cc00e809102a5007628a8260803300ac00d810d0032018405087850f0e00743d9839309ca03e404d401d803202843c3878500360a54030802b0112043400286790ce608bc5188149013600e404c80f9013e0e4c49681551362007430f8a250946108c1f684b8803b006c14a8061005608bc00c80a10f0e1e140a4809b007219cc5188099013e24b404481551362043407c83930bd605f46db837111aa00743e58a250eaa128c118415582fe05f40f6933d0c321f0204cc01b052a028433c8a29029228b42c480190f0a01843c3809b141e00ac044810d00060014a97833d02ae1fc44438099144a147c5d083928293006c14a80a10cf228a43398a3109161e4c00c878500c2283c36b802b0112043400180050dda28cc15e81492a5e02bc0b68591067a02e4512883b0a1623b447b8881279e22b42308155081614ac2a88a2e8293006c0cb80a180360a540308a0f00321b5c0158003000a17b451b86ff0df61e340a4833f00722784117823506060c14050809f01c202ac4968199145219ec9848637136221a415d891b049235f2050c01b052a28dc0a489e100c200642f686fb0dfe1454507833f0dae00ac044810d00060014a97813b0b26028c9838a2912321fcc53b406180321b5c015808900360a54001800500c20d7c0b88a3301423afc0728a372a5e164c73b41718032006c14a86ef041628da050c0610032006c14a85ed0e021be405086790ce227841208a308143006c14a8a29003217b438086f90f0a28b428080610dae00ac044810d000a0aac0508a25043a05c40748ba10a420e4a10ec23902fe05f42f689e10cfe08f44d8863903d905c6015801b052a19cc04f8a31049a24b2030c0190dae006c14a8003000a05f410e8a371d7e1bbc5168a330452037c0cc82ab00c219e43398a291462122c60f86190c3a15644d840618a0200643c286d70056022400d8295021a1ecc1c98061145202843b78a24814316241da809911321362030c1710f22006436b802b00360a5423c86710142089c518892d145e)) (q (ReplayFast.packedGroup 6 0x1b60bf85ed0566039437c4061803604342f5837f05961b4c3b84059803e01540148019003604342f5817f000a04ac196877100c20e4c02c81210da601b4165809c80db01cc02cc5ed00b1018600f802b005217b42ca80598df204bc0774055803604f2015c019003600140968133065a0bf200fc019021a00140158055003e0e4c074859502660d1c483401f80aa00ac00f851101d1007e086801b06ea1dc41bb80290bd605f400f405582b60062015c01902b6043400d83750ee200a400c800500560e4c02a8543026501561a3809e805717ac28e81670da500a601586c3021a00a428f80548053043401586c30052148c02a4029821a0164015803900c254dc014806d0e2e0e4c03e807100de0d5203ec5ed000617ac0bf803b00fa190499e83790566241a036c029005600e40bf87231dd253f2014c02b003a0434386870b072600a4389406182fa03dc001802b0d8617ac1d785ed003a0f1c01c8019021a05fc030870d0e160e4c3b684f300520b6c2bf815f03b226dc4a38969137226b44d989bf0e1e1224286856106221e4c0698051120901860158003021a016401c8019000a01841c9872300da00fc0f4830302c204b42ca80e880db006400e810d00561b0c030839302be00e439180030bd60ebc00d8059000a01b499e825d0c6e08841bc933b0cca0bf42298545026101b600185eb000a17b432084050cae195403f8057012101860bf80f080b300ac00c810d02fe00141968321025604c42cd86f08057006400d810d000a1dc41968321025604c42cd806c803b006400d810d02fe17b400e80390056016404080a100c202341c985150116251407480ed0ee22c943ae86ef292a00a433e408d811a0292048c70f1e79023601580590006020400e8061014200e400d810d0bd617b432b832b0cbe1dc41d6808b0726128401d80bb0c821c3c3918f0103b1022ea80801c80c31dec04080a1003a04341c9851500c10206040810d011a167400e85150726126c24f85eb01150206015805900060434046859d003a14541c984a10076126c24f85eb0072006400285ed029a020405d86410e461bd4073815b0c2502360158059003203a408e84b88057007408684010056071202cc01d0a46006400d810d000617ac002808d0b3a03841c9849f0936128402c807f02561dec332832101550166086801d0a4602342ce83930936127c2f5805901170ca43324059803a00e4436810d029a17ac086801d0a4602342ce8393093e126c3328201013200640708005018204cc29384a1090a038c0018811007211540bf817d00a208540808017007a07b430c8059125e24d449d89311252159c28280a3072e024410f8185241901660b980590cf2022c126868d11e202fa045ca6314fe290c4d08a4d0f1a164c600405980b2028c4d0808b13dd0306086801d0a4602342ce8393093e038400c801b0bda0c7c09182fd0fca0d3433e408d803a148c08680c1072600ae015808d063e0282060c0990969028e448868d11aa1f2c43f80bf125e24d4460893081430064002815d0b2e04b204cc49b093e007400d85eb0ef61b0ca85408d8032006c0ae802b01de0d1c17e4067859a222200ec01d09be007404c80190bda0f24033894518ce2e4a033d409003b026422a80190036043400185eb0bda00740a7815b02b205741c9849f093612841d6806701c2037c1e4809b0dfa151c04682d90bd617b404c810d003200740ae8393093e18f422a814f02b21284033800309360eb407083c901be1bf40ad801b0136151c046817f02fa07b42f585b0811b17ac2f6863d000605fc0be814b007a4764903926b24ee3f340e0877680cf17ac2f6863d0036000c0bf803b06b213cc0a5870f1f423f3c7d68f5b031e192c17783a2803b026400c801b021a17ac00280a106fe0074015812b02660e4c38d849f0942019c04682cf05aa03bc25886d30ee21dea050c0990032043400185eb000a17b4050802b025604cc1c9871b093e128431e80a3007a0404046c003007a052c2f585ed0c7a0eb400c80050266006c07483590e1e3f3c7d68fbf05de289451384b10119028e04c810d02fe05f444481ed0eda0e042b9814c8143026400d810d0bd605fc0be85ed014216741c9849f0936128431e80a301ce03040f680cb86f20e0417e40c180061d82055c2c306f20bf2051c5eb0bda18f400d800301c60d1c01d82fd09e60c7c18e890b02961c3c02b8f468143006c08685ed01de0d1c15782fd0df20c843bd83ea8133006408685ed080212743b783eb07261be40ae828f00550246104839707c5019e01c85eb0bda127c25080ca80c3043497183a0806f0bbc033402b803200142cb85a50265007600d837706fe0bf200cc01d005600dc0558455043e026400c801b021a01841e6840101de03a414c852110c611b431540618056007401b80a308aa030410f80990032006c00187fb0c56018426787990376070401e80a080c300ac00e8037014602ac33c810d000a17b407486b30df2148c09d4037803a006400d80030bd605fc2f68091006e0f1c3158105069e041c08784f701c6228c159803f0072028432183db00c1043e002802b0122059405781050032006c2f68037078e18ac060809901d20b3c0f888dd0386072403041078056041404881650532006400d85ed006e0f1c315857f003a) (q (ReplayFast.packedGroup 6 0x179c14f92c3099e12e425a852709762edc741942908aa52f48a740a5853200ec055864d014a1a848c4918107a6353c578880a815745848b1915d03860f4c19d40a5916a4a446a780a4814f41447c08b79200d029645a88e52522179c8bf81ad15e233f410f8455076a1bac34140a38d42340a00cc299226e450489c80030036450c00c864d06620a7c45b88b52096133c43992911a763de45bc84b903ea4002050c6a92295026e01d809b230645148aa917b0102462c8b983d30036463c578827d0ffe4b5a04dc03b216a026c00180910bdd026e85f80810136006c02b808f0c9a22d445e88b310ba200495b809d000617bc573809f845645ba04ed17f23024df48b5405780ae458a030c3d300c1026e8a0913f0036450c89d82a308220e947bc84cf071d01f6214807c8133413c7bf8b792009015e8ac805722c1024e1159170812308ac8b4408f8d521a848b8408d8382340a045c0e7276a03b2040c003262101fe45e88b32852200445484bb2836062203ec20106a901ee3ad874280e707241df863e80e306243fc87fd259e217445888e51176047a037c57708a501b6001861507d217ba033c4b31c62135a030d3b91c5e062202cc0030bdd015e13e883280ab2f246788bde809f1abc314403b89de15a201cc0031a1900ce15886f6806308345e38701195500a6115913a803f14e4a92401d80060da200dc0030dcd00668a286a12285001e0018006800b4b3c2494003803e1a4c00e80190bd605fc2f6867b0cfe0d5c014800302b20a82001c01d0036007c2e585ed0cf619fc0028019000617ac0bf817d0946129c3d2803b16121904387805701da0a64260814b06b200e47d08fcf1f5a192c2204029800a006c19c4005803e007400185ed0052015407d800509461294253803d0cf619fc1ab87a6800b00a402a80fb009e001400f8031174200cc00e80190036000c0bf80050bda19ec33f8b2506ae0bf42da813302564d4ca284031803a007c2f684af006219ec33f8357041d013e00f817f02fa013a02ac0550d26007a02ac05500af007c2e5801d003617b433d81090cfd0156014801f0bb20e2201cc14b003a17b41e582df11ba4272014c01f0bb200a412d8038807f117497b4039805217b407080df173200640ac8038805317b4070801902b6037c0ac80290dfe00fc01c404f8efe1a6c09b403f8bda007c00e869f0cf500a600e85ed003e172c00d85eb02fe026c3ce867f046e16d412887c7041d007e00c810d003e00a401f804f01de03f441b404f803a013c00f803f0052006408680fd01be0e4c2a185a8809f007c167803f0032043400280fd01be0e4c2cc8133025a013c2f1403f8052007c00c810d007e14741c9815d071100fe01484b48073007400c801b02fe17b40ae815b08e100a6086801f0a2e13ac1c9401f805200e402b804f00320434002801f0a2a019c1c985a1025a178c483401f803e015c1a580e8803f015c0148039007e18dc00f85eb0a82198a027c01b019500fe02b804f0052007c086806d00b20e4c28a851b01d2000c01f80190036046c0948ab100a9016602b80290072018402c406d8052043428f839300c20434014851f0726015c01c8059855e241a02bc019000a015c099810d106e015c01485150971015e014810d00ae166c1c9851b00b101562f5817f02fa1b54036805521d2070486b406d8bd61b547b940678b2a023a030c4e90031013e01486ad009e016600c810d096e150c04784b4809f00e4086851b009e1d3c1c9404f8032043428d85ba8053018401480e5096a00a400c815d021a0e4c0be8519009e1314149404f80c2016415586d7021a0064014815d072613ec00e85ed01ca0f2c0ac8351003e000c2f5817f02fa1b3c445804f164a091c363835d00761c3c0a5886100d9013e00e85ed00c200a407283cb003e17ac367888b00320574086839309f60564001817d0cfe019c01f8055080a0b14053804f10c21f644ff89df12521ea41294067803a17b4030802901ca0f2c00f85eb0d9e222c02c82ab0dae043400c815d072613ec0ac83510206000c0bf817d00ce2a9412f8137002e00ec30c80d500a204fc036866f05820c2c02787e1026901b600e94f113fe28244fd82c909124e5202cc0190052056400e801b0bda0162030c029003a006400d810d0bda05740ac80ed0726139402ccc2d078500a600c801b000a015c0968133063e00a202bc10d01d216540c6405582fa0a4c00e85ed079626b446e866e80571654503402985fa0d1c073401f821a007c02c802b072601cc28c85ed2882048400d87890052001402a801900da04ac038806f00f6056403084bb003a006c08680030bd605fc002817d0bda1dc41c0832b164a083433f876d039e19542028e5d00ae1c3c7a08f3f1e8e21846b98f4480e7007c02c802b00363b5c3c440718bda145c06f86fc80db00a4086801f00b200ac1c9801b00da1e22037c029003e0164015810d0726006c3c4806f003217ac0bf817d0ede1374a0480610a4a1dc406384c307020dfc10681cf0eda05649c48211049501be02a801900360434002812b00db0cb43b880618ede1374a0484c50a4900ae2d3859900550166030810d00b216840c64061896a018402c8019021a01bc0ae809280c3016400f80290032006c086806d06fe01843b8815d098a0e4a037c5a10241) (ReplayFast.packedGroup 6 0x65c0c64199838611741e988390f562c5a0cbd10308ba032c877418da20200ee307803a822710bc83a41118bf60eaa065c22301961ef404b811102264bda065c64d103621c406592fc81cf06ec07341178bf60ea2076d251294a4842065c117176d015e32682071dd900c65d580cb0a92015c25c84b709f21444000804d209600c489e843f0af617e424e8a88806313e40268057175e44fca7582230a9212dc25d84b9099e118c8a0913b09e2451435482a329ba0df403c880908aa0f3447480308197015c20440b5838e4dba04ac00d0291015e5d58ded086a032c81980cb012a015c05a8fe90a92028c11584b9096e13e4288800101da19848bb40b58a9212e425b851122d2131c21f831680af032c04a8549097212dc27c915b09be13c427584cb0002018c8b285f500ad025621a80950a9212e425b818509f2137c20d822b017e16ba04ac0cb032e06342a484b9096e03a40c284f9099e12ec22a800108c60ef462b885f10ca0f343df92f1012a026c82a4095844615e404a81bb016a00f47bf4197831a032c2a484b9096e133c25d8463013645820c6c435175e032c85e4185a5c215ec26f84eb0b8501de093807702a5059e10381c11e5615e20b2c43f0a9d032e6f680ca81fb115410f879881972eac06f809b019603f405180db220903f606d8ff081eb13e49708df309860004076c4eb00c503a69708df3099e12ec74840e38c1a059206fc0db2075032e06d90ee817f15242bd83170cee0d82051c2070c8d02662e1865101e9006600c860d0032028c04c40a787a6059a051d0c5217e023c05f8185011e42cc07e80a1a95e028c35591928133184485a408f830a006485f90b3014243040538099011e185485a408f8142430404c85e901be023c06581990d5245ec7c284cb0b99037e85b80990bd2008485c80e301be132c0348611001a3dea06fc64d0bce4b0c40e80210336081c06f8cf281c7065c04cd0b70c1a038c32681c3004213846818d0701320a8c86240a7a17e00648598185014242dc30680a701c7023c07186a90bae45ea071c08f01971ab40c69168814f42f4326929d09de149c29c84b5259611541e2851917ce0f9485d40a181c6029c85b80cb0c1a193407486110141032e05390b701c618341e983b301da023c06581a984d609c457d40cba2e6032c4288d4501d503b632683d302ce11740e1802101da340c68382a30131029e30680e3216e029c308860f229d029e053860f22d61aa48c140a78386193427088b31a0e4b3c96b81a91cd2399c12280a68353193494e84ef0a4e12d496584bb08aa52f4a1440e3a2c245bc071860d2315038e32686a9014a402407181638c224542071c6a9116a4a4415194dd011a058c071419b8bd23d840068d01206604bc7f441998bd2065c26592dd099e019a0cbc6112299008632685e7103a22cc45487b1039a0f6c0108d07162e3b52074c3d30bce3a0c40e84bb162e12d42678eb70c2203a20c9c0eb097631a20c7c4c317cd06362eb9170830b181400c41838d520a8c19840a1814245520bfc3d502cd05f6227873282e7511c33341718e060734314416989aa389a047c08f160645ca00cc0f7003100a62288664803300a40368018820b21cc958409f90ba4c02049d31b176d00a60149173012308ac02c404f839a1ffc462804f058d00a602c809100b2026c85f803b0052193408240298036023c02c88b510ba22cc01480a5013e024c299822b22d62c6404c40c19af222f495392c30f46087c06081fc815711749804019803202ac02c41678772315c42f84bb10e64ac425b4165a52221743be81ab03520a6410f930b1aea1a0a00cc0f7003105861b5811b801a001a04ed0c30d4a42e200cc11b003242fc04e913d22fa192404d9177038645a43558d0305323b5c27884b90d6e1bfa06cc16101b246420b0c6a30d4a45d2083c6ab0d4a464206cc6ab22e1027608d801901b2058441e90bf017e04c400d809d013e070c08383d303562bc43ff88c50bce4b5c31482670d5e45c20b1c12f20a9058600c815f8be204c206cc0290261000e00180d882bb000c31041578006240a0aac0031771054e0018940829b000ca4d414b800608920a4c003271504fe00192ae827b000c9eb41378006342209ac003187904c6001930e825f000c5bc412b80063b62094c00310e9049e00193648247000c9b9411f8006208208ec0030efa2ee408484cf09ba11543cc810d043e2c6a08dc019021f000c2788bb8821b193c24f85310ea104260018390813b46048b587f70139041e4058803103a215c9678ae701390416115915881fb22d494890b9054606ac0e190c081f7132c96e94890c122e5200cc01901ef000c2fd85ee81e337649e1949481db2b2c8b940e99ef641340018b79014a400a073c201039250d41aa40e39a9e3e0a070c42f19dd0266001809881bf09f486140d58012001a069c2c7039a008e13f8022819722c48b7916b03862f5a063c42f1b19029e00180a68183080419140bf8c9219348b340bb830609d2051c6a92959026e001944e803300648a68081013644f48bb81c322f60a6485f915b0c9a006c05191788033020404d8299003245148aa918b038606ac405881d10ae2b9c01d91828033020404d90bf00360062055c22b22950296217935a8033006414c80a522a645248a886a10c9a))))) (q (q (q (ReplayFast.packedGroup 6 0xb0e1ed8d8a858323842f342bfa36e0af632d86e88577003421f83f704362f8215bd3e728510ad602583250b86108a0f5c1eb116901be348806f06a90ace0ac81d0834f09cc13881a6855f1aac56542ab840e07f2153d22f0c964a02152c22315bd0a86a03829b82b20e0a042c64b01090a4e23b901c851f171c69d428d8026001a140cdd914a22f1a13fc64d0c96495a13dc64d0c964a0a13cc25b2359078e2938414833b078c0ce406f80de198a13bc6a70d52495a137c0db218d099e32580ae84cb4a540544263849e52c2130c64d0c92488a12dc64d0c9246c212ac6492471094e3d192fc849f1aa435590b0849b49743519258849748543519218849346ec35191be848f1aac35290ae848b08ec112407f839a0f7403f4241a48608fe3539244847314841ef42358c9243f2118c2ef158908be326864923d507e605281f8845b02947ed42298c9a192490c42278c9a3eba112c2250d461a849314225a4be1a9c930422188aa33aa10ec6a90d56482a031c4c300c5086e26185f8842b0ecc18740bf817e37ca108c4cb0c11083e21f821a8153192c054416b8a2605aa105c02512a901060c0804080cb192c03242099c26081c26640e38a765492057c5631179010601880e30412036c00c809b0082068c2a693d32672133c0ab80af02520b6a104c20901c6026c01880db0032153494e911a8413082c0e180e3008200c4104420b8416038c018820f2231082e0e180e3008200c4105820981b60822105c0e30062082c107d29d0a9a0832105c20b21e5083606d80188417038c0e1864d032d07d680f812f1f61063e00190fe8213042409840e3831a07d407190ef008200c40c780e300823fc408f90fe831f440c7f8812f07a6070c7b480211e221fe442892d7030e0e6c1ce820108521ac40c740e3a1de00c4a3a87ff10ae4b3c3fc81c32206031c32680e321fe22cc88485d70199082600c854d27a64ce426780ae83eb026c88241f18a9a055c99c41eda04204bc7d941e9a04a04bc7db41db8386341a0a9c60500b103f608f815680d74f4c99c85110a9a01240ac812702a6055c0a0806b027502be0248159024e054c0ab806b015a03f405741d98a9a4ce4097815782a615d40ab41a98382065e57088ea831f076c883415f916a526495340ed831e18fa066c6a1220d021ea55925280e335e440e930080ab19340524041808200c40cb801900aa021c06680ed207201c4326904303522b2a038ce151c32428c2a693d30386522426786c1214a01c427890a6823b4f4c2789046819b021c0208031032e006408e80cd207e076482040cd83da021e02a80410062065c00c8727010e03340f4815f0a9a4f4ca4484cf224644940cc84f1224d0666151885529b9033604380410062065c00c80ed21ea033413290f7038606243fc885d27ba329a066c03121ea117487b81c327ba03320afc5f50cc1021e0208031032e006408e8087277e057c0fa93d282bf1aa488c864d09c2446a043c031010e06640af911e833307c43268182823b00c40cb811d0031015e265933880ab01040188197003201540cc904104124f4c02b86a909e2425a02bc64d00ae2b2c84a42098412066401881970032010402a904104164f4c99c84cf097635341ea81291e91082e10586a9041a54a47f2420d840e09cc135879e841719341158acb03be19847f04209833200c40cb8019008201548208209207e07660ec864d1596410a104c05503db021c81f41df8c9a22f42f387bb1002215c96181de83b31aa413b9046833340e402ac1d9033200c40cb8019008201543268223008200c40cb80190e4e07b40c181e904124f4c88d84ed22590826020864d030600c40cb801927a6021c0fac4f1223d015602a910e81ab4f4c99c84cf0976118c891405580ae088c02293390976448c02a80d483e3021c88c40d581aa3dba0f6c1c3160907a622e82ff0c9a088c138826d254d07660208031032e00640ec8ff71fde19349e984f103063ff20ecc0410062065c00c81990446028c11581d9107e206c40f881925221ee442b92c3259e53740ef95292229077e103842f02f6062c02e839f0736155413e82790272141423e84be83b319848914199806243d40188197003203b408e90f1033243da08ed3bf21e503b6020805784561982020c09b0062065c00c8041211a4ce425d93d3099e15340e1907920d6015c84780ed212213b4098811d211103b60e186a1160e341c1e68fdb253a04a45fe93ab2111015e17485d72112118c843404181da026c01881970032015c0ef860d01ee0764111864d0082201c95281ff05c21534a3b41d984ee07620efd0ef0446193432384e1008208044058807103a4b0c95281ff05c207a42a693d326721d643ab84cf0f02048465381df2496183c07b92d483d33a2c9b081da83bf1a848844057a7a6133c2a684f124261934111925b03be49643508ec700ae3edc094902483bf0ba43b2801b29c649243358e6d08521b420ecd20d0332483a076c09b0062065c00c908b24a203b4908880b0146207481193d3099e13bc9238ec3077617cc91e41cf90a6062a0d7c5f10cc101f622e86910c0a17c4111864d27fa206c43881fb00fa104a0c7c6c901d501a600685fb07ee2a740c78068832f065c06f41ab8c9a07fa0cbc0db032d066e267886f096a4adc9a541978062) (ReplayFast.packedGroup 6 0x4063559132813f115404f40f18a964e3c2ed40838c96020a04fc09f10a103762ff832481a70f542df8071285213f426880dd08b212f44244005862a001485c40b19d16110ca7140058d76037c0028193062a039419680b101e2117432680d3020201b492183d50102496c1748af1009d040632686a100e20084040923e81a7117492083d51c1e0bb421687b710020c94a3d80d318ad03c6929923d00da49541ea832529062bc4462817081633ed47dc864d08ba01b410d8fba8117022c3d0925a811749740809250800b037c0c9831501ca00140458ded008e43fc0bb84472216192c1798433220a36241aa408b81ca0c540c980051ed2022c058808101e2081c0bb815d24ba192c0a8415da6e234cc71340f1a04e40ac0bb81b90c961752058c5c1248a407c0bb864b1589022e1d992e11be6133c25d808114ce022c6a584550309022e91f8169203d00160ae80050c1617d42d782dd087e1a4404580b101e100160c9831502ba3fc41038063030e441c002910a837340942668171036b04c4814417187b605c20cacdf305be4b820c9c31521dd05de16e822482df036c7b0410188ba33aa045c1b901160c1c08085c90a2e216a041caf9040e4b7a01ac035010504ce32586ab0461039618a818c80e7078403986f681870044175407f8c9a18540898563097621dc0f184b680c312e416f84b6804f5174011c02700760c5401191b5241e49343268e25064a06ec030801703da341c35094a080c30c9401d8315004649347d994a10d42009c01d83150046483c326807f01024922011c3150266030c011812f0266179418a8027081608cc3088e25064a05bc0dd80610032039407b8209099a081c1c387b9258605dc21793ef082905de92186a10d764902072d1bd0d42006c8dd402382660c5401180c3a42e1a843f48324804704cc2f283150046009c01d82330c224d3c7128325037606d41968081270e097c33f845502ee133402180c301ca12e42938193082d05de94b87f910ba05dc0ca8fb0836b46f435086bb2375064e0c988710d4221740da419380762edc438885d032a3ee40f481931f61065653383b882670c540998195242e08cc9a78e25064a0cb40b782990376483490983d306761fa20cac133025e0c54013864d04663894192816f0376065468384cc832b193445988a90c2246f48dc86bb01ee46ec79c91b282670c5409992171f4a4d3c7128325053206ec196920d07aa1fa404d833b242504ce01383150266009c71281bb0c9a22f440081890d76026c7b48021074d04ce8d38f8d0c9a184417480f72365008e09980230d760892011c027081604cc182803b054e008c8da920f249201fc0f68d070376389203fc03b236a22f440081cd058e341c8109421050e19bc91d94a100fd008e1538027081604cc182829f046618449a78e2500c20a640dd8019004604bc2f392c304ba486490b921319d6115434186bb0ee6065490a425d84ba0bcc45c88bd0bce23fc3d192c303b90976683902a8047009c20582a700c200640998e2503760a7c182803b065a097490c92171f4a484c906879b14ce3a0c45982ad0a661a3c21687b50045097671282330c224e1c12e80270816018400c81bb02660c14195852f05e6384c1038331179a342a198d02500423d0a196c61101ed0cae7de802124b90a7e1538027081604cc18291bf237a46e49a78e2500c20a640dd80190a5e1aec8dd92cb053e0ed458342ff8d521aac91c4133804e102c09942a7a69e08cc0784221807643ca099c233269e03c409941dd8a5e0882099c20d00c338941198049024e0bfc0ac8c82804f009c8818027041a0184040854d009208cc308934f02b20bfc9f981dd02650186013830f00c246dc7128305242206ec68390230076491c09794211f6a0ba491e429da046081c7018d0680c3009c187803b04664d3c71286bb01e206ec869829d06564894153827d065a48c490d806124590cb632582fb2506018493f432b95e618c214ec02705390ca606d90bc864b184402c4323a7a64ce42a6815903e213ac26f80fd0ca50c861ea831fa7a60b7c99c43158c220242187c27724aa09dc3559282847f2afc11f430b909e4de2159c81d009d0a76159820c82ef158c21781768227158c0894187830e0a740c54169840e05a2110c22100c9009e01394e0860b08a413f921083a3165c12c40c3a70e02b406181d085ff3894308823300924e1c12e8e5e8567389411980492842000c15942f7840e2b8a013c611009611e41198027036106d67dd9301248502c62fd8a3c804f02c401381b485eb17f42f08664826704cc2f1812c8493092435286ab23b90a6e09784f105363b5a160c3d505810bc611180db05ca0df2176c86510ee21645cf42e987aa2bf20a0c42f28a900be09e802f02810b9e26285ac8103182c04042e5a7ba0062170c39f077a10a422a842085bb13c4426949716e20b7216fc4cf092d0b662a5948a85ab152c0abc409216500be2a5802f1b3905062a5807782ae12da017c0770282319c01784df064907460e881b485a34e9498041eb8d4207aa0dfc4a7037e1e92167c527292d0ac630a82b109e22e6a10dc6a119f9018e21f85fb1e1237cc10d80010b96018a166c0db21650b2621f836b0a6e0b22165d1bf0c96469a164c4691d690ade1e982b71b850b1697e92930af1)) (q (ReplayFast.packedGroup 6 0x507c197407380764344082807900e6022c1664109807600340194105857a01e2081c43f0d225434107800117c103061ed86be80f301cc002807900f6432486980c12196117417890d88183021c08990ca80f301cc03c807b8c1a03da03cc2bf00f2175c8d3864d237a03948dd4079810e01e2039c073219501e6081865c80e7001403c803b00e6466c03d810f23a101ee1118283236901ce03c81310c1a01cc0aa877d0212133c26e8455021a0ef433e885f043e4a9403d864d18ea0be40d5407380f204c409a824900e601ee11582be80f300ec03c919b239e01ec8e88031239219340c191b480f700ec8cd844b236901e603d809b0182088c01881050c9a0afc8e191d323aa0f4c15180db05ca01e2082c0c10062041415f818323a9041632e845d0446069c8de91b323721a841e991bb10c603ac3708ae48183465c8cc91a3233e1aa4060864d233a10d42b240c19e16370c22e84cf25c2467203dc0c1020a01ec32590da80f71a442f8860502064a7c45a92a500f6088c08992fd27fa46fc8db8175028901ee94f92e9254a1a442f891a5232e0bbc14181fd043e0804a4a86630ee601ea082c0c1057e04143258087234a471c8ef91db04460a8c06d83d3228e05d4431410581820afc08181050227088c0c1828323bd041601d919917fe2bf2060c1030c9a0414302807d003646948cb91a323420bbc06041058c9a1174081803b25a2356494f88bd0bce4b2c2c085570f7e4a94978881d162e2ffc24784ff0446201477692fd035a025c15c824306120ccc0b6811510961fd474f844b1d01040e9bf94b281e341f47a8806721010396350865c81bf193481740d38c96193489440c7846a43d2040c27b010102be32590c681030954918406580ca192411340659f92192c7d5400581ca001418a905f00ca46dc22e80af018e029c04040c78c9a469a032c315000a039405780d3234e1aec06391bf0c220924032809b23710196785843328aa4a7c22a804d08524a94974841f028a149c03240d3862a001407280af0596031e2a484b91be6133c25d8463010302048dc40af800a0c5419691b28123216423f408b809a152c0ae408784b609e432591d680670fdc078400580da021c01990790116424c002832d210e024484586492122098c3cd8509253e4b0c3d192e9015e0064a74822c815f0bcc30881dc812341e406380af0c2a424c048801b05150246325929f254a0242063d0930c96098c94f92a5012202be32d904e8123192c17982ab041101fe06f904e8067022c043832d000a039404880af00660834a7480c70d564214854807f1fcd031e30a8d5701a6029410a8130806718440728005010e022c048832d015e0834a748103049e355c45980d3256e1aec01980c703be05447f140c79fb2031c84040d3a15241fc1338fde815f355c84c907b0d560834a7480ae8123034c30a809081a70014043808b049e184406990390c964122069c01d117a40e42b18fd2815f08c47ee408b80da0cb40438315210e001407290910116422c835861100b2529c00d86a103f1022e84390790c2237cc00e84bb1fb6081c04d801b211a0f4c36085bc810f0cb400280e5062a021ca74865b011602bc30886bb00660c14069822503da092c03f816881a7078422e85df1e164092057c31501ca001419680870cb6022c922923d0c921aec069408ba9d2020435d93d32672133c25d808b0c22016426684632426494432681128117490480f920d247a193432e8ca70d42207492183872861021e18a80e50d76026c0578019010e0c14082925905ba022a082c315015e021c0728229060a05c422e9102810f02bc07283150d76026c043921324a2496432682dd04660732043c0af01ca0c5435d822907a62bc40f185e7020a115422e8109010d078e0f19102815f08a407283150c22001404d801d04ba097c7f8821b015e43ba12fd10b0c9643ba12ecdf325c212ec2678463220908ce350925a820b0f4c62b83b90976217c25b8105220505c61e98c57097612d425b84cf0a4e31d416e817084530c5419690fe80e7193432e4033806601ca10dd10b05ba52e2104c01d1fb507b681386a32055078e32690ee83c34a7c952829d2421073632e91028373036c81941078d82062a078ca890aba10fc2fc828480e3036c083404f809a0f9a002c0050206039418a804f1c1a38247a980f1065a4eac843831f2126192435d908f051641e4010908d0be204c484880710b7e50a422d84570fa613f425e85c483270044227950d17c103c618a804f000a196c845404f862a0014072832d009e11740788193037208a40bf41b98d7611747de8fb90c921a8c78581b381363eda0c9c3b327a64ce404084cf097629d46a540f18d7611747d8924101e2491432486a30586061e04d923e81e30ecc9e9920d0102133c91f8a67076e0acc01040d3a4821a8c32e404f865a039418a80050d7603c40c383d5013e494c06981312906073457887ff118a013c998862705d2315c342845515460c12069c6bb013e494c7738ee302064954350819324ae0c140694193864a4ce4a4184bb0a05061e32d923c81e3196c7da409f81e2027c4694177809a0b020b8c30f15f905a692986a324ad0576213842508ea2c4c5d4843c82a31934352827d116622e49678831031206ec308904905de0a0c13a821f0365) (q (ReplayFast.packedGroup 6 0x1e47b580130076036c1758f610486049c7b781711e9101e62fe806500f203040bb81b500260bac1d580cd221106d6060807900ca05dc00982eb031b04c412241778346407c9068155007648ec0bb843503e2093c91e417782a204c492140c18182004c03c86a50bca01940bb81a7031a43e20bbc0db05d6092c822414d81b6431c0939048818300ec03c86ab00ca02d488b40798bfa00ec03c814d00c6030487780c100f206d41d59101220619343309109220e07ac882414d818201e40da8065203e053491e843502a90536906923b0346093c1918154818301e403280b500c601940da8079016a053406d817701f243cc87c854d292e43ec06081998cc243da0bbc01304aa05dc82090bf27a60eac33084cf224e0664891417780260eac0bb823302e2030433090428467377481f4177802605c4823414d80ca06d403c80b50026036c1258127217a0eac33090c50182430205ac17721e101e60da8065029a090c11981a3203e0554017856b210e02dc05a804d0a96109c22a88e7037601e2121c06502ea08ce009823e82eb2aec8788233222d0536032814d21de03e487890f321ea031c0098127276640e20a6c1b502ea05320e3c17120750536032824304b20c1488391010262053488281c707b62c1c8844259834648ec80f8155247a049c1274243860a019400982432481093e2b59087016e01f405a424789e22e9a121c1312486026c91f8a67038e2c1a0bac1b500ca090c123824f04aa09640ba904902e244a20bac175208204c412dc44b224d05d60b88131208e0a8c06082652086087c0ba4259a07e44842258131223d095689281712089093e06d824b01b6049c85e8131218a03040a690c08497049c86142479576443c7f9910d222e049c81e8223015202dc22e8312848706d403280132226443409891150182026c888423f887e15740818a890762101c134950a836b00ec0da42338a9600bca4b903d08964452118c60518f106d603781b500ca43fa05ad23f14ce02d20dac065036a06342eb8177957644342a681f1086a4f4ca4b903d221e133c0bb9114845310fc29a41b580ca026c0c6806f157606d432d82fa836b2aec8889117221a071c17783db058a40f40988159222a2e9c15184cf0fd50636878806f80260baa032c5fd00ca01bc0c640ad800213e2037c03b00de02b403290f3036a17940d38bab207d06d67fa86a90bca44642178571223d02b60378065031a00ec355912080df0194037803b1ed901be0da8065031a00ec0328ff500de019405680db086a42f2056d1190c9a10bc1858661223501be032806f00763fd2037c1b500ca08a4037803b04fe491c217830b01364922037c03b01b6446489090bd085e0e54098911f0546112c132828f207e087c88d8d470092056423780ad28ce01ba114c18d0076448406d90bd0a9600bca4b903f03e7112c88f41b580ca0882074c05f21e501960748f3d01d201940da81f31ece3da42f281a701b63d240f88f6083e717940d98fbd1f6a1a9c21785711f7506d60da8f671ed2179435481a70a920c341f08f5e836b3da40d9c6ab1eed03a603280e903663fc419080d6836706cc81586a7036906ce3558ffe81d30f5403285e503660c8407482310bca1aa406d90c503e642fa0d9c3d500ca17940b781b3045208c60308527258e440a114c5e50d5652dc0f99128836706cc88586a703af04c488441b38bca1aac0d380db209200bc863416fa1de037e35590fc80cb037c79e80df00ca06cc0b781d71f6a193421794550cc23eda0ebc0db1ede3d84326842f27a607c42678e6d1e9105be7b4843502dd06ce06f8f6682ef0a8c0ef40df80ca037c0bb81b303c60ba20d9d2e11be6133c25d84630cc244120bbc2e90c9a03a406d90bf0cc207c489181d720c1037e03290ef07aa0c7c07c406582ee037c79e80651ece08a47da842f28aa06ca114cf6f085e51547b8815f1ab21154a2b40df82ee08a411882e90c96037a118c22902ee0a4c174422982ee08a406982e8845b026c897422982ee08a49088305085e515404d92128453031c1ea80f921ea10bc1c5945525e640e487b8455026208a20bbc22d02ee3da40b7854b1eee00bca4b8f4908963dd20bbc22d02ee097c325809f04dd05de116823102ee0b04000804b18de01fa118c2d102be036c22a82c10446234c0259032845b3d9c04f80f921dd08a612c8280844f11e4140422595824914351924083d3179c961885702f607a210ec0db1a0631bc151905683db09140f681f302d1086e17782158546340c758938c842713c437f420f870a3ca43489390841b0834350866124b10836330925a841310bc1e98ab926364b1a0fcc857258605ea0f9c42f0ae107a615b925083c307a4846417b885e4d5c0bd41d7838e22ac0eb41df844633ea0eec3ab249906fe301844f0432117c9d18665042607ca0bacdd9037e05d424141cd889e1ad20e2c24b0d561a9491b41698d7205a20dfcdd90b4652520b3cfb502ce408a0d5c1c1081d060e10f873a82eb11241fa8c3e82e3180c6ee4033807600ca0b6c64b055d05762e8838c82ab2aec87f41518dae08fa0a2c5d9037d023e018808e822b08748fc4113848e0a2a068c0d10009043601380048047008c002407380e640d2054c2230151041622e92ca80f311d434885f10c7e072428f81c50b86) (ReplayFast.packedGroup 6 0x40ea010c1c1116a0234402885d0101002600480c1006e48ec038803323660104120923d006646cc06481f50042061a064c0332366076c0c34037859200da062ca0102e500de01b80b30082026c07d40378186015c01b4043825e010c0718159174e13ac26f8393018a04ea03bc04901c601dc0ac854305ce0e4c064813a818343fc00480cf0296035418c80330062030206ac03305aa0f82067c009006602cc0208245019e000c09780191fe2081c9c682f32215033e059811f0082030612280b5917a200405a8207256a073a05ac0331e86154c07940b380664332040c299030500de001804900ee05640e8853b174e12c426f8393027611bc0a28ba1180e02cc1d48a510bd219ea004c00900e2052c29b8ed70d16130c15a40098066002402081112365002609a8037010202d400481310136133411281db247d02d601b8081006646ca004c00900c9020600680659dae13c4a4b868b054100de09f860d006604c409a809b01ee133491f91b3044a076a019c081086200ec01b9101006601940498081059243fc0609109016a097c88586a7056e08c488240c18066180436b81d6816b1524054d4e3069a3a2a049c00b00f2180406040818102440c0198093024643d489480d30d5605c2049c0d5010300ec04d8141034600cc067812308be06ec01a860102ee04c404093eb100e4bc495280a9012643cc05a903e8127024404940a9a25e43dc05490428127098404990f0810300cc091800f0c0243eca5b808118de411a0bbd433019d050601980cf0246442c0f190ef001e00cc30081d70d4e31bc0a040cf807600dc019823103c644047f89105019e082487f41718066003c3009433208231bc87a4093a22e0bbca19903d04a6024a0a0d4332075049609a92428247180402c876501d608645d18663098a19ac29894e280d312ec034409388ba219443b8093194d03062f081a10181033e037803280f307941444071805e0552034c45d215500ce01990ef00d210c401b4033807601a42188037220201a42188065006600dc87f9107001617f40a0807907a604f40ca903b04be31ba019c00b078200ca034c07121ea033c0388069007643c487985fd185e117c10c82d305220c9ca19903908ba19a433184290d2200fe5c790f6806b00fc301800f08be0864227803517f900fe10c817d007d01c603480712206003c06d8123217d033e034800f0346180c22f8219007e113c5fe8733006901c62fe80cf0c9a01a4007817108be06ec091812f00e204c410e4071801e117c61781e50522048c193831b00e208640924171819e01a40078171025e377481d4175a10e17041624171985e117c0f28291064e0c6c10c818d024b50443a9866b2a39033e2fe8069034630bc22f821928224f241699391052218b406740ff8d4a0402034c069006e43ba034c06901ab00dc88140698076035407f81710bfa00dc032864d0756083403480a5024901a6034806482e3035407f8065006e17f40b8924b0c9a077435088b70bce21cc42b806902f648ea0b8c0d501fe019401b864d220e17f40a0861900d207a487f41418d42075a06ac03700ca17f406a807980f24412092c079247d035607f8065006e193406a812503da0892092c64d2202050487f40d5872a002c32685fd031a442c0e38131031e442406a90b8823b17f409840ff806e3fc2076c329220103062fe80c081c3002c75d40d58a5e142495687a308522b8c10080fe81830c0c2f0819c807f003c0e681be806f030401f803701f21534a4b94b4818300fc06f8036807f08ac032800b006e1aac35485e5034e036c0a6803f024e0472027c0db207e049c85e4037845600ec01b80f900ca002c0a480c1009e00dc0328069018d030606a804f006e43cc87880c720c23fbc87a845d085e2e3c0cc404f8182013c060803700ca002c2f3881d2586038487990f51a0240e2070c0650006030603280c101af002c0a440d580ca002c09340c1806e019400585e72586049c8798fef21ea40e49cf842f21e100de1158036807f0eac862403780ca00dc034803e809f0134114403f807e036c86382ef0c9601940058131042a431201fc03700ca000c02780d3007d013e001800b009d00fe098803700ca002c01f817104b644a205ac1f3224100fe032800b029a086c8234037807600dc05a8037018200fc06d813101ae193406a8435032a0f4c86040d581aa42fa06bc0db02ea049407080d701da3fe20bad2e1086a133c6e190c0824b42fc89180ed9d9e4f4a070c0db085e5154860912d27a607c415184cf03be410a01fc065006e067c0f3803e8183036c7fa90bd086a4ce488c84bb0c9a038201fc0ed00f100de01f80650016035c7ff8127006e3f4a01fc065001603040aa8175221a445c093910f05de40f4111844b007e0b3c88a40c180ca002c06d80c1024a053486381492252034c217945500fa44ba092c0db00ca002c32582ef024a05dc0988215224e052486241778c9610bca2a90c1024e04c4821844b22590496177864b00ca362409240c181b6448485e8127006e40fa03cc00b03ce067c999829105ae18fa032c0791ed208ac03c8065018206cc35486a51ed6004c17583ab1fa1030603c8f67018201e4032817700260bac031801301b63dbc7b0817106463d220bbc03b016903367b081271e91030603c8f6700ca)))) (q (q (ReplayFast.packedGroup 6 0x35600e8dc281a7007467740cf803a4b2a065c01d2559032600e8e6c818f007445e40c3803a4a7a060c01d082d02fe00e8744817b00743a340bb803a07f205ac01d03f502ce00e81fe815f0074168404b887e16dc15d82c90bf600ec11f81b10002012a056c01d05d102a600e8dc6813f0cd411e8844810b02140024099803a179a049c01d2701023600e88b4810f02a4049407f837201fa042c033101e40da034c3e90c2a01a2038c05f022500f6013803c80d30644158405f80be009c81b4031803a0ada013c033008201ca00ec0a7006200740698027015900c600e803121e9015e03891e4806300c4053864d003a009c86e40318c9a00740634027808200cc869864d0101007600e80270062097a025c43f15b61a1c26f8239013100c606d80af01f1007600e8030808f392c0a183030552015a018c549030a12e425b85cf08ea119c0908a9f0ccd0076018801d002e13e402580470076018c97084eb030a137c2e180690136119c05f840328ce504404f406989f2012c02fc80f0009015e308814303aa06da013c05f003a005c32d8057004e1934872805f00d20104035807280d3009c326864b0cb644a2013c01d002e017c02b865b004e021404690f4804f007402f865b004e005c02b808123c6479c035906900764794034933880af0ac401140278cb6017c0138073010e047c0f84027804e02cc040801d0bf6017c086803b23ca4f4c3308057099e47a4a3684d68167196c06340278cb6017c18280b30176010401380b48177469c32691b681670c140028073008202d204fc01703de40dc7f690e105b6439c05b83dd1579017e05e800700be17f4308853c80bf02f401980bb045202cc05e80bb003a10d402f80330452027a05ec033009a203c05640bb806602b205ad1f10c9a478204fc64b23fe027c90040b3a3c6007402f809f23c90216117808523cd02b6872864d21b9028e5d58b430009026621f84c3022d00c60198030807f00cc872401d8132007401f804100660afc020864d0066469a01fc099003a01040198031010219347c98041006601cc01880db03b2006200ec01d018e026c056801d01d2028c46985b708aa10a401f40a3814642da056c01d018e00747b382bb21e102ae2f8813107c214fc113401d8c963ddc04c80d3003a192c01790c70147036c12f401d803a00cc039864b20923ffc051822c81330264053c80f0219026686e80990c9a439204cd0dd0c960264053801b059247fc2a480eb0eca538c26280770f02170a053c0a71f4647fc0818108814f018c8704099814e437401e864b21d900f61ca8df3015a37b45d584f925c2152425d84cf0a2202ac2f4809b013215ec18b846703a61da43a887570ce2199c676831d2872095c01e84631f4102ae02c80bf0836198402f839500b202fc31784290a9202b421c85c30f021d643a886550d020d24530823704a200f455c8fa0814f017c8714097811a025c053865d01f2000c81c40a780fa02340d48f66812f020406f408d846a0206020807d8066432a03bc5e929ad01d606d914e806f192c01b88bd05460bbc3d1883501763a92038c033235601049154065885e405202ec16d006d014622580378c96008601d8009a202002401b802115fa0f4c0959104806f02cc010804122161a9c09a9108804302cc00480370042019402e820100a2011c223843306aa4412032c051008e0b040978f6880a34a7c952804100a20174103902b1fb60a9432d900480bb22cc9678eed020d0146020802f253e4a947f882ab0602442a01bc0b30082442c35191068043440c004805d016600dc02888b50066008400c807700fe04bc03281c107aa3c42010c0090166014445992cf0bce2074010807102520192038c0ab0d8203ca032c0b311664b3c429806525ae01f47db402181660144044812f0042019600480b311664b3c2f3885710a6019201bd103006e22d4948929f254a179c9618075103a088c776845d020a2c5c9cf92fd255215e441f82050406025c2ab858707a20f3c19982b91bc6377c4254037806e02d400b88b3259e179c42b80330aa6019696b818b0312039c0f0405d816601040b4805d01b201c403b8065022501de22e80ca80cb0914097806480e302cc02081ed00110176059804102d200240f6805d02261174053824d0be2020202ec29b0489016e25c84b7099e12ec170403791664b3c94f92a50bce4b0c3dc82071a0e177c217805b00ba105415592b5031606f422b80bd0216156c1888c730271005603b8014801300cc0d1800900e600dc843856b00e202340208eed254e081c2e082d9203d023601980730082089412080390cb648fc0e1817480e3002401b9087006601cc020923b247a01c4270807d247d01c61128151024900de038808d0066002403980370186058481081ab1f6502360388033001201cc01b808d09c24924111866f02f2081c8108b411d8e3eca046c041249e1a8c353924b113a4932038c08d059200cc046800900e601c401b8689087e13848828c7b01690236019800900e600dc04683fb018605840b3408d801200dc038803300e617ec27080411dda081c046801103264ecc928408da04601f48124071801201c4019807300820b242fd818c80e300dc019800900e601042fd8071010300cc0398041031901c626583fb04ee3b5c92a40378012) (q (ReplayFast.packedGroup 6 0x50cc7f4402581b600540198b432169008e06d803b2179005606d8015003208ac0ab90b7021a42d403c90c700ba00d409b90c500a202ac03f40158076005401290d10072008c88f90e3008200dc8904039845604c2012c221002b0434012807d004a00e408981c1002a3d9c8788095012e43d200ac0250072020400a804d0a96525c17f8099103a215c02d40158072044c0e080250102005410f8f6721fa43d409486ab1fde030c217810310e6041c22a8d47207100e6012810d21b9009632d8015021a009410f90c90072439402190371eca050405c90e0808704340128015043e432401c903721ca010c02a813321da01ac870405588ba10bc07d9426808704a4012810d1fd900e66a3803908aa43a419186a504fa43b4041815121c202bc7b28027825e3fb2012c015043e009c02a8323005e351c731812708aa128402182490902026440e83bd099e2514012815d0e99010e10f8d4708aa049c731811303820694021810102b2012404c881d077a133c4a2802504163f1c067812c80871a9413e8043018d0156111807300e2411408980c704fa0694021c801106a062c0fb8274804f005410f80270073038c1738d471cc60dec5854027802a088c039811303823d240138073002a088c824812902663f4a00ac0430122005402a8f66802b010c032802b002a010404890fd21e21aac01880a921ee0a8c01c90fa812302440784015802a01ca048c27304e24a54059406580860194865808121fa071407990f70152030c14c826d05464ba487d94970c0e084c2938773017901960948043012207c40324091804e019607f80f08087015408690c921ba3d940948fed040e010c40c92a5259e062c13580c280ab015408690dd00aa005c086806500d60c84870406b886a439499c854d01fa031202ac169021a01f4039801702b200bc035824721a6015486c82a302310196141806500aa02cc40d9291021a43b40d6827101cd019601d912100aa09bc01990ed01661e8c049806501222d0c8974093806643b4158823b0125015606d82ef218e0bbc02a90ed021a09cc049c03b2242024c05880b5029244a205ac093016204e40a640b18026445a049ccdd1eee3ffc1ea8093011a10bc89440658056445a02ac27301e1010e10380b48017026c019800b0d7603e2014c5270161002e071837b05ce0e4c300869300160864014400b8d7600cc173802b21c21aec0088033026a0454005837b01c6010c1c9400b806600fc02a837706fe002c17e9453206e05040188fa080871a4c2e580330d76004409a8115007e01540218065277a0d3c34084550216439a032c1350d76006c021815b0066004408a803f00aa044407080ef206e133c06480d500c9015601d91e500aa404a088c15b2a1d010e019803f0022045417a842902950056015812700860052069c03b02be483a03ec07d23290236046885d11a616dc2a5845508520ef49f080d281db00d407690bf2066117408540fb820e066c1b640f9953642d2067c527019d023e09c90e4806f1a9c01b406980562f8a002c069000901e6019808e808f011c086400b801601e2078c123003903a60f381c880b318142fb805881cb180c69c820f052d02261ed80e8806b441406d90c0802306bc0084009806600248d340118076029c00884350112438c01a91ed113647ca044c06b004d00d607280f10a9a00d404490e90d4a00c4115866121cd03c600890e0806b03ac9e984c50069039600890e11fda4394044842f27a6133c06481f1206d022601d8057862a438a01ac7650036538c2cf845100ed00462fd8035009e059401580110646009c05c90e4809f50c401140118076013c00881f101c9013e01d872700ae057c0728089009d039601390e2806b00cc01d832d21c600cc0b290e5006a07c405c40dd8cd2198c2529298818b00ac81b90e901ca044487540b98bf604c401590e9206e039409c86a523ed019e1d580f923ed00ae01592dd09d6137c6df8449072500ae2658d4900563b5c011402ba5ba132c2ff83a92912352444e806707ea00ac2b68c2b0d9a031436a4067a5ba52242ca84cb0bfe0ea401d889d264200346a482c9099e019c393821102d603ec05c87a500e6054c0b080dd003a483c09080f082c300ec2658d4900e60b2403386ab01e6448c88d81212085054e2659489113a019c39382c901f64b742ff83a902d6165401d821101721e9487290370242438a06ec01d2421019e06e85d702a60dac2ff84cb0076480408d84b500de3e8c26791a500ce026c9044153899600cc0a993390082055a0a9c03b2242054c0b08f7682a7054c0b381698382044a0a9c4cb0bfe05a44328033096a133c75b815323b505a60198161113a059c7bb90db25e207049f5913482cf007490c409f816a2b8c3e8809e82bf00748f74021824e0082025c0630095054608f8fec828311740a04021827240da00ec01d0041002600e8008829700749ad4145803a0b020a1c01d0411039600e80e4828300740bf413f803a4eca09dc01d058504e600e865c8257007457e4125803a0fc2091c01d02bd048600e83fa822f0074a1440a5803a0292089c01d032d042e00e8f0a821300746834107803a4e7a082c01d0829040e00e85de81f300746bc40f7803a4e32079c01d159503a600e8b0681cf007495340df803a3a0a06cc01d28a9) (ReplayFast.packedGroup 5 0x21c8748029002a5044008803b292e004c00780750066036c06f8162801f001401980150036005c2fe8727001e00bc069402980b2001200dc01f003600540029411006618448748013000200967cd80ad01a5007e08e8004803703ac262801f000a2f9c2e5801b001500560088154800b00ec0868029004a00a400a80050076026c000801d057e46ac0a191ae800b00540148073021a1c9c01d919b000a026c0a1919e8053043c020810d005243a4009802c805f4394002803c805b0104086809b005a005401d80a521ca37cc25d811721c60f4c8734029805a010400a810d002203ac00f82e709762f9c2e5869300360dcc8728029024900b6086804100224f1a012d199004700040044015802a00440ab40218002007200dc0eb098a1d9400d85490b8601da00ac041021a004400a8ded1536006200ac0411fd9004e35286a123ed003e8f091ed202207e40334007838a007487686a321d100168728bab21d9000601d8001002a00cc02b4001804a008c00a822b000e000402280490016003c01f9125008e185c002802d2666448c8938f6f03760222007c023000e012400a8033001e009400a800b000e0004019822b08ba0c5487486a50026439c085813f21c1004e02c8014801f021481b4007804600842a68527004a005400580ff000e43d466e828d005e032a003c023004215340128015001603fc0038013001e00d2009c007072a008c010854d004a005400580ff045618440c8809305de33740238527006d001e01180210a9a009400a800b01fe149c1158013008e3374003828d01620bbc01bc21701ba1d6c05f92e90185004e019803f21da438417780130236049c81b845d018221dc3d180bb04020392010c025004600540199497062a00fc87586a9001e00d487080130041003e00794330252117c61782d3181e002c1484035806600fc7f6842f01b20164873402fa1e210bc7f74025804610d42a59497296e00bc00a80d7009a00ec0128f6d207e33747fa80b7084a234c5888455029e510c0614025804610d42a59497296e005406b808b009a023401990f121c23dac88b82ef01ce087c9cb84272222115409d4023804a008c00a803301b642d401b80350c2e309c0518bef00020ac47b08abb0142051201bc0db004a008c01b8abb07a600c435580610a92431a01bc61901b6009400a8033216a10c47f490b70456004c03780630a6e01b409e809d21860a548638147218a01a438182ef179603dc02980d115a500960118015006608ac06d90bf216a01b486286a9004a430401b8155002601bc861813f00fe38949ea81bb0112033201bd0c1217e00ec06c80ed085e))) (q (ReplayFast.packedGroup 3 0xbdc00c401580420004877401380020054196802b000a034c00380130096023c81b401580960cb4002802b0016000400990e51f363abc75591e121da001c08f807b23ee40441038509021203dc3d181cb05c6027a009c01d21dd0046196800e8017029c005400f8002034a005c00f0076008a002c0110016055c00285fb0016013c07a80110032010454d400b801600cc007c00121bd002e1968005800a203c002801b002a00cc00785270a92439400f800b21d2004c04c8017258640dc0828026801f001400d8033010e43a40078431025e439402f8017292e004a00bc033007604e4871400f896e12ec00280330036) (q (ReplayFast.packedGroup 2 0x29c8cb85fd000a04c408a4007800e000400e800b0006483404d80312425002e002816e800f026c0c0810d000200140058115026a001a005c0030302043400091f3006247b2001c32d002a43741968005002a43b401590e90d46002c00982bb21ca004400681810bf6000409f80c7206e1e8c09780032022) (ReplayFast.packedGroup 1 0x80a7001d00060008007007600240539197000647b40028025006204ac8f983cd01d10016003803b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37026 : (runProg 6 (evenMask 217) (s37026,get4 s37026 0) p37026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h67 h74 h75 h85 h89 h105 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s37026 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z6932,(R u65 Z20 65)⟩,⟨Z1095,Z4442,Z7604,Z1095⟩,⟨Z1866,Z5225,Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z6118,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z296,Z3680,(R Z7112 u85 85),Z296⟩,⟨Z1325,Z4722,Z7816,Z1325⟩,⟨(R u119 Z2023 119),Z5375,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6359 u89 89),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R Z617 u74 74),Z3873,(R (R (R Z7239 u10 10) u74 74) u89 89),(R Z617 u74 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4922,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z5574,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3052,Z6540,Z3052,Z3052⟩⟩,⟨⟨Z883,Z4174,Z7458,Z883⟩,⟨(R u96 Z1649 96),Z5028,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z5813,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u119 Z3251 119),Z6784,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3525,(R Z6983 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1159,Z4506,(R Z7650 u85 85),Z1159⟩,⟨(R Z1919 u97 97),Z5268,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2648,Z6158,Z2648,Z2648⟩⟩,⟨⟨Z335,Z3741,Z7143,Z335⟩,⟨Z1373,Z4754,Z1373,Z1373⟩,⟨(R u112 Z2065 112),Z5412,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2895 49),Z6396,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z653,Z3982,(R (R Z7264 u10 10) u74 74),Z653⟩,⟨(R u96 Z1549 96),Z4939,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z5614,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3101,Z6608,Z3101,Z3101⟩⟩,⟨⟨Z934,Z4238,Z7498,Z934⟩,⟨Z1749,Z5068,Z1749,Z1749⟩,⟨(R u112 Z2434 112),Z5955,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3326,Z6812,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3614,(R (R Z7045 u10 10) u74 74),(R Z192 u67 67)⟩,⟨(R u32 Z1210 32),Z4570,(R Z7694 u89 89),(R u32 Z1210 32)⟩,⟨Z1957,Z5317,Z1957,Z1957⟩,⟨Z2677,(R (R Z6194 u10 10) u74 74),Z2677,Z2677⟩⟩,⟨⟨Z380,Z3794,(R (R Z7196 u10 10) u74 74),Z380⟩,⟨(R u32 Z1425 32),Z4799,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2162 u10 10),Z5442,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2971 u50 50),Z6444,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z706,Z4046,Z7405,Z706⟩,⟨(R u32 Z1580 32),Z4960,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2333 105),Z5669,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3125,Z6718,Z3125,Z3125⟩⟩,⟨⟨Z992,Z4302,Z7522,Z992⟩,⟨Z1799,Z5119,Z1799,Z1799⟩,⟨(R u48 Z2467 48),Z5998,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3388,Z6850,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z276,Z3647,Z7086,Z276⟩,⟨(R u96 Z1247 96),Z4654,(R Z7731 u89 89),(R u96 Z1247 96)⟩,⟨(R Z2001 u55 55),Z5344,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6307 u89 89),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u75 Z545 75),Z3849,(R (R Z7217 u10 10) u74 74),(R u75 Z545 75)⟩,⟨Z1466,Z4900,Z1466,Z1466⟩,⟨Z2223,Z5511,Z2223,Z2223⟩,⟨Z3015,(R Z6499 u89 89),Z3015,Z3015⟩⟩,⟨⟨Z766,Z4110,(R Z7428 u85 85),Z766⟩,⟨(R u32 Z1630 32),Z4990,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2361 48),Z5747,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3182 u54 54),(R (R Z6749 u10 10) u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1025,Z4378,(R (R Z7567 u85 85) u89 89),Z1025⟩,⟨Z1843,Z5192,Z1843,Z1843⟩,⟨(R u112 Z2485 112),(R Z6058 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3452,Z6895,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3503,Z6940,(R u65 Z62 65)⟩,⟨Z1103,Z4458,Z7622,Z1103⟩,⟨Z1870,Z5236,Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z6125 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3686,(R Z7119 u89 89),Z300⟩,⟨Z1348,Z4734,Z1348,Z1348⟩,⟨(R u48 Z2035 48),Z5382,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2862 u54 54) u55 55),Z6363,(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨Z622,Z3877,(R (R (R Z7246 u10 10) u74 74) u89 89),Z622⟩,⟨(R u32 Z1521 32),Z4927,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z5583,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,Z6548,Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4190,Z7476,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5036,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),Z5837,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3260,Z6793,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z180,Z3533,(R Z6990 u89 89),Z180⟩,⟨(R Z1173 u55 55),Z4522,(R Z7657 u85 85),(R Z1173 u55 55)⟩,⟨Z1924,Z5274,Z1924,Z1924⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6174 u10 10) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z342,Z3760,Z7151,Z342⟩,⟨(R u75 Z1394 75),Z4769,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2073 112),Z5416,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u49 Z2908 49),(R Z6404 u85 85),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z660,Z3998,(R (R Z7271 u10 10) u74 74),Z660⟩,⟨(R u96 Z1559 96),Z4943,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2303,Z5620,Z2303,Z2303⟩,⟨Z3107,Z6624,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4254,(R Z7502 u85 85),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1759 u97 97),Z5078,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2453,Z5973,Z2453,Z2453⟩,⟨Z3335,(R Z6820 u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3618,(R (R Z7052 u10 10) u74 74),(R u65 Z231 65)⟩,⟨(R u32 Z1218 32),Z4586,(R Z7699 u89 89),(R u32 Z1218 32)⟩,⟨(R u118 Z1962 118),Z5321,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u49 Z2698 49),(R (R Z6210 u10 10) u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z386,Z3823,(R (R Z7202 u10 10) u74 74),Z386⟩,⟨(R u32 Z1432 32),Z4816,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2168 105),Z5465,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z2988,(R Z6456 u85 85),Z2988,Z2988⟩⟩,⟨⟨(R Z720 u74 74),Z4062,(R Z7411 u85 85),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),Z4967,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2338 105),Z5704,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3134,(R (R Z6731 u10 10) u74 74),Z3134,Z3134⟩⟩,⟨⟨Z1001,Z4318,Z7531,Z1001⟩,⟨(R (R Z1815 u67 67) u97 97),Z5143,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2473 112),Z6018,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3395,Z6862,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z283,Z3656,(R Z7095 u85 85),Z283⟩,⟨Z1261,Z4670,Z7747,Z1261⟩,⟨Z2007,Z5353,Z2007,Z2007⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6315,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3855,(R (R Z7224 u10 10) u74 74),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1481,Z4905,Z1481,Z1481⟩,⟨(R u105 Z2227 105),Z5520,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R Z3023 u51 51),(R Z6504 u89 89),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z774,Z4126,(R Z7434 u89 89),Z774⟩,⟨(R u32 Z1636 32),Z4995,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z5753,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u118 Z3192 118),(R (R (R Z6753 u10 10) u74 74) u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z1034,Z4394,(R Z7572 u85 85),Z1034⟩,⟨Z1847,Z5200,Z1847,Z1847⟩,⟨(R u113 Z2506 113),Z6064,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,(R (R Z6902 u10 10) u74 74),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3509,(R Z6960 u89 89),(R u65 Z68 65)⟩,⟨(R Z1121 u54 54),Z4474,(R (R Z7635 u85 85) u89 89),(R Z1121 u54 54)⟩,⟨Z1885,Z5241,Z1885,Z1885⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6130,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z320,Z3713,(R Z7126 u89 89),Z320⟩,⟨(R (R Z1356 u74 74) u89 89),Z4738,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2044 48),Z5389,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6368,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R u9 Z630 9),Z3881,(R (R Z7251 u10 10) u74 74),(R u9 Z630 9)⟩,⟨(R u32 Z1531 32),Z4931,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),Z5597,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3086,Z6568,Z3086,Z3086⟩⟩,⟨⟨Z922,Z4206,Z7487,Z922⟩,⟨(R u96 Z1657 96),Z5056,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),Z5865,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6797,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3559,Z7024,Z184⟩,⟨(R u119 Z1192 119),Z4538,(R Z7665 u85 85),(R u119 Z1192 119)⟩,⟨(R Z1945 u54 54),Z5293,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2664,(R (R Z6180 u10 10) u74 74),Z2664,Z2664⟩⟩,⟨⟨(R Z349 u67 67),Z3764,Z7172,(R Z349 u67 67)⟩,⟨(R u75 Z1406 75),Z4774,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u105 Z2110 105),Z5422,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2956,(R Z6408 u89 89),Z2956,Z2956⟩⟩,⟨⟨(R Z669 u73 73),Z4014,(R (R Z7290 u10 10) u74 74),(R Z669 u73 73)⟩,⟨Z1572,Z4951,Z1572,Z1572⟩,⟨(R Z2316 u41 41),Z5634,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3112,Z6665,Z3112,Z3112⟩⟩,⟨⟨Z971,Z4270,(R Z7511 u85 85),Z971⟩,⟨(R Z1763 u97 97),Z5093,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2459 48),Z5980,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3351,(R Z6829 u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z247,Z3633,Z7073,Z247⟩,⟨(R u96 Z1232 96),Z4614,(R Z7706 u89 89),(R u96 Z1232 96)⟩,⟨(R u118 Z1970 118),Z5332,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2772 118),(R (R Z6223 u10 10) u74 74),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z400,Z3829,(R (R Z7206 u10 10) u74 74),Z400⟩,⟨(R u96 Z1446 96),Z4848,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2206,Z5474,Z2206,Z2206⟩,⟨(R Z2995 u121 121),(R Z6470 u85 85),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z738,Z4078,Z7417,Z738⟩,⟨(R u96 Z1604 96),Z4971,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,Z5714,Z2345,Z2345⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z6736 u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z1014,Z4334,Z7538,Z1014⟩,⟨Z1820,Z5150,Z1820,Z1820⟩,⟨(R u112 Z2477 112),Z6029,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3405,Z6881,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z288,Z3663,Z7101,Z288⟩,⟨(R u9 Z1270 9),Z4690,Z7768,(R u9 Z1270 9)⟩,⟨(R u119 Z2015 119),Z5360,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2821 119),Z6348,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z565,Z3860,(R (R (R Z7228 u10 10) u74 74) u85 85),Z565⟩,⟨Z1485,Z4910,Z1485,Z1485⟩,⟨(R u105 (R u75 Z2231 75) 105),Z5540,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3033,(R Z6524 u89 89),Z3033,Z3033⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4142,(R Z7441 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1640 32),Z5006,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2385 112),Z5773,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3207,(R (R Z6758 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z1039,Z4410,(R Z7580 u89 89),Z1039⟩,⟨Z1852,Z5211,Z1852,Z1852⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6077,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3464,(R (R (R Z6906 u10 10) u74 74) u89 89),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3517,(R Z6973 u85 85),Z158⟩,⟨(R u118 Z1140 118),Z4490,(R (R Z7642 u85 85) u89 89),(R u118 Z1140 118)⟩,⟨Z1899,Z5259,Z1899,Z1899⟩,⟨Z2628,Z6139,Z2628,Z2628⟩⟩,⟨⟨Z328,Z3721,Z7136,Z328⟩,⟨Z1360,Z4746,Z1360,Z1360⟩,⟨(R u48 Z2050 48),Z5398,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2876 119),Z6378,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z646,Z3885,(R (R Z7257 u10 10) u74 74),Z646⟩,⟨(R u32 Z1535 32),Z4935,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),Z5608,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3093,Z6580,Z3093,Z3093⟩⟩,⟨⟨Z930,Z4222,Z7491,Z930⟩,⟨(R (R Z1733 u33 33) u50 50),Z5062,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z5872,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6805,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3569,(R (R (R Z7041 u10 10) u74 74) u85 85),(R Z188 u67 67)⟩,⟨Z1201,Z4554,(R Z7687 u85 85),Z1201⟩,⟨(R u118 Z1953 118),Z5305,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2673,(R (R (R Z6186 u10 10) u74 74) u85 85),Z2673,Z2673⟩⟩,⟨⟨Z375,Z3771,(R (R (R Z7191 u10 10) u74 74) u89 89),Z375⟩,⟨(R u32 Z1418 32),Z4784,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5433,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z2965,Z6418,Z2965,Z2965⟩⟩,⟨⟨(R Z694 u10 10),Z4030,(R Z7399 u85 85),(R Z694 u10 10)⟩,⟨(R u32 Z1576 32),Z4956,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u105 Z2327 105),Z5652,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3118,Z6708,Z3118,Z3118⟩⟩,⟨⟨(R Z988 u67 67),Z4286,(R Z7516 u89 89),(R Z988 u67 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5107,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z5990,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3378,(R Z6836 u89 89),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z267,Z3641,Z7081,Z267⟩,⟨(R u96 Z1241 96),Z4634,(R Z7720 u89 89),(R u96 Z1241 96)⟩,⟨Z1984,Z5337,Z1984,Z1984⟩,⟨(R u118 Z2776 118),Z6293,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z405,Z3842,(R (R Z7213 u10 10) u74 74),Z405⟩,⟨(R u96 Z1456 96),Z4861,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2214 u11 11),Z5489,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3005,(R Z6492 u85 85),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z761 75),Z4094,(R (R Z7423 u85 85) u89 89),(R u75 Z761 75)⟩,⟨(R u96 Z1608 96),Z4981,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z5724,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z6740,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z1018,Z4358,Z7555,Z1018⟩,⟨Z1827,Z5184,Z1827,Z1827⟩,⟨(R u112 Z2481 112),(R (R Z6036 u10 10) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,(R Z6889 u85 85),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z292,Z3672,(R (R Z7107 u85 85) u89 89),Z292⟩,⟨Z1312,Z4706,Z7794,Z1312⟩,⟨(R u119 Z2019 119),Z5370,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2833 119),(R Z6354 u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z591 u10 10),Z3866,(R (R (R Z7235 u10 10) u74 74) u85 85),(R Z591 u10 10)⟩,⟨Z1508,Z4915,Z1508,Z1508⟩,⟨(R u75 Z2235 75),Z5544,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3046 u121 121),Z6533,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4158,Z7450,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z5019,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z5786,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3235 u55 55),Z6779,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1046,Z4426,(R Z7587 u89 89),Z1046⟩,⟨Z1860,Z5215,Z1860,Z1860⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6104 u10 10) u74 74),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3489,(R (R Z6911 u10 10) u74 74),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z6933,(R u65 Z22 65)⟩,⟨Z1096,Z4446,Z7609,Z1096⟩,⟨Z1867,Z5226,Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6120,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z297,Z3682,(R Z7115 u85 85),Z297⟩,⟨(R Z1328 u10 10),Z4726,Z7817,(R Z1328 u10 10)⟩,⟨Z2025,Z5377,Z2025,Z2025⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6360 u89 89),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z618,Z3874,(R (R (R Z7240 u10 10) u74 74) u89 89),Z618⟩,⟨(R (R Z1518 u85 85) u89 89),Z4923,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z5576,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3054,Z6545,Z3054,Z3054⟩⟩,⟨⟨Z894,Z4178,Z7459,Z894⟩,⟨(R u96 Z1650 96),Z5029,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z5815,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u119 Z3252 119),Z6787,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3527,(R Z6984 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1160,Z4510,(R Z7651 u85 85),Z1160⟩,⟨(R (R Z1920 u97 97) u117 117),Z5269,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6162,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z336,Z3756,Z7146,Z336⟩,⟨Z1375,Z4758,Z1375,Z1375⟩,⟨(R u112 Z2067 112),Z5413,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u49 Z2898 49),Z6397,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z654,Z3986,(R (R Z7266 u10 10) u74 74),Z654⟩,⟨(R u96 Z1556 96),Z4940,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z5616,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3103,Z6617,Z3103,Z3103⟩⟩,⟨⟨Z936,Z4242,Z7499,Z936⟩,⟨Z1751,Z5069,Z1751,Z1751⟩,⟨(R u112 Z2435 112),Z5958,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3328,Z6817,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3615,(R (R Z7047 u10 10) u74 74),(R u65 Z221 65)⟩,⟨(R u32 Z1212 32),Z4574,(R Z7695 u89 89),(R u32 Z1212 32)⟩,⟨(R u118 Z1958 118),Z5318,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2678,(R (R Z6197 u10 10) u74 74),Z2678,Z2678⟩⟩,⟨⟨Z382,Z3797,(R (R Z7199 u10 10) u74 74),Z382⟩,⟨(R u32 Z1426 32),Z4803,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2164 105),Z5455,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z2984,Z6448,Z2984,Z2984⟩⟩,⟨⟨Z707,Z4050,Z7408,Z707⟩,⟨(R u32 Z1581 32),Z4961,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2334 105),Z5671,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3127,(R Z6720 u89 89),Z3127,Z3127⟩⟩,⟨⟨Z993,Z4306,Z7523,Z993⟩,⟨(R Z1812 u97 97),Z5120,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2469 48),Z6005,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3392,Z6854,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z277,Z3649,Z7087,Z277⟩,⟨Z1255,Z4658,(R Z7732 u89 89),Z1255⟩,⟨(R Z2002 u55 55),Z5345,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6308 u89 89),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u75 Z548 75),Z3850,(R (R Z7218 u10 10) u74 74),(R u75 Z548 75)⟩,⟨Z1475,Z4902,Z1475,Z1475⟩,⟨(R u75 Z2224 75),Z5512,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3018,(R Z6501 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z767 75),Z4114,(R Z7431 u85 85),(R u75 Z767 75)⟩,⟨(R u32 Z1631 32),Z4992,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2362 48),Z5749,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3184 u54 54),(R (R Z6750 u10 10) u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1027,Z4382,(R Z7568 u85 85),Z1027⟩,⟨Z1844,Z5194,Z1844,Z1844⟩,⟨(R u112 Z2487 112),(R Z6059 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3454,Z6898,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3505,Z6945,(R u65 Z64 65)⟩,⟨Z1107,Z4462,Z7632,Z1107⟩,⟨Z1871,Z5237,Z1871,Z1871⟩,⟨(R u113 Z2605 113),(R Z6126 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3688,(R Z7120 u89 89),Z308⟩,⟨Z1351,Z4735,Z1351,Z1351⟩,⟨(R u48 Z2038 48),Z5383,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6364,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u9 Z624 9),Z3878,(R (R (R Z7247 u10 10) u74 74) u89 89),(R u9 Z624 9)⟩,⟨(R u32 Z1522 32),Z4928,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z5585,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,Z6560,Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4194,Z7477,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5041,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z5852,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3264,(R Z6794 u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z181,Z3536,(R Z6991 u89 89),Z181⟩,⟨Z1180,Z4526,(R Z7659 u85 85),Z1180⟩,⟨Z1925,Z5275,Z1925,Z1925⟩,⟨Z2659,(R (R Z6176 u10 10) u74 74),Z2659,Z2659⟩⟩,⟨⟨Z346,Z3761,Z7160,Z346⟩,⟨(R u75 Z1396 75),Z4770,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2074 112),Z5417,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u49 Z2911 49),(R Z6405 u89 89),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z665 u73 73),Z4002,(R (R Z7280 u10 10) u74 74),(R Z665 u73 73)⟩,⟨(R u96 Z1560 96),Z4944,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2304,Z5624,Z2304,Z2304⟩,⟨Z3108,Z6628,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4258,(R Z7503 u85 85),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1760 u97 97),Z5088,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2456 48),Z5974,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3337,(R Z6821 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3619,Z7068,(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z4602,(R Z7702 u89 89),(R u32 Z1219 32)⟩,⟨Z1963,Z5328,Z1963,Z1963⟩,⟨(R u49 Z2699 49),(R (R Z6212 u10 10) u74 74),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z389,Z3826,(R (R (R Z7203 u10 10) u74 74) u85 85),Z389⟩,⟨(R u96 Z1440 96),Z4818,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2170 105),Z5466,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z2991,(R Z6458 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z721,Z4066,(R Z7412 u89 89),Z721⟩,⟨(R u96 Z1601 96),Z4968,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2339 105),Z5706,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3135,Z6733,Z3135,Z3135⟩⟩,⟨⟨Z1003,Z4322,Z7533,Z1003⟩,⟨(R (R Z1817 u67 67) u97 97),Z5145,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),Z6020,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3397,Z6871,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z284,Z3658,(R Z7096 u89 89),Z284⟩,⟨(R u9 Z1264 9),Z4678,Z7757,(R u9 Z1264 9)⟩,⟨(R u119 Z2009 119),Z5354,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2818 119),Z6317,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3856,(R (R Z7225 u10 10) u74 74),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1482,Z4906,Z1482,Z1482⟩,⟨(R u105 (R u75 Z2228 75) 105),Z5526,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨(R Z3025 u51 51),(R Z6510 u89 89),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z777,Z4130,(R Z7435 u89 89),Z777⟩,⟨(R u32 Z1637 32),Z5001,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2376 112),Z5754,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u118 Z3193 118),(R (R Z6754 u10 10) u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z1036,Z4398,(R Z7577 u85 85),Z1036⟩,⟨Z1848,Z5202,Z1848,Z1848⟩,⟨(R u113 Z2510 113),Z6065,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R (R Z6903 u10 10) u74 74),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3510,Z6962,(R u65 Z71 65)⟩,⟨(R u118 Z1134 118),Z4478,(R (R Z7637 u85 85) u89 89),(R u118 Z1134 118)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5242,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2615 113),Z6136,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3715,(R Z7127 u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1357 u74 74) u89 89),Z4740,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2045 48),Z5391,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6370,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u9 Z631 9),Z3882,(R (R Z7254 u10 10) u74 74),(R u9 Z631 9)⟩,⟨(R u32 Z1532 32),Z4932,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),Z5598,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3087,Z6569,Z3087,Z3087⟩⟩,⟨⟨Z923,Z4210,Z7488,Z923⟩,⟨(R u96 Z1658 96),Z5057,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),Z5869,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6798,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3560,(R (R Z7038 u10 10) u74 74),Z185⟩,⟨(R u119 Z1193 119),Z4542,(R Z7666 u85 85),(R u119 Z1193 119)⟩,⟨(R Z1948 u54 54),Z5298,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2669,(R (R Z6182 u10 10) u74 74),Z2669,Z2669⟩⟩,⟨⟨(R Z352 u67 67),Z3765,(R (R Z7188 u10 10) u74 74),(R Z352 u67 67)⟩,⟨(R Z1408 u89 89),Z4775,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5423,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z2958,Z6409,Z2958,Z2958⟩⟩,⟨⟨(R Z670 u73 73),Z4018,(R (R Z7291 u10 10) u74 74),(R Z670 u73 73)⟩,⟨(R u32 Z1573 32),Z4952,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2318 u41 41),Z5636,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3114,Z6668,Z3114,Z3114⟩⟩,⟨⟨Z984,Z4274,(R Z7512 u89 89),Z984⟩,⟨Z1765,Z5095,Z1765,Z1765⟩,⟨(R u48 Z2460 48),(R Z5982 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3352,(R Z6830 u89 89),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z261,Z3635,Z7074,Z261⟩,⟨(R u96 Z1235 96),Z4618,(R Z7709 u89 89),(R u96 Z1235 96)⟩,⟨Z1972,Z5333,Z1972,Z1972⟩,⟨(R u118 Z2773 118),(R (R Z6224 u10 10) u74 74),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z401,Z3830,(R (R Z7207 u10 10) u74 74),Z401⟩,⟨(R u96 Z1450 96),Z4856,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2210 u41 41),Z5476,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R Z2996 u121 121),(R Z6472 u85 85),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z747 u11 11),Z4082,Z7420,(R Z747 u11 11)⟩,⟨(R u96 Z1605 96),Z4972,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z5715,Z2348,Z2348⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z6737 u89 89),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z1015,Z4338,Z7540,Z1015⟩,⟨Z1821,Z5160,Z1821,Z1821⟩,⟨(R u112 Z2478 112),Z6030,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3410,(R (R Z6884 u10 10) u74 74),Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z289,Z3665,Z7104,Z289⟩,⟨(R u9 Z1273 9),Z4694,Z7773,(R u9 Z1273 9)⟩,⟨Z2016,Z5362,Z2016,Z2016⟩,⟨(R u119 Z2822 119),Z6349,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z585,Z3861,(R (R (R Z7229 u10 10) u74 74) u85 85),Z585⟩,⟨Z1486,Z4911,Z1486,Z1486⟩,⟨Z2232,Z5541,Z2232,Z2232⟩,⟨Z3034,(R Z6528 u89 89),Z3034,Z3034⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4146,(R Z7442 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z5012,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z5780,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3211,(R (R Z6761 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1040,Z4414,(R Z7582 u89 89),Z1040⟩,⟨Z1854,Z5212,Z1854,Z1854⟩,⟨(R u113 Z2550 113),Z6080,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,(R (R Z6907 u10 10) u74 74),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3519,(R Z6974 u85 85),Z159⟩,⟨(R u118 Z1141 118),Z4494,(R Z7644 u85 85),(R u118 Z1141 118)⟩,⟨Z1901,Z5261,Z1901,Z1901⟩,⟨Z2645,Z6145,Z2645,Z2645⟩⟩,⟨⟨Z329,Z3733,Z7137,Z329⟩,⟨Z1362,Z4749,Z1362,Z1362⟩,⟨(R u112 Z2058 112),Z5402,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 Z2878 118),Z6380,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z647,Z3886,(R (R Z7259 u10 10) u74 74),Z647⟩,⟨(R u96 Z1546 96),Z4936,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),Z5609,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3094,Z6592,Z3094,Z3094⟩⟩,⟨⟨Z931,Z4226,Z7492,Z931⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5063,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z5879,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6807 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3572,(R (R (R Z7042 u10 10) u74 74) u89 89),(R Z189 u67 67)⟩,⟨(R u32 Z1203 32),Z4558,(R Z7688 u89 89),(R u32 Z1203 32)⟩,⟨Z1954,Z5306,Z1954,Z1954⟩,⟨Z2674,(R (R (R Z6188 u10 10) u74 74) u85 85),Z2674,Z2674⟩⟩,⟨⟨Z377,Z3773,(R (R Z7192 u10 10) u74 74),Z377⟩,⟨(R u32 Z1419 32),Z4785,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z5434,Z2136,Z2136⟩,⟨(R Z2967 u50 50),Z6425,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z695,Z4034,(R Z7400 u89 89),Z695⟩,⟨(R u32 Z1577 32),Z4957,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u105 Z2328 105),Z5659,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3120,Z6712,Z3120,Z3120⟩⟩,⟨⟨Z989,Z4290,(R Z7519 u89 89),Z989⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5114,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2464 48),Z5992,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3380,(R Z6837 u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3642,Z7082,(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z4638,(R Z7721 u89 89),(R u96 Z1242 96)⟩,⟨Z1988,Z5339,Z1988,Z1988⟩,⟨(R u118 Z2777 118),Z6294,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3843,(R (R Z7214 u10 10) u74 74),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1457 96),Z4863,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2217 105),Z5493,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3006,(R Z6494 u89 89),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z762 75),Z4098,(R Z7424 u85 85),(R u75 Z762 75)⟩,⟨(R u32 Z1627 32),Z4982,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z5744,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3158,Z6742,Z3158,Z3158⟩⟩,⟨⟨Z1019,Z4362,Z7556,Z1019⟩,⟨Z1828,Z5185,Z1828,Z1828⟩,⟨(R u112 Z2482 112),Z6041,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,(R Z6890 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z293,Z3674,(R Z7108 u85 85),Z293⟩,⟨Z1314,Z4710,Z7795,Z1314⟩,⟨(R u119 Z2020 119),Z5372,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6356 u85 85),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u75 Z599 75),Z3868,(R (R (R Z7236 u10 10) u74 74) u85 85),(R u75 Z599 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4916,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2242,Z5547,Z2242,Z2242⟩,⟨(R Z3047 u121 121),Z6534,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4162,Z7451,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z5020,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z5787,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3236 u55 55),Z6780,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4430,Z7588,(R (R Z1065 u5 5) u17 17)⟩,⟨Z1863,Z5216,Z1863,Z1863⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6111,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3491,(R (R Z6914 u10 10) u74 74),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3500,(R Z6935 u89 89),(R u65 Z29 65)⟩,⟨Z1100,Z4450,Z7611,Z1100⟩,⟨Z1868,Z5228,Z1868,Z1868⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6122 u85 85),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z298,Z3683,(R Z7117 u85 85),Z298⟩,⟨(R Z1330 u10 10),Z4730,Z7852,(R Z1330 u10 10)⟩,⟨Z2030,Z5379,Z2030,Z2030⟩,⟨Z2840,Z6361,Z2840,Z2840⟩⟩,⟨⟨(R u9 Z619 9),Z3875,(R (R (R Z7242 u10 10) u74 74) u89 89),(R u9 Z619 9)⟩,⟨Z1519,Z4924,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z5580,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3075,Z6546,Z3075,Z3075⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4182,Z7460,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5030,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),Z5816,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u119 Z3254 119),Z6791,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z178,Z3528,(R Z6986 u89 89),Z178⟩,⟨Z1165,Z4514,(R Z7652 u85 85),Z1165⟩,⟨(R (R Z1922 u97 97) u117 117),Z5270,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6164,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z340,Z3758,Z7149,Z340⟩,⟨Z1378,Z4760,Z1378,Z1378⟩,⟨(R u112 Z2070 112),Z5414,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2902 49),Z6400,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z658,Z3990,(R (R Z7269 u10 10) u74 74),Z658⟩,⟨(R u96 Z1557 96),Z4941,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2292,Z5617,Z2292,Z2292⟩,⟨Z3104,Z6618,Z3104,Z3104⟩⟩,⟨⟨Z941,Z4246,Z7500,Z941⟩,⟨Z1752,Z5070,Z1752,Z1752⟩,⟨(R u112 Z2436 112),(R (R Z5962 u10 10) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3331,(R (R Z6818 u85 85) u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3616,(R (R Z7050 u10 10) u74 74),(R u65 Z225 65)⟩,⟨(R u32 Z1215 32),Z4578,(R Z7696 u89 89),(R u32 Z1215 32)⟩,⟨Z1959,Z5319,Z1959,Z1959⟩,⟨Z2679,(R (R Z6198 u10 10) u74 74),Z2679,Z2679⟩⟩,⟨⟨Z383,Z3799,(R (R Z7200 u10 10) u74 74),Z383⟩,⟨(R u32 Z1430 32),Z4804,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2165 105),Z5457,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z2985,(R (R Z6450 u85 85) u89 89),Z2985,Z2985⟩⟩,⟨⟨(R Z718 u74 74),Z4054,Z7409,(R Z718 u74 74)⟩,⟨(R u32 Z1582 32),Z4965,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,Z5692,Z2336,Z2336⟩,⟨Z3130,Z6722,Z3130,Z3130⟩⟩,⟨⟨Z995,Z4310,Z7525,Z995⟩,⟨(R (R Z1813 u67 67) u97 97),Z5126,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2471 48),Z6006,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3393,Z6857,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z281,Z3651,Z7089,Z281⟩,⟨(R u9 Z1257 9),Z4662,Z7735,(R u9 Z1257 9)⟩,⟨Z2004,Z5346,Z2004,Z2004⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6309,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u75 Z557 75),Z3852,(R (R Z7219 u10 10) u74 74),(R u75 Z557 75)⟩,⟨Z1477,Z4903,Z1477,Z1477⟩,⟨(R u75 Z2225 75),Z5513,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3020 u51 51),(R Z6502 u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 Z768 75),Z4118,(R Z7432 u85 85),(R u75 Z768 75)⟩,⟨(R u32 Z1632 32),Z4993,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2363 48),Z5751,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u118 Z3189 118),(R (R Z6751 u10 10) u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z1029,Z4386,(R Z7569 u85 85),Z1029⟩,⟨Z1845,Z5197,Z1845,Z1845⟩,⟨(R u49 Z2499 49),Z6061,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3455,Z6899,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3506,Z6950,(R u65 Z65 65)⟩,⟨(R Z1117 u54 54),Z4466,(R (R Z7633 u85 85) u89 89),(R Z1117 u54 54)⟩,⟨Z1873,Z5239,Z1873,Z1873⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6127 u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z309,Z3708,(R Z7122 u89 89),Z309⟩,⟨(R (R Z1354 u74 74) u89 89),Z4736,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2039 48),Z5384,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2865 u55 55),Z6365,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u9 Z625 9),Z3879,(R (R Z7248 u10 10) u74 74),(R u9 Z625 9)⟩,⟨(R u32 Z1523 32),Z4929,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z5586,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3081,Z6561,Z3081,Z3081⟩⟩,⟨⟨Z920,Z4198,Z7478,Z920⟩,⟨(R u96 Z1655 96),Z5046,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),Z5859,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6795 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3540,Z7003,Z182⟩,⟨(R u119 Z1181 119),Z4530,(R Z7661 u85 85),(R u119 Z1181 119)⟩,⟨Z1929,Z5280,Z1929,Z1929⟩,⟨Z2661,(R (R Z6177 u10 10) u74 74),Z2661,Z2661⟩⟩,⟨⟨(R Z347 u67 67),Z3762,Z7162,(R Z347 u67 67)⟩,⟨(R u75 Z1403 75),Z4771,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2076 112),Z5418,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2946,(R Z6406 u89 89),Z2946,Z2946⟩⟩,⟨⟨(R Z666 u73 73),Z4006,(R (R Z7281 u10 10) u74 74),(R Z666 u73 73)⟩,⟨(R u96 Z1561 96),Z4945,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2310,Z5625,Z2310,Z2310⟩,⟨Z3109,Z6662,Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4262,(R Z7504 u85 85),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1761 u97 97),Z5089,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2457 48),Z5977,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3339,(R Z6823 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3620,Z7069,(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),Z4606,(R Z7703 u89 89),(R u32 Z1221 32)⟩,⟨(R u118 Z1966 118),Z5330,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u49 Z2700 49),(R (R Z6221 u10 10) u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z391,Z3827,(R (R (R Z7204 u10 10) u74 74) u89 89),Z391⟩,⟨(R u96 Z1444 96),Z4828,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2188 u74 74),Z5472,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z2993 u121 121),(R Z6460 u85 85),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4070,Z7413,(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),Z4969,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u105 Z2340 105),Z5707,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3141,Z6734,Z3141,Z3141⟩⟩,⟨⟨Z1005,Z4326,Z7536,Z1005⟩,⟨Z1818,Z5147,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z6022,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3399,Z6872,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z286,Z3660,Z7098,Z286⟩,⟨(R u9 Z1266 9),Z4682,Z7766,(R u9 Z1266 9)⟩,⟨Z2010,Z5356,Z2010,Z2010⟩,⟨(R u119 Z2819 119),Z6328,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3858,(R (R Z7226 u10 10) u74 74),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1483,Z4907,Z1483,Z1483⟩,⟨(R u105 Z2229 105),Z5529,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3031,(R Z6512 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4134,(R Z7436 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1638 32),Z5002,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2377 112),Z5760,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u118 Z3201 118),(R (R Z6755 u10 10) u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z1037,Z4402,(R Z7578 u89 89),Z1037⟩,⟨Z1850,Z5203,Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z6068,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,(R (R Z6904 u10 10) u74 74),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3512,Z6965,(R Z87 u74 74)⟩,⟨(R u118 Z1137 118),Z4482,(R (R Z7640 u85 85) u89 89),(R u118 Z1137 118)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5253,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2616 113),Z6137,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3716,Z7131,(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1358 u74 74) u89 89),Z4741,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2047 48),Z5396,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6372,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z634,Z3883,(R (R Z7255 u10 10) u74 74),Z634⟩,⟨(R u32 Z1533 32),Z4933,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z5599,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3088,Z6570,Z3088,Z3088⟩⟩,⟨⟨Z926,Z4214,(R Z7489 u85 85),Z926⟩,⟨Z1712,Z5058,Z1712,Z1712⟩,⟨(R u112 Z2428 112),Z5870,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6800,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3561,(R (R Z7039 u10 10) u74 74),Z186⟩,⟨(R u119 Z1194 119),Z4546,(R Z7677 u85 85),(R u119 Z1194 119)⟩,⟨(R Z1950 u54 54),Z5303,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2671,(R (R Z6184 u10 10) u74 74),Z2671,Z2671⟩⟩,⟨⟨Z353,Z3767,(R (R Z7189 u10 10) u74 74),Z353⟩,⟨Z1413,Z4779,Z1413,Z1413⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5424,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z2959,Z6412,Z2959,Z2959⟩⟩,⟨⟨(R Z692 u10 10),Z4022,(R (R Z7292 u10 10) u74 74),(R Z692 u10 10)⟩,⟨(R u32 Z1574 32),Z4953,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2319,Z5637,Z2319,Z2319⟩,⟨Z3115,Z6672,Z3115,Z3115⟩⟩,⟨⟨(R Z985 u67 67),Z4278,(R Z7513 u89 89),(R Z985 u67 67)⟩,⟨Z1770,Z5102,Z1770,Z1770⟩,⟨(R u48 Z2461 48),(R Z5986 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3357,(R Z6831 u89 89),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z262,Z3637,Z7076,Z262⟩,⟨(R u96 Z1236 96),Z4626,(R Z7710 u89 89),(R u96 Z1236 96)⟩,⟨Z1977,Z5334,Z1977,Z1977⟩,⟨(R u118 Z2774 118),(R (R Z6226 u10 10) u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z403,Z3831,(R (R Z7209 u10 10) u74 74),Z403⟩,⟨(R u96 Z1451 96),Z4859,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2211 u11 11) u41 41),Z5480,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨(R Z2997 u121 121),(R Z6484 u85 85),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z748,Z4086,Z7421,Z748⟩,⟨(R u96 Z1606 96),Z4978,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),Z5716,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3155 u117 117),Z6738,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1016,Z4342,Z7544,Z1016⟩,⟨Z1822,Z5164,Z1822,Z1822⟩,⟨(R u112 Z2479 112),(R (R Z6034 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3433,Z6886,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z290,Z3668,Z7105,Z290⟩,⟨(R Z1276 u17 17),Z4698,Z7775,(R Z1276 u17 17)⟩,⟨(R u119 Z2017 119),Z5363,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2823 119),Z6350,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3862,(R (R (R Z7230 u10 10) u74 74) u85 85),(R (R Z588 u10 10) u11 11)⟩,⟨Z1489,Z4912,Z1489,Z1489⟩,⟨(R u75 Z2233 75),Z5542,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3035,(R Z6529 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4150,(R Z7443 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z5013,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z5784,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3233 u55 55),(R (R Z6762 u10 10) u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z1041,Z4418,(R Z7585 u89 89),Z1041⟩,⟨Z1856,Z5213,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6092,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,(R (R Z6908 u10 10) u74 74),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3521,(R Z6981 u85 85),Z160⟩,⟨(R Z1142 u85 85),Z4498,(R Z7646 u85 85),(R Z1142 u85 85)⟩,⟨Z1906,Z5263,Z1906,Z1906⟩,⟨Z2646,Z6146,Z2646,Z2646⟩⟩,⟨⟨Z330,Z3735,Z7139,Z330⟩,⟨Z1369,Z4751,Z1369,Z1369⟩,⟨(R u112 Z2061 112),Z5407,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z2879 118),Z6392,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z648,Z3974,(R (R Z7262 u10 10) u74 74),Z648⟩,⟨(R u96 Z1547 96),Z4937,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),Z5610,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3099,Z6600,Z3099,Z3099⟩⟩,⟨⟨Z932,Z4230,Z7493,Z932⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5065,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R (R Z5887 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3320,Z6808,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3591,(R (R Z7043 u10 10) u74 74),(R Z190 u67 67)⟩,⟨(R u32 Z1206 32),Z4562,(R Z7689 u89 89),(R u32 Z1206 32)⟩,⟨Z1955,Z5309,Z1955,Z1955⟩,⟨Z2675,(R (R (R Z6190 u10 10) u74 74) u89 89),Z2675,Z2675⟩⟩,⟨⟨Z378,Z3774,(R (R Z7193 u10 10) u74 74),Z378⟩,⟨(R u32 Z1420 32),Z4789,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2153,Z5435,Z2153,Z2153⟩,⟨(R Z2968 u50 50),Z6426,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R Z697 u10 10),Z4038,Z7401,(R Z697 u10 10)⟩,⟨(R u32 Z1578 32),Z4958,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,Z5660,Z2329,Z2329⟩,⟨Z3121,(R (R Z6714 u10 10) u74 74),Z3121,Z3121⟩⟩,⟨⟨Z990,Z4294,(R Z7520 u89 89),Z990⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5117,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z5994,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3384,(R Z6838 u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3644,(R Z7083 u85 85),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z4642,(R Z7722 u89 89),(R u96 Z1244 96)⟩,⟨Z1990,Z5342,Z1990,Z1990⟩,⟨(R u118 Z2779 118),Z6300,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),Z3847,(R (R (R Z7215 u10 10) u74 74) u85 85),(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41)⟩,⟨(R u96 Z1458 96),Z4867,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2218 105),Z5505,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3009,(R Z6497 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z763 75),Z4102,(R Z7425 u85 85),(R u75 Z763 75)⟩,⟨(R u32 Z1628 32),Z4983,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z5745,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3180 u54 54),Z6745,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z1021,Z4366,Z7565,Z1021⟩,⟨Z1834,Z5186,Z1834,Z1834⟩,⟨(R u112 Z2483 112),(R Z6054 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,Z6891,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z294,Z3675,(R Z7109 u85 85),Z294⟩,⟨Z1316,Z4714,Z7796,Z1316⟩,⟨Z2021,Z5373,Z2021,Z2021⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z6357 u89 89),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u75 Z600 75),Z3869,(R (R (R Z7237 u10 10) u74 74) u85 85),(R u75 Z600 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4917,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z5548,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3049 u121 121),Z6535,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4166,Z7452,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1647 96),Z5021,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2399,Z5788,Z2399,Z2399⟩,⟨(R u119 Z3248 119),(R Z6781 u85 85),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4434,Z7591,(R (R Z1067 u5 5) u17 17)⟩,⟨Z1864,Z5217,Z1864,Z1864⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6112,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3493,(R (R Z6915 u10 10) u74 74),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3501,Z6937,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨Z1101,Z4454,Z7621,Z1101⟩,⟨Z1869,Z5230,Z1869,Z1869⟩,⟨(R u113 Z2603 113),(R Z6124 u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z299,Z3684,(R Z7118 u89 89),Z299⟩,⟨(R Z1333 u10 10),Z4733,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2032 48),Z5381,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2861 u54 54) u55 55),Z6362,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z621,Z3876,(R (R (R Z7245 u10 10) u74 74) u89 89),Z621⟩,⟨(R u32 Z1520 32),Z4926,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z5581,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,Z6547,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4186,Z7467,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5035,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z5834,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u119 Z3255 119),Z6792,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z179,Z3531,(R Z6989 u89 89),Z179⟩,⟨(R Z1172 u55 55),Z4518,(R Z7654 u85 85),(R Z1172 u55 55)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5272,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6168,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z341,Z3759,Z7150,Z341⟩,⟨(R Z1383 u11 11),Z4768,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2071 112),Z5415,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u49 Z2904 49),(R Z6402 u85 85),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z659,Z3994,(R (R Z7270 u10 10) u74 74),Z659⟩,⟨(R u96 Z1558 96),Z4942,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,Z5618,Z2295,Z2295⟩,⟨Z3105,Z6620,Z3105,Z3105⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4250,(R (R Z7501 u85 85) u89 89),(R (R Z957 u3 3) u17 17)⟩,⟨Z1753,Z5072,Z1753,Z1753⟩,⟨(R u112 Z2437 112),(R (R Z5964 u10 10) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3333,(R Z6819 u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3617,(R (R Z7051 u10 10) u74 74),(R u65 Z227 65)⟩,⟨(R u32 Z1216 32),Z4582,(R Z7697 u89 89),(R u32 Z1216 32)⟩,⟨(R u118 Z1960 118),Z5320,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2680,(R (R Z6202 u10 10) u74 74),Z2680,Z2680⟩⟩,⟨⟨Z385,Z3800,(R (R Z7201 u10 10) u74 74),Z385⟩,⟨(R u32 Z1431 32),Z4805,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2167 105),Z5464,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z2986,(R (R Z6452 u85 85) u89 89),Z2986,Z2986⟩⟩,⟨⟨(R Z719 u74 74),Z4058,Z7410,(R Z719 u74 74)⟩,⟨(R u96 Z1599 96),Z4966,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2337,Z5702,Z2337,Z2337⟩,⟨Z3131,Z6725,Z3131,Z3131⟩⟩,⟨⟨Z999,Z4314,Z7530,Z999⟩,⟨(R (R Z1814 u67 67) u97 97),Z5137,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2472 112),Z6008,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3394,Z6860,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z282,Z3654,Z7094,Z282⟩,⟨Z1258,Z4666,Z7739,Z1258⟩,⟨(R u119 Z2006 119),Z5352,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6313,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3854,(R (R Z7221 u10 10) u74 74),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1480,Z4904,Z1480,Z1480⟩,⟨(R u105 Z2226 105),Z5514,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3021 u51 51),(R Z6503 u89 89),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u75 Z769 75),Z4122,(R Z7433 u85 85),(R u75 Z769 75)⟩,⟨(R u32 Z1634 32),Z4994,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2364 48),Z5752,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3191,(R (R (R Z6752 u10 10) u74 74) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z1031,Z4390,(R Z7570 u85 85),Z1031⟩,⟨Z1846,Z5198,Z1846,Z1846⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6062,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3456,Z6900,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3508,Z6953,(R u65 Z67 65)⟩,⟨(R Z1119 u54 54),Z4470,(R (R Z7634 u85 85) u89 89),(R Z1119 u54 54)⟩,⟨Z1874,Z5240,Z1874,Z1874⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6128 u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z310,Z3710,(R Z7125 u89 89),Z310⟩,⟨(R Z1355 u89 89),Z4737,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2041 48),Z5385,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2866 u54 54),Z6366,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z628,Z3880,(R (R Z7249 u10 10) u74 74),Z628⟩,⟨(R u32 Z1530 32),Z4930,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),Z5588,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3082,Z6564,Z3082,Z3082⟩⟩,⟨⟨Z921,Z4202,Z7486,Z921⟩,⟨(R u96 Z1656 96),Z5053,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),Z5862,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6796,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z183,Z3543,Z7015,Z183⟩,⟨(R u119 Z1184 119),Z4534,(R Z7664 u85 85),(R u119 Z1184 119)⟩,⟨Z1931,Z5287,Z1931,Z1931⟩,⟨Z2663,(R (R Z6178 u10 10) u74 74),Z2663,Z2663⟩⟩,⟨⟨(R Z348 u67 67),Z3763,Z7171,(R Z348 u67 67)⟩,⟨(R u75 Z1405 75),Z4773,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2079,Z5421,Z2079,Z2079⟩,⟨Z2950,(R Z6407 u89 89),Z2950,Z2950⟩⟩,⟨⟨(R Z667 u73 73),Z4010,(R (R Z7282 u10 10) u74 74),(R Z667 u73 73)⟩,⟨Z1570,Z4946,Z1570,Z1570⟩,⟨Z2315,Z5633,Z2315,Z2315⟩,⟨Z3111,Z6664,Z3111,Z3111⟩⟩,⟨⟨Z967,Z4266,(R Z7506 u85 85),Z967⟩,⟨(R Z1762 u97 97),Z5092,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2458 48),Z5978,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3341,(R Z6828 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3632,(R Z7071 u89 89),(R Z244 u85 85)⟩,⟨(R u96 Z1229 96),Z4610,(R Z7704 u89 89),(R u96 Z1229 96)⟩,⟨(R u118 Z1969 118),Z5331,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2771 118),(R (R Z6222 u10 10) u74 74),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z392,Z3828,(R (R Z7205 u10 10) u74 74),Z392⟩,⟨(R u96 Z1445 96),Z4831,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z5473,Z2189,Z2189⟩,⟨(R Z2994 u121 121),(R Z6464 u85 85),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z724,Z4074,Z7414,Z724⟩,⟨(R u96 Z1603 96),Z4970,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2341,Z5713,Z2341,Z2341⟩,⟨Z3147,Z6735,Z3147,Z3147⟩⟩,⟨⟨Z1010,Z4330,Z7537,Z1010⟩,⟨Z1819,Z5148,Z1819,Z1819⟩,⟨(R u112 Z2476 112),Z6024,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3403,Z6873,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z287,Z3661,Z7099,Z287⟩,⟨Z1267,Z4686,Z7767,Z1267⟩,⟨(R u119 Z2013 119),Z5359,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2820 119),Z6338,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3859,(R (R (R (R Z7227 u10 10) u74 74) u85 85) u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1484,Z4908,Z1484,Z1484⟩,⟨(R u105 (R u75 Z2230 75) 105),Z5537,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3032,(R Z6522 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4138,(R Z7438 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1639 32),Z5004,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2378 112),Z5767,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u118 Z3204 118),(R (R Z6756 u10 10) u74 74),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z1038,Z4406,(R Z7579 u89 89),Z1038⟩,⟨Z1851,Z5208,Z1851,Z1851⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),Z6070,(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121)⟩,⟨Z3463,(R (R (R Z6905 u10 10) u74 74) u85 85),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3515,(R (R Z6971 u85 85) u89 89),Z141⟩,⟨(R u118 Z1139 118),Z4486,(R (R Z7641 u85 85) u89 89),(R u118 Z1139 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5258,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2617 113),Z6138,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3719,Z7135,(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1359 u74 74),Z4744,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2048 48),Z5397,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2872 119),Z6377,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u9 Z637 9),Z3884,(R (R Z7256 u10 10) u74 74),(R u9 Z637 9)⟩,⟨(R u32 Z1534 32),Z4934,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),Z5601,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3092,Z6578,Z3092,Z3092⟩⟩,⟨⟨Z927,Z4218,(R Z7490 u89 89),Z927⟩,⟨Z1723,Z5059,Z1723,Z1723⟩,⟨(R u112 Z2429 112),Z5871,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6804,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3564,(R (R Z7040 u10 10) u74 74),Z187⟩,⟨(R Z1195 u85 85),Z4550,(R Z7686 u85 85),(R Z1195 u85 85)⟩,⟨Z1951,Z5304,Z1951,Z1951⟩,⟨Z2672,(R (R (R Z6185 u10 10) u74 74) u85 85),Z2672,Z2672⟩⟩,⟨⟨Z354,Z3769,(R (R (R Z7190 u10 10) u74 74) u85 85),Z354⟩,⟨(R u32 Z1414 32),Z4782,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z5430,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z2962,Z6416,Z2962,Z2962⟩⟩,⟨⟨(R Z693 u10 10),Z4026,Z7398,(R Z693 u10 10)⟩,⟨(R u32 Z1575 32),Z4955,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2326 105),Z5649,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3117,Z6704,Z3117,Z3117⟩⟩,⟨⟨(R Z986 u67 67),Z4282,(R Z7514 u89 89),(R Z986 u67 67)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5105,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2462 48),(R Z5988 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3359,(R Z6833 u89 89),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z263,Z3639,Z7080,Z263⟩,⟨(R u96 Z1238 96),Z4630,(R Z7711 u89 89),(R u96 Z1238 96)⟩,⟨Z1978,Z5336,Z1978,Z1978⟩,⟨(R u118 Z2775 118),(R (R Z6228 u10 10) u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z404,Z3832,(R (R Z7212 u10 10) u74 74),Z404⟩,⟨(R u96 Z1452 96),Z4860,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2212 u11 11) u41 41),Z5481,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z2999,(R Z6488 u85 85),Z2999,Z2999⟩⟩,⟨⟨(R Z749 u11 11),Z4090,Z7422,(R Z749 u11 11)⟩,⟨(R u96 Z1607 96),Z4980,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),Z5720,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z6739,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z1017,Z4354,Z7545,Z1017⟩,⟨Z1826,Z5183,Z1826,Z1826⟩,⟨(R u112 Z2480 112),(R (R Z6035 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3434,Z6887,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z291,Z3670,Z7106,Z291⟩,⟨Z1307,Z4702,Z7785,Z1307⟩,⟨Z2018,Z5369,Z2018,Z2018⟩,⟨(R u119 Z2830 119),Z6352,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z590 u11 11),Z3863,(R (R (R Z7232 u10 10) u74 74) u85 85),(R Z590 u11 11)⟩,⟨Z1502,Z4913,Z1502,Z1502⟩,⟨(R u75 Z2234 75),Z5543,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3044,(R Z6532 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4154,Z7447,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z5014,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z5785,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3234,(R (R Z6763 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1044,Z4422,(R Z7586 u89 89),Z1044⟩,⟨Z1857,Z5214,Z1857,Z1857⟩,⟨(R u113 Z2552 113),(R (R Z6102 u10 10) u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,(R (R Z6909 u10 10) u74 74),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3524,(R Z6982 u89 89),Z161⟩,⟨Z1148,Z4502,(R Z7649 u85 85),Z1148⟩,⟨(R (R Z1918 u97 97) u117 117),Z5267,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2647,Z6148,Z2647,Z2647⟩⟩,⟨⟨Z334,Z3739,Z7142,Z334⟩,⟨Z1371,Z4752,Z1371,Z1371⟩,⟨(R u112 Z2064 112),Z5409,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 Z2882 118),Z6395,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z652,Z3978,(R (R Z7263 u10 10) u74 74),Z652⟩,⟨(R u96 Z1548 96),Z4938,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),Z5612,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3100,Z6606,Z3100,Z3100⟩⟩,⟨⟨Z933,Z4234,Z7495,Z933⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5067,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z5942,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3322,Z6809,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3613,(R (R Z7044 u10 10) u74 74),(R Z191 u67 67)⟩,⟨(R u32 Z1209 32),Z4566,(R Z7691 u89 89),(R u32 Z1209 32)⟩,⟨(R u118 Z1956 118),Z5312,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2676,(R (R (R Z6192 u10 10) u74 74) u89 89),Z2676,Z2676⟩⟩,⟨⟨Z379,Z3793,(R (R Z7194 u10 10) u74 74),Z379⟩,⟨(R u32 Z1424 32),Z4794,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5436,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R Z2970 u50 50),Z6428,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z705,Z4042,Z7402,Z705⟩,⟨(R u32 Z1579 32),Z4959,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u105 Z2332 105),Z5668,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3124,Z6717,Z3124,Z3124⟩⟩,⟨⟨Z991,Z4298,(R Z7521 u89 89),Z991⟩,⟨Z1796,Z5118,Z1796,Z1796⟩,⟨(R u48 Z2466 48),Z5996,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3385,Z6842,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z275,Z3645,(R Z7084 u89 89),Z275⟩,⟨(R u96 Z1245 96),Z4646,(R Z7730 u89 89),(R u96 Z1245 96)⟩,⟨Z1992,Z5343,Z1992,Z1992⟩,⟨(R u118 Z2780 118),(R Z6304 u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3848,(R (R (R Z7216 u10 10) u74 74) u89 89),(R u75 Z544 75)⟩,⟨Z1463,Z4875,Z1463,Z1463⟩,⟨(R u105 (R u75 Z2219 75) 105),Z5508,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3011,(R Z6498 u89 89),Z3011,Z3011⟩⟩,⟨⟨Z765,Z4106,(R Z7426 u85 85),Z765⟩,⟨(R u32 Z1629 32),Z4984,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z5746,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3181,Z6746,Z3181,Z3181⟩⟩,⟨⟨Z1022,Z4370,Z7566,Z1022⟩,⟨Z1840,Z5189,Z1840,Z1840⟩,⟨(R u112 Z2484 112),(R Z6057 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3451,Z6893,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z295,Z3677,(R Z7110 u85 85),Z295⟩,⟨Z1322,Z4718,Z7807,Z1322⟩,⟨(R u119 Z2022 119),Z5374,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z6358 u89 89),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u75 Z601 75),Z3870,(R (R (R Z7238 u10 10) u74 74) u89 89),(R u75 Z601 75)⟩,⟨(R Z1516 u85 85),Z4921,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2247 48),Z5550,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3051 u121 121),Z6536,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4170,Z7455,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1648 96),Z5023,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,Z5807,Z2401,Z2401⟩,⟨Z3249,(R Z6782 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4438,Z7596,(R (R Z1068 u5 5) u17 17)⟩,⟨Z1865,Z5222,Z1865,Z1865⟩,⟨(R u113 Z2556 113),Z6114,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R (R Z6916 u10 10) u74 74),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37026 ok37026)
