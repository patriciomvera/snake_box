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
private def s37322 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3408169) (lf 1071972167417741334) (lf 1138821)) (node (lf 15637815465) (lf 7527046288075924013086) (lf 15637815465) (lf 15637815465)) (node (lf 1753288) (lf 1157516373094875148) (lf 1753288) (lf 1753288)) (node (lf 1827033) (lf 6125012663782550487052) (lf 1827033) (lf 1827033))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 6272640672762163413028) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 8855274917277769089064) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 1157532866306408468) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175112365) (lf 7453151216593801478158) (lf 16175112365) (lf 16175112365))) (node (node (lf 47832447000599) (lf 9371765723749927010320) (lf 7748515309948968140842) (lf 47832447000599)) (node (lf 3825655833) (lf 9298140893534214635566) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 882795691481792545) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 9002920913168100835342) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 52228882882575) (lf 6715326497336932417564) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341883) (lf 9372062992111659581512) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 1157552661139882058) (lf 138003676356763) (lf 138003676356763)) (node (lf 14020102025499227619388) (lf 7748542319452104507412) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 11342585989) (lf 3359031) (lf 7453223280784909303834) (lf 11342585989)) (node (lf 1053944579064430763) (lf 7527082316872943042590) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128107132035269) (lf 1157562552583929868) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908965) (lf 9076536751577721241612) (lf 1908965) (lf 1908965))) (node (node (lf 113810124972175) (lf 5829855753602429288464) (lf 7748515306650433257508) (lf 113810124972175)) (node (lf 7583703081) (lf 9372026945722454507560) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 141298653020182) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574767) (lf 1098956382188781582) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31887850700827) (lf 5829873772398985314328) (lf 9224471008630530801706) (lf 31887850700827)) (node (lf 16711622809) (lf 9372080995515052818484) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 882796790993436705) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672215) (lf 9224480000436622770190) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319069) (lf 8043555121041219354652) (lf 1319069) (lf 1319069)) (node (lf 516157) (lf 9150666037728258162766) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 1157560359734657128) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227999) (lf 909811792090447894) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 13624254603) (lf 3539273) (lf 7453250302382673575962) (lf 13624254603)) (node (lf 11611234469) (lf 8043681222930297585694) (lf 11611234469) (lf 11611234469)) (node (lf 981897982156300426) (lf 1157518572252381198) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 65978214719528) (lf 9224137725765430362124) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 9731956877) (lf 7526974222785304559632) (lf 9224443983734231646244) (lf 9731956877)) (node (lf 1523894) (lf 9372026947921477763116) (lf 1523894) (lf 1523894)) (node (lf 16174948553) (lf 141304022384662) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374702) (lf 7748371179367729233934) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 981871590655615114) (lf 6346391613663047041048) (lf 9224480030123436720196) (lf 981871590655615114)) (node (lf 12819325083) (lf 8855337977568157040698) (lf 12819325083) (lf 12819325083)) (node (lf 14564384969) (lf 1125991174495322145) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 7231817312605183361044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1026915284316102788) (lf 9371765730346996776988) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105535) (lf 9372026971011221946454) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 7453124193896525578252) (lf 6376087639) (lf 6376087639)) (node (lf 1056881) (lf 1125990074983677974) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112709673787531) (lf 3440993) (lf 9002920919765170602010) (lf 112709673787531)) (node (lf 61027123585067) (lf 9372026940224896368670) (lf 61027123585067) (lf 61027123585067)) (node (lf 121509793849541) (lf 1157559254183215118) (lf 121509793849541) (lf 121509793849541)) (node (lf 1925323) (lf 9224317869750525509644) (lf 1925323) (lf 1925323))) (node (node (lf 117108525703317) (lf 9297870661063897497616) (lf 7748542329347709157414) (lf 117108525703317)) (node (lf 16443154581) (lf 9371846805035894243374) (lf 16443154581) (lf 16443154581)) (node (lf 48933972369429) (lf 1044923634571608090) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445818464106941382832) (lf 7748398200965493506062) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 121508719730843) (lf 9371765728147973521432) (lf 9224444021117626990696) (lf 121508719730843)) (node (lf 4094009373) (lf 9371927876426256826426) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 1157559256062263338) (lf 67626072694859) (lf 67626072694859)) (node (lf 69277555056698) (lf 7748380189865518874644) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 57728185999397) (lf 8043744272225569259548) (lf 57728185999397) (lf 57728185999397)) (node (lf 5637734469) (lf 141303619682337) (lf 5637734469) (lf 5637734469)) (node (lf 14966972575) (lf 9002677717688710758412) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 1107978974740693014) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1351813) (lf 3522857) (lf 1071984262045827094) (lf 1351813)) (node (lf 31888924573739) (lf 6862972508620426952734) (lf 31888924573739) (lf 31888924573739)) (node (lf 12101532535098593321028) (lf 882794047046451212) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1810649) (lf 8559982881516640485388) (lf 1810649) (lf 1810649))) (node (node (lf 1171471) (lf 3441021) (lf 8781397866791225835556) (lf 1171471)) (node (lf 8781505959783715651750) (lf 7822320299542938452008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 1157552657516003348) (lf 14027448523) (lf 14027448523)) (node (lf 16980418765) (lf 9002677718788222386190) (lf 16980418765) (lf 16980418765))) (node (node (lf 48929945346069) (lf 9371783738148436525072) (lf 9224254835848416624682) (lf 48929945346069)) (node (lf 3825541145) (lf 9372026949020989390894) (lf 3825541145) (lf 3825541145)) (node (lf 119311307415701) (lf 1157536165915082788) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135043461982617780) (lf 8781596013080202592270) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 122606218076303) (lf 7600770212876601507868) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 7896161338824648720460) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 1157559258209747018) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599029) (lf 9076707892761608142868) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 11342651537) (lf 3506491) (lf 9002749782979330211866) (lf 11342651537)) (node (lf 1417261) (lf 6863008537417445982238) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 141296773808142) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007269) (lf 7453232280287582666764) (lf 2007269) (lf 2007269))) (node (node (lf 113811198697611) (lf 6641512492847125954576) (lf 9224254832549881741348) (lf 113811198697611)) (node (lf 11879702673) (lf 7527055302971760164908) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 111061479538710) (lf 7583965261) (lf 7583965261)) (node (lf 69276749652014) (lf 6125012664882062114830) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 49481915809819) (lf 6641530511643681980440) (lf 8781560013969997512772) (lf 49481915809819)) (node (lf 34638576050203) (lf 8043699250522946633782) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038163) (lf 909818394999078950) (lf 14967038163) (lf 14967038163)) (node (lf 139654621749462) (lf 765693303332192276) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 29140078370853) (lf 7527055294175667142684) (lf 29140078370853) (lf 29140078370853)) (node (lf 499769) (lf 9372081009808703979598) (lf 499769) (lf 499769)) (node (lf 6241755165) (lf 1157562559160598638) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711701987074490430) (lf 1098962979258581014) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11476885643) (lf 3539277) (lf 9076563780872066908186) (lf 11476885643)) (node (lf 11879686309) (lf 8043708244528061857822) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 909815644944941070) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 9002893890470824935436) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14026940557) (lf 8043483056850111528976) (lf 7748398214159633039398) (lf 14026940557)) (node (lf 64324987297813) (lf 9371756733043346669614) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 1157516374034399258) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 9076536752677232869390) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 7379409281792660979736) (lf 9224317903835385970762) (lf 1286173)) (node (lf 16845856939) (lf 8043699252721969889338) (lf 16845856939) (lf 16845856939)) (node (lf 16711885013) (lf 882798996258062378) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238713) (lf 6125057704176870785044) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 30239724216359) (lf 7822257242551085383708) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 9372026973210245202010) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 9002650696090946486284) (lf 8523604055) (lf 8523604055)) (node (lf 2105585) (lf 945847186716147734) (lf 2105585) (lf 2105585)))) (node (node (node (lf 86321394720901) (lf 3539297) (lf 8781596019677272358938) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 6715398561528040243240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793849485) (lf 1125988427059118094) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943787) (lf 9224416948942327840780) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136348821) (lf 6420241635954756255760) (lf 9076707902657212792870) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 8855364992568851546158) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158293) (lf 1098966830100152346) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 9076563774274997141518) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6936696433977169445004) (lf 7822338305145354944536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107373) (lf 9298276008120105762874) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 1125993376136511530) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067032763) (lf 7231889370199221420052) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 97318121824421) (lf 9371927859933582409756) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 639588115115261964) (lf 112713432342661) (lf 112713432342661)) (node (lf 778321) (lf 738667307118805004) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 1044942872669356054) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 13221601413) (lf 3457325) (lf 1099009158747635734) (lf 13221601413)) (node (lf 102816082665643) (lf 7822203200455068467230) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270277) (lf 1157540562351046668) (lf 14564270277) (lf 14564270277)) (node (lf 1777873) (lf 9224065668171392303116) (lf 1777873) (lf 1777873))) (node (node (lf 43433863553039) (lf 3359103) (lf 7231889378995314442276) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 8855392010868080934952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040714443) (lf 88521021014038) (lf 16040714443) (lf 16040714443)) (node (lf 1135039063198040268) (lf 738668406630432782) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 10330573028833030774804) (lf 8043708236831480463376) (lf 9076707904856236048426) (lf 10330573028833030774804)) (node (lf 12416639145) (lf 9371765743541136310324) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 1157555957124677668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511255) (lf 8781695092272004923406) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8191210140627843104910) (lf 8855148809891132719132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 9372026965513663807564) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 1157552661676752978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549821) (lf 9224317874148572020756) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 92369178460292) (lf 3473729) (lf 7453232287984164061210) (lf 92369178460292)) (node (lf 90671650296583557193433100) (lf 7600896314765679738910) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6040436811) (lf 738678859104550926) (lf 6040436811) (lf 6040436811)) (node (lf 16443547813) (lf 9002758782482003574796) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837190414786698) (lf 7822104113566684741648) (lf 9002920925262728740900) (lf 927837190414786698)) (node (lf 16174686381) (lf 9371765739143089799212) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 141301337702422) (lf 7583965201) (lf 7583965201)) (node (lf 132507192090799) (lf 8559982882616152113166) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102814874558603) (lf 7600761203478323494936) (lf 8781596042767016542276) (lf 102814874558603)) (node (lf 11585104751533025091610) (lf 9371873831031705026614) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401625) (lf 945847189870624806) (lf 5973401625) (lf 5973401625)) (node (lf 139654554370230) (lf 1044916484389912596) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 99517413531813) (lf 8855220867485170778140) (lf 99517413531813) (lf 99517413531813)) (node (lf 466977) (lf 9150566961834990714964) (lf 466977) (lf 466977)) (node (lf 16980353243) (lf 1126035157578367094) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099734106302) (lf 765702099425329174) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1155085) (lf 3391829) (lf 8560172040397571784730) (lf 1155085)) (node (lf 11611185293) (lf 8043735266125826129950) (lf 11611185293) (lf 11611185293)) (node (lf 44535388872717) (lf 945833995731091470) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621449416) (lf 8781559983183671934988) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 29139004497941) (lf 6420178585559972954128) (lf 9224137740059081523238) (lf 29139004497941)) (node (lf 12416622757) (lf 7600896323561772761134) (lf 12416622757) (lf 12416622757)) (node (lf 6040502355) (lf 882794047985975322) (lf 6040502355) (lf 6040502355)) (node (lf 13577380161132323012656) (lf 7453232281387094294542) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 33537051025421) (lf 8043492068447412797464) (lf 9003083075740035301450) (lf 33537051025421)) (node (lf 1548349) (lf 8855364999165921312826) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 1157536166317735978) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302006923448) (lf 7748371182666264117268) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29689901285415) (lf 9297996768450533867548) (lf 29689901285415) (lf 29689901285415)) (node (lf 1450145) (lf 9298276037806919712880) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 6051198665889813790732) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 1107976775717404694) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112710479126669) (lf 3482023) (lf 8781695098869074690074) (lf 112710479126669)) (node (lf 97318524477583) (lf 8043564134837543878696) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 725164212334313492) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517099) (lf 9224470992137856385036) (lf 16980517099) (lf 16980517099))) (node (node (lf 954862087519273109) (lf 6862972500923845558288) (lf 9002956955159259398182) (lf 954862087519273109)) (node (lf 11437512784544570728486) (lf 8855392014166615818286) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327135043605) (lf 1125984577425514522) (lf 64327135043605) (lf 64327135043605)) (node (lf 65978550091828) (lf 8560172033800502018062) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 8117414157133615890572) (lf 9298140881439586730008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 9371864833728054919240) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 1157540566109143108) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052860663316666) (lf 9002776801278559600660) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 11879653543) (lf 6862945487022662680606) (lf 11879653543) (lf 11879653543)) (node (lf 1026937276964864197) (lf 76968028717068) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 761889) (lf 909804095509020684) (lf 761889) (lf 761889)) (node (lf 3440925) (lf 1126007667169984534) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 188431) (lf 3506479) (lf 1126035154961088534) (lf 188431)) (node (lf 102816082649227) (lf 9297942726354516951070) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712329) (lf 1157559254048997388) (lf 1712329) (lf 1712329)) (node (lf 1712289) (lf 7748371178268217606156) (lf 1712289) (lf 1712289))) (node (node (lf 87420906365067) (lf 3473791) (lf 9002776810074652622884) (lf 87420906365067)) (node (lf 3288703017) (lf 9298140890235679752232) (lf 3288703017) (lf 3288703017)) (node (lf 14966972559) (lf 91270269943830) (lf 14966972559) (lf 14966972559)) (node (lf 1135035764260307116) (lf 909805195020648462) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 32437673631771) (lf 9298140877041540218896) (lf 9002956957358282653738) (lf 32437673631771)) (node (lf 12416622745) (lf 9150539922645040398388) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 1125990077601628196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69277286588502) (lf 9003083042754686468110) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 270365) (lf 6862945485923151052828) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 9371909873022863589454) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 1157560358258262098) (lf 6241869909) (lf 6241869909)) (node (lf 69827243728991) (lf 738675003700232214) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 109962438312080) (lf 3408201) (lf 9002758790178584969242) (lf 109962438312080)) (node (lf 97318390292645) (lf 8855274911780210950174) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221707) (lf 747675612126429198) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642281) (lf 7748398199865981878284) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10035389081661512728588) (lf 9297843639466133225488) (lf 9002956954059747770404) (lf 10035389081661512728588)) (node (lf 12550856885) (lf 8855364991469339918380) (lf 12550856885) (lf 12550856885)) (node (lf 14027448465) (lf 134151224066070) (lf 14027448465) (lf 14027448465)) (node (lf 140203773485263) (lf 9224065669270903930894) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120407194820747) (lf 9150287705672744402968) (lf 9003056050843736145988) (lf 120407194820747)) (node (lf 16845873339) (lf 9372026953419035902006) (lf 16845873339) (lf 16845873339)) (node (lf 8120901705) (lf 1157555957258895398) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393785) (lf 1125981278890541076) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99517413499013) (lf 8043591149838238384156) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 9372026969911710318676) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 6051171644292049518604) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 1044925280483049494) (lf 2105473) (lf 2105473)))) (node (node (node (lf 42334217805837) (lf 3359067) (lf 9224254827052323602458) (lf 42334217805837)) (node (lf 26941189349415) (lf 9150566932148176764958) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052440094493409292) (lf 1071945231530573838) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1117024664621220008) (lf 8560235083095773691916) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 28589181566997) (lf 7526983229984559317008) (lf 8781532975879558823974) (lf 28589181566997)) (node (lf 12685058197) (lf 9297996778346138517550) (lf 12685058197) (lf 12685058197)) (node (lf 14363033811) (lf 945840589646340122) (lf 14363033811) (lf 14363033811)) (node (lf 16175194321) (lf 9002758783581515202574) (lf 16175194321) (lf 16175194321))) (node (node (lf 85837127663781805736230924) (lf 9371657641756916432920) (lf 9003056058540317540434) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 8043735281518988918842) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 1071950180607967274) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827377979451) (lf 9224110708565712601108) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12215238823) (lf 9371864809538799108124) (lf 12215238823) (lf 12215238823)) (node (lf 1613893) (lf 88520082333708) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 7453151215494289850380) (lf 14967038159) (lf 14967038159)) (node (lf 3408145) (lf 945849385739436054) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112711552835717) (lf 3424633) (lf 9224443978236673507354) (lf 112711552835717)) (node (lf 96218744414351) (lf 9371729708147047514152) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 1157516373631746068) (lf 1695823) (lf 1695823)) (node (lf 16980467885) (lf 6051198666989325418510) (lf 16980467885) (lf 16980467885))) (node (node (lf 30238650343447) (lf 9297942718657935556624) (lf 9224443984833743274022) (lf 30238650343447)) (node (lf 16577454263) (lf 8855401021365870575662) (lf 16577454263) (lf 16577454263)) (node (lf 119311307530437) (lf 747687700647411745) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028021) (lf 9224254820455253835790) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 34636696870927) (lf 6198817663272125448220) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091037) (lf 9150566955237920948296) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139035) (lf 1157560357318737988) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 7748515297854340235284) (lf 2072701) (lf 2072701))) (node (node (lf 11879653541) (lf 8043537107742221467678) (lf 11879653541) (lf 11879653541)) (node (lf 1026937276964839556) (lf 1157515273583230988) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1056849) (lf 1098955282677153804) (lf 1056849) (lf 1056849)) (node (lf 3408159) (lf 1098989367538040854) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1130628) (lf 3424553) (lf 1098993765584617494) (lf 1130628)) (node (lf 8560118009301034123428) (lf 7822194193255813709854) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1753294) (lf 765688905285771276) (lf 1753294) (lf 1753294)) (node (lf 1827025) (lf 6272586616372495335436) (lf 1827025) (lf 1827025))) (node (node (lf 7527046286980976582794) (lf 3375485) (lf 7231871364596804927524) (lf 7527046286980976582794)) (node (lf 131404458746023) (lf 9150422822457658785832) (lf 131404458746023) (lf 131404458746023)) (node (lf 61029271330831) (lf 909808493555621908) (lf 61029271330831) (lf 61029271330831)) (node (lf 16980517069) (lf 7748299121773691174926) (lf 16980517069) (lf 16980517069))) (node (node (lf 3691241495) (lf 7527109330774125920272) (lf 8781532978078582079530) (lf 3691241495)) (node (lf 8120639543) (lf 9371927869829187059758) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 882795697723179044) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 9076707889463073259534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86441664369572614550798358) (lf 6862900449926877265948) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 9372081006510169096264) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 1071967769371164705) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 8560199058696801173524) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13490069637) (lf 3424567) (lf 7748371185964799000602) (lf 13490069637)) (node (lf 1053937981860438154) (lf 7822230222052832739358) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027399365) (lf 725160913396727822) (lf 14027399365) (lf 14027399365)) (node (lf 16443580645) (lf 9224110704167666089996) (lf 16443580645) (lf 16443580645))) (node (node (lf 113811198713999) (lf 6198790635077291409424) (lf 8781532974780047196196) (lf 113811198713999)) (node (lf 7583703057) (lf 9298275998224501112872) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 107756703195158) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 1107963581577740302) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 49480036745243) (lf 6198808653873847435288) (lf 9224480015829785559082) (lf 49480036745243)) (node (lf 1531963) (lf 8043618185729653817398) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 882796797234806822) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672183) (lf 693635708220522516) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319065) (lf 9297933718055750565916) (lf 1319065) (lf 1319065)) (node (lf 516153) (lf 9298239990318203011150) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 1157562558757945448) (lf 8389369941) (lf 8389369941)) (node (lf 69826975227967) (lf 945840589646282774) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 10403045515) (lf 3391821) (lf 7748398207562563272730) (lf 10403045515)) (node (lf 12684992683) (lf 7600977379558972555294) (lf 12684992683) (lf 12684992683)) (node (lf 1053955576194228362) (lf 882783596853862414) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 65977744687144) (lf 7453367388276404027404) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 11879456911) (lf 7600761199080276983824) (lf 9224480012531250675748) (lf 11879456911)) (node (lf 1482805) (lf 9372080991117006307372) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 738675003700289562) (lf 14027399313) (lf 14027399313)) (node (lf 1080995317913600174) (lf 8560027918612425900046) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 981886983952629915) (lf 6420178589958019465240) (lf 8781596046065551425610) (lf 981886983952629915)) (node (lf 16845889723) (lf 9150485882748046737466) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 1125991177113255974) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 7748326146669990330388) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1026919682362613892) (lf 7379535384781250838556) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1548473) (lf 9372081014206750490710) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 7748272099076415275020) (lf 6376087631) (lf 6376087631)) (node (lf 2105599) (lf 765703198936973334) (lf 2105599) (lf 2105599)))) (node (node (node (lf 95118293049483) (lf 3473761) (lf 9076707896060143026202) (lf 95118293049483)) (node (lf 61026049810447) (lf 9372062969021915398174) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980293) (lf 1107974028549603342) (lf 13758980293) (lf 13758980293)) (node (lf 1925291) (lf 8781695091172493295628) (lf 1925291) (lf 1925291))) (node (node (lf 117108257235077) (lf 9371657637358869921808) (lf 8560199068592405823526) (lf 117108257235077)) (node (lf 134702591025317) (lf 9371864819434403758126) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995624981) (lf 1157552657918656538) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 8560054940210190172174) (lf 2007157) (lf 2007157))) (node (node (lf 103914386137229) (lf 8043618169236979400728) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 9150666026733141884986) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 1107978977626996778) (lf 50033349713947) (lf 50033349713947)) (node (lf 68177976049722) (lf 8781397857995132813332) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 10920724719606218145828) (lf 8855419025868775440412) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5637767237) (lf 134151224172660) (lf 5637767237) (lf 5637767237)) (node (lf 17114587295) (lf 9076464693983683182604) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 1125993373518610454) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1613957) (lf 3375405) (lf 1099005860212703254) (lf 1613957)) (node (lf 3087368235) (lf 7379481342685233922078) (lf 3087368235) (lf 3087368235)) (node (lf 1477237858288402505) (lf 909815644810723340) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 1810641) (lf 8781343810401557757964) (lf 1810641) (lf 1810641))) (node (node (lf 2080514063) (lf 3473789) (lf 9002758795676143108132) (lf 2080514063)) (node (lf 8781442908838841073806) (lf 9371846801737359360040) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730831) (lf 1157559254585868308) (lf 16040730831) (lf 16040730831)) (node (lf 16980418733) (lf 9076464695083194810382) (lf 16980418733) (lf 16980418733))) (node (node (lf 10330428900450345598996) (lf 7600977371862391160848) (lf 7748542331546732412970) (lf 10330428900450345598996)) (node (lf 8120639529) (lf 9298276001523035996206) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 945846087204503585) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027413064843444) (lf 9002956941965119864846) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 855771900802187406) (lf 7822131141761518780444) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8523341855) (lf 9371900864724097204300) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 1157560357721391178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599005) (lf 9224281845351552991252) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13490135185) (lf 3375425) (lf 9224110711864247484442) (lf 13490135185)) (node (lf 26941055131685) (lf 8043600158137004769310) (lf 26941055131685) (lf 26941055131685)) (node (lf 49483258363979) (lf 725164211931660302) (lf 49483258363979) (lf 49483258363979)) (node (lf 1876165) (lf 7748380185467472363532) (lf 1876165) (lf 1876165))) (node (node (lf 113811198828687) (lf 6862873421732043227152) (lf 7748542328248197529636) (lf 113811198828687)) (node (lf 16174686383) (lf 7600842279266732589100) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 141300800765974) (lf 5436448785) (lf 5436448785)) (node (lf 61580100878382) (lf 7231817309306648477710) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 87421711769739) (lf 6862891440528599253016) (lf 9002920942854914785348) (lf 87421711769739)) (node (lf 67624193450027) (lf 9371864823832450269238) (lf 67624193450027) (lf 67624193450027)) (node (lf 16577650899) (lf 1157536166049300518) (lf 16577650899) (lf 16577650899)) (node (lf 139654621749430) (lf 882786895388655636) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 2953117733) (lf 7600842270470639566876) (lf 2953117733) (lf 2953117733)) (node (lf 499761) (lf 8043744303011894837332) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 1157560360539963508) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 1107970178647539734) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13624369291) (lf 3440975) (lf 9224137733462011756570) (lf 13624369291)) (node (lf 11879686285) (lf 8855364983772758523934) (lf 11879686285) (lf 11879686285)) (node (lf 44535388921925) (lf 1157536164438687758) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803241) (lf 9076680866765797359628) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14027202705) (lf 9371648630159615164432) (lf 8781415882289246978086) (lf 14027202705)) (node (lf 11363464596172608667668) (lf 7896026214343152943150) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 49483795300435) (lf 765696601867165722) (lf 49483795300435) (lf 49483795300435)) (node (lf 62129856913489) (lf 9224110705267177717774) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944730714125) (lf 7526983234382605828120) (lf 8781695125257353756746) (lf 15944730714125)) (node (lf 16845856923) (lf 9298077849736501100602) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 1157532867782803498) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812360920) (lf 6272631656766815633428) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3154452519) (lf 8043618171436002656284) (lf 3154452519) (lf 3154452519)) (node (lf 1515697) (lf 9298276025712291807322) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 9076437672385918910476) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 1044926379994693654) (lf 3416479) (lf 3416479)))) (node (node (node (lf 95117487743109) (lf 3408241) (lf 9002956948562189631514) (lf 95117487743109)) (node (lf 97318524510375) (lf 7379481348182792060968) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980237) (lf 1157562552718147598) (lf 13758980237) (lf 13758980237)) (node (lf 16846250187) (lf 9003083041655174840332) (lf 16846250187) (lf 16846250187))) (node (node (lf 117110136283269) (lf 7600833256674315042832) (lf 9224281855247157641254) (lf 117110136283269)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1157559254988521498) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 9224137726864941989902) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8117288054694580748428) (lf 8043699234030272217112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 9372062984415078187066) (lf 12685107357) (lf 12685107357)) (node (lf 104575551798932480008470554) (lf 1157562554597195818) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140204578660539) (lf 7453250299084138692628) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101716168335525) (lf 9298239962830412316700) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907571875973) (lf 725157614727577612) (lf 125907571875973) (lf 125907571875973)) (node (lf 778273) (lf 747674506507763724) (lf 778273) (lf 778273)) (node (lf 3522841) (lf 1071964470836232214) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 11074183301) (lf 3506477) (lf 1108016358136594454) (lf 11074183301)) (node (lf 96218878664843) (lf 8043564129339985739806) (lf 96218878664843) (lf 96218878664843)) (node (lf 15638012101) (lf 1157552656979132428) (lf 15638012101) (lf 15638012101)) (node (lf 2105561) (lf 6125057699778824273932) (lf 2105561) (lf 2105561))) (node (node (lf 3154370575) (lf 3383707) (lf 7453250307880231714852) (lf 3154370575)) (node (lf 3288719405) (lf 9150539916047970631720) (lf 3288719405) (lf 3288719405)) (node (lf 13893197967) (lf 141297579147286) (lf 13893197967) (lf 13893197967)) (node (lf 1135039063198040236) (lf 747675606019391502) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 12416393365) (lf 8855364976076177129488) (lf 9224281857446180896810) (lf 12416393365)) (node (lf 12416639129) (lf 8043618184630142189620) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 1098968476816801825) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69827109511223) (lf 9003056021156922195982) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 999903581619609742) (lf 9150296715071022415900) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325179) (lf 9372062994310682837068) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 1157555960211685458) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345000124) (lf 8781695095570539806740) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 109961364504708) (lf 3506497) (lf 7748380193164053757978) (lf 109961364504708)) (node (lf 11068316686594672508964) (lf 7822257243650597011486) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 120410416455883) (lf 1157515273717448718) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369543845) (lf 9076545758776975998988) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354318991) (lf 8043465042451602014224) (lf 9076707901557701165092) (lf 927837191354318991)) (node (lf 11879653521) (lf 8043618180232095678508) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 127554154201110) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735759) (lf 8781343811501069385742) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120407060603019) (lf 7822122132363240767512) (lf 9002956971651933814852) (lf 120407060603019)) (node (lf 94905178124558541550600218) (lf 9371900852629469298742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 1157540564095877158) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 1071938082556788756) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 9371729701549977747484) (lf 125905692598437) (lf 125905692598437)) (node (lf 1056825) (lf 9371927890719907987540) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 1157562559697469558) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099733975230) (lf 882795691481792534) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 24740957921293) (lf 3424597) (lf 8781532969282489057306) (lf 24740957921293)) (node (lf 12684992653) (lf 9371900839435329765406) (lf 12684992653) (lf 12684992653)) (node (lf 51132458639373) (lf 1157540562485264398) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117024664621449384) (lf 9002920912068589207564) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 46731190542357) (lf 6641539514444890226704) (lf 7453367402570055188518) (lf 46731190542357)) (node (lf 12416622741) (lf 8043618181331607306286) (lf 12416622741) (lf 12416622741)) (node (lf 120410953392339) (lf 1157532866709061658) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 7748380186566983991310) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51129237069837) (lf 8855148807692109463576) (lf 9076870052035007725642) (lf 51129237069837)) (node (lf 4094124085) (lf 9298086856935755857978) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 945849385739436065) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 8781388850795878055956) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100617059377319) (lf 9371783744745506291740) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105521) (lf 9372063014101892137072) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 6124985642184786214924) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 1125991174495322134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552868493) (lf 3506545) (lf 9224416956638909235226) (lf 112711552868493)) (node (lf 131403519221927) (lf 8855220874082240544808) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758931085) (lf 1157509776561881108) (lf 13758931085) (lf 13758931085)) (node (lf 16175161549) (lf 9224479999337111142412) (lf 16175161549) (lf 16175161549))) (node (node (lf 954862087250813060) (lf 7527055287578597376016) (lf 9224317884044176670758) (lf 954862087250813060)) (node (lf 12416639143) (lf 9150539919346505515054) (lf 12416639143) (lf 12416639143)) (node (lf 102762089264516544363790356) (lf 1125988427864424474) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68177573347380) (lf 8781532962685419290638) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 17044242358287) (lf 9371927857734559154200) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091061) (lf 8855392028460266979400) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 1157552660737228868) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372081034554964132026) (lf 9076563777573532024852) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 128104984289447) (lf 7379454321087469649950) (lf 128104984289447) (lf 128104984289447)) (node (lf 954875284611965060) (lf 88520081457164) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 729169) (lf 945832893064855564) (lf 729169) (lf 729169)) (node (lf 3490077) (lf 945866977925742614) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 319503) (lf 3391797) (lf 6125057707475405668378) (lf 319503)) (node (lf 129205167055019) (lf 9371729702649489375262) (lf 129205167055019) (lf 129205167055019)) (node (lf 15638143177) (lf 1157560353560641548) (lf 15638143177) (lf 15638143177)) (node (lf 9445732885817342951584) (lf 8560027917512914272268) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96216999387275) (lf 3506559) (lf 9076563786369625047076) (lf 96216999387275)) (node (lf 3288702993) (lf 9371927866530652176424) (lf 3288702993) (lf 3288702993)) (node (lf 16040714383) (lf 141298384551958) (lf 16040714383) (lf 16040714383)) (node (lf 1135039062795190444) (lf 945833992576483342) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 50029859676187) (lf 9371927853336512643088) (lf 9076743933653255077930) (lf 50029859676187)) (node (lf 16711622837) (lf 9371927873127721943092) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834291348) (lf 1157562554194542628) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69277286588470) (lf 9076870019049658892302) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 270361) (lf 8043537106642709839900) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 8855419053356566134862) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 1157562557281550418) (lf 6241869901) (lf 6241869901)) (node (lf 69827243728959) (lf 747682203089190934) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 9597722763) (lf 3424585) (lf 9076545766473557393434) (lf 9597722763)) (node (lf 11879686315) (lf 9150422816960100646942) (lf 11879686315) (lf 11879686315)) (node (lf 129206375243915) (lf 1157516373229092878) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129453998121) (lf 8781415867995595816972) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849072140) (lf 5829873768000938803216) (lf 9076743930354720194596) (lf 82209907429036952849072140)) (node (lf 12483739828) (lf 9371873825534146887724) (lf 12483739828) (lf 12483739828)) (node (lf 14027432137) (lf 141303619682326) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485231) (lf 6125057700878335901710) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120409073901723) (lf 9297861658262689251352) (lf 9076843027138708570180) (lf 120409073901723)) (node (lf 103916399583387) (lf 9372062982216054931510) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 1098969576328445985) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295481) (lf 6051225691885624573972) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125906229502117) (lf 6863008536317934354460) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564857) (lf 9298276022413756923988) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 6124958620587021942796) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 1071946878649925654) (lf 1056895) (lf 1056895)))) (node (node (node (lf 41784394874893) (lf 3391835) (lf 7748542322750639390746) (lf 41784394874893)) (node (lf 61026184060971) (lf 9298140884738121613342) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912724082885) (lf 1157555955648282638) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052578913616040) (lf 8781596011980690964492) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46181367611413) (lf 7822131135164449013776) (lf 9002893904764476096550) (lf 46181367611413)) (node (lf 16443220149) (lf 9371783754641110941742) (lf 16443220149) (lf 16443220149)) (node (lf 14631469267) (lf 945844442769276954) (lf 14631469267) (lf 14631469267)) (node (lf 16175194289) (lf 9076545759876487626766) (lf 16175194289) (lf 16175194289))) (node (node (lf 86322065875085) (lf 7527046284777389129752) (lf 9003083080138081812562) (lf 86322065875085)) (node (lf 4094074925) (lf 8855419042361449857082) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195851) (lf 1157555957527330858) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727731871803) (lf 6272640663966070390804) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1384489) (lf 8043708243428550230044) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 88520216551438) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 7748299120674179547148) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 1044928579017981974) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 9076897047244492931098) (lf 112711552966797)) (node (lf 131403384971431) (lf 9371765736944066543656) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806795) (lf 765693303332282388) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772262573) (lf 6124985643284297842702) (lf 15772262573) (lf 15772262573))) (node (node (lf 47830836387863) (lf 9371729694952907980816) (lf 9224471006431507546150) (lf 47830836387863)) (node (lf 16577388711) (lf 9150548926545760272430) (lf 16577388711) (lf 16577388711)) (node (lf 121510330785989) (lf 747687708901818404) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641074869) (lf 7748542316153569624078) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 52228882915343) (lf 6346391615862070296604) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341815) (lf 9298239987019668127816) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 1157562556342026308) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732084829) (lf 8560172037099036901396) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 128104984289445) (lf 9150341752166807830558) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430101705) (lf 747674506507853836) (lf 14430101705) (lf 14430101705)) (node (lf 663585) (lf 1107962482066112524) (lf 663585) (lf 663585)) (node (lf 3440927) (lf 1107996566926999574) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 1155205) (lf 3457321) (lf 1108000964973576214) (lf 1155205)) (node (lf 1400875) (lf 8043555122140730982430) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 765700456734605324) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 7231817308207136849932) (lf 2105567) (lf 2105567))) (node (node (lf 7527046286980775231620) (lf 3391869) (lf 7453232293481722200100) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 9297996775047603634216) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1157536164841340948) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517037) (lf 8559955861018387841038) (lf 16980517037) (lf 16980517037))) (node (node (lf 387339256781275159) (lf 8043618164838932889616) (lf 9002893906963499352106) (lf 387339256781275159)) (node (lf 3825639449) (lf 9150666020136072118318) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319253) (lf 1157532867380150308) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982748884) (lf 9224281842053018107918) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 86441664369572614550798350) (lf 7379409283991684235292) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 8043708269816829296716) (lf 8523341879) (lf 8523341879)) (node (lf 120410684874907) (lf 1157555959674814538) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227422780) (lf 8781559987581718446100) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11342651525) (lf 3359035) (lf 8560027925209495666714) (lf 11342651525)) (node (lf 1053944578930204810) (lf 8043591150937750011934) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 15638012101) (lf 1157506477624295438) (lf 15638012101) (lf 15638012101)) (node (lf 15638241477) (lf 6272640659568023879692) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 6346364587667236257808) (lf 9002893903664964468772) (lf 96217938911371)) (node (lf 11879702701) (lf 9372062974519473537064) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 107762944606230) (lf 5436465169) (lf 5436465169)) (node (lf 69826438094895) (lf 1125977980355657742) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 405355854314045467) (lf 6346382606463792283672) (lf 7748542345840383574084) (lf 405355854314045467)) (node (lf 67624059232299) (lf 9371783759039157452854) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384979) (lf 882796795087323174) (lf 14564384979) (lf 14564384979)) (node (lf 136905775308983) (lf 738671705165316116) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319057) (lf 9371720694350722990108) (lf 1319057) (lf 1319057)) (node (lf 516145) (lf 9372026966613175435342) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1157559260625666158) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 1044919782924828694) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11476787339) (lf 3457357) (lf 8560054946807259938842) (lf 11476787339)) (node (lf 11611234445) (lf 8043699237328807100446) (lf 11611234445) (lf 11611234445)) (node (lf 1053962173263995018) (lf 882794047180668942) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 132506789388489) (lf 7748515293456293724172) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940559) (lf 7822122127965194256400) (lf 7231889380094826070054) (lf 14026940559)) (node (lf 33538661720085) (lf 7600869301964008489006) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948497) (lf 738678859909857306) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788145326) (lf 8781388847497343172622) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 981886983818403978) (lf 6641539518842936737816) (lf 9002956974950468698186) (lf 981886983818403978)) (node (lf 138001528610987) (lf 9298059835337991585850) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384921) (lf 1157562554328760358) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 9076491719979493965844) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1026919682631049348) (lf 7527109337371195686940) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1548465) (lf 9150666044325327929434) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 8559928838321111941132) (lf 8523604059) (lf 8523604059)) (node (lf 2105597) (lf 882796790993436694) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112710479093899) (lf 3490145) (lf 9224281848650087874586) (lf 112710479093899)) (node (lf 61026049777679) (lf 9372080983420424912926) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 1157560353694859278) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 9003056020057410568204) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136316053) (lf 9150341744470226436112) (lf 8781559997477323096102) (lf 117110136316053)) (node (lf 134702859460773) (lf 7822347324439237607470) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 1071945232335880218) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 8781415869095107444750) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121506572181645) (lf 9297996766251510611992) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107741) (lf 9298239979323086733370) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 1157560355573907498) (lf 67626072694811) (lf 67626072694811)) (node (lf 69277487677498) (lf 9002758786880050085908) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 10920940896786848227366) (lf 9150566931048665137180) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 117111747322053) (lf 141303753916449) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 9224038646573628030988) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 909834881834975254) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 10000375941) (lf 3391789) (lf 1108013059601661974) (lf 10000375941)) (node (lf 3892674603) (lf 7527055295275178770462) (lf 3892674603) (lf 3892674603)) (node (lf 12101532535098593321028) (lf 1157536164304470028) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105565) (lf 9002704739286475030540) (lf 2105565) (lf 2105565))) (node (node (lf 25840603766799) (lf 3506557) (lf 9076545771971115532324) (lf 25840603766799)) (node (lf 8781505959783715651726) (lf 9371864816135868874792) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448463) (lf 1157560354097512468) (lf 14027448463) (lf 14027448463)) (node (lf 15369609389) (lf 9224038647673139658766) (lf 15369609389) (lf 15369609389))) (node (node (lf 84628054252200188107210772) (lf 7822338300747308433424) (lf 8781559999676346351658) (lf 84628054252200188107210772)) (node (lf 8120639513) (lf 9372062977818008420398) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 1157540563961659428) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041811574325428) (lf 9076743918260092289038) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 999887088878043278) (lf 7895918118056491204636) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12819325111) (lf 9298140910026889052236) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 1126010965704917025) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598973) (lf 8560235087493820203028) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13490266257) (lf 3408193) (lf 6272640667264605274138) (lf 13490266257)) (node (lf 33538124898341) (lf 7379535385880762466334) (lf 33538124898341) (lf 33538124898341)) (node (lf 5235114059) (lf 1157509776159227918) (lf 5235114059) (lf 5235114059)) (node (lf 1876133) (lf 8560036924712169029644) (lf 1876133) (lf 1876133))) (node (node (lf 783713206245908618) (lf 7526956208386795044880) (lf 8560199067492894195748) (lf 783713206245908618)) (node (lf 11879686313) (lf 8855220876281263800364) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 115454224113686) (lf 7583965257) (lf 7583965257)) (node (lf 69276682272814) (lf 7453178238191565750286) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 102815008792731) (lf 7379400274593406222360) (lf 9224281871739832057924) (lf 102815008792731)) (node (lf 67624193450011) (lf 7896134305132256542774) (lf 67624193450011) (lf 67624193450011)) (node (lf 16577716439) (lf 945847186716147745) (lf 16577716439) (lf 16577716439)) (node (lf 136356019486902) (lf 909808493555531796) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 3489988645) (lf 7822203199355556839452) (lf 3489988645) (lf 3489988645)) (node (lf 499745) (lf 9150548947436481200212) (lf 499745) (lf 499745)) (node (lf 14832853205) (lf 1126034055449444385) (lf 14832853205) (lf 14832853205)) (node (lf 140204578824415) (lf 1125984577425457174) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13624500363) (lf 3457359) (lf 7453367395972985421850) (lf 13624500363)) (node (lf 103915460010125) (lf 9371873817837565493278) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688581) (lf 945833992576573454) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789159081) (lf 9224254819355742208012) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7674638256168252850316) (lf 6198817656675055681552) (lf 9002776811174164250662) (lf 7674638256168252850316)) (node (lf 11363716799950966136852) (lf 9150404811357684154414) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5772050515) (lf 765700457674129434) (lf 5772050515) (lf 5772050515)) (node (lf 62129856913457) (lf 6272640660667535507470) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 33537051025429) (lf 7600770210677578252312) (lf 9003056054142271029322) (lf 33537051025429)) (node (lf 138001260044443) (lf 9371864826031473524794) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885001) (lf 909820588183601185) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 7231862348601457147924) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691323431) (lf 8855274910680699322396) (lf 3691323431) (lf 3691323431)) (node (lf 1515681) (lf 9372063002007264231514) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 9224011624975863758860) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 1071947978161569814) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112709673787525) (lf 3441009) (lf 9076743924857162055706) (lf 112709673787525)) (node (lf 97318524510351) (lf 7600842277067709333544) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 88520618328084) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 9076870017950147264524) (lf 16846250155) (lf 16846250155))) (node (node (lf 810733705035423876) (lf 8043555114444149587984) (lf 8560235097389424853030) (lf 810733705035423876)) (node (lf 65424633159703) (lf 9298086850338686091310) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327672045637) (lf 1107974029354909722) (lf 64327672045637) (lf 64327672045637)) (node (lf 68177774944340) (lf 7453367389375915655182) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 8117414157133615939732) (lf 9371864807339775852568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 9372080998813587701818) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961242) (lf 909834887673495620) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1144052860663447770) (lf 7748398204264028389396) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 11342766245) (lf 9372026939125384740892) (lf 11342766245) (lf 11342766245)) (node (lf 125908377247941) (lf 1157503178955145228) (lf 125908377247941) (lf 125908377247941)) (node (lf 761945) (lf 765688905285681164) (lf 761945) (lf 761945)) (node (lf 3375389) (lf 1098986069003108374) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 13221666949) (lf 3522861) (lf 1108019656671526934) (lf 13221666949)) (node (lf 102815948431499) (lf 8855220868584682405918) (lf 102815948431499) (lf 102815948431499)) (node (lf 1646789) (lf 1157555955514064908) (lf 1646789) (lf 1646789)) (node (lf 1777825) (lf 6272631652368769122316) (lf 1777825) (lf 1777825))) (node (node (lf 5301985295) (lf 3408255) (lf 7748398213060121411620) (lf 5301985295)) (node (lf 3288719377) (lf 9298113868637915480104) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717199) (lf 90162369667094) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080992568731861164) (lf 765690004797308942) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 972878685320454292) (lf 9371873810140984098832) (lf 8560235099588448108586) (lf 972878685320454292)) (node (lf 16711622839) (lf 7822338320538517733428) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406036) (lf 1157559255659610148) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440148023) (lf 9076842997451894620174) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1318945) (lf 9297870667660967264284) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 9372081008709192351820) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 1098993766457311314) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089087) (lf 9224416953340374351892) (lf 2089087) (lf 2089087)))) (node (node (node (lf 109962438246532) (lf 3522881) (lf 8560036932408750424090) (lf 109962438246532)) (node (lf 11068316686594672508940) (lf 7896044219945569435678) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 129206509478091) (lf 747675606019481614) (lf 129206509478091) (lf 129206509478091)) (node (lf 1908841) (lf 9224119711366920847372) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 8855121781696298680336) (lf 9224281854147646013476) (lf 1187857)) (node (lf 16174686377) (lf 7822338316140471222316) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 141302814277654) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735727) (lf 9002704740385986658318) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120409073885339) (lf 8043483061248158040088) (lf 9076743947946906239044) (lf 120409073885339)) (node (lf 12685107371) (lf 9298140897932261146678) (lf 12685107371) (lf 12685107371)) (node (lf 8120901717) (lf 1157552658723962918) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 1098959680723664916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517145063557) (lf 6862999529118679597084) (lf 99517145063557) (lf 99517145063557)) (node (lf 401441) (lf 9150666041026793046100) (lf 401441) (lf 401441)) (node (lf 14832804045) (lf 639588114377064460) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 909817289648668694) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 42333143965709) (lf 3473749) (lf 9002893898167406329882) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 8043744273325080887326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249052440094493458500) (lf 1044923633766301710) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1080992018976014504) (lf 9076707888363561631756) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 46732801155093) (lf 6862900443329807499280) (lf 7748515307749944885286) (lf 46732801155093)) (node (lf 16443187381) (lf 8855274920576303972398) (lf 16443187381) (lf 16443187381)) (node (lf 119861130461395) (lf 909815645750247450) (lf 119861130461395) (lf 119861130461395)) (node (lf 13577380161131920359472) (lf 8560036925811680657422) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 85837127663781805736280084) (lf 9150296712871999160344) (lf 9224471026222716846154) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 9371873833230728282170) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978123) (lf 1157540564364312618) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 9002749779680795328532) (lf 2056315) (lf 2056315))) (node (node (lf 11678318759) (lf 7822338307344378200092) (lf 11678318759) (lf 11678318759)) (node (lf 2105505) (lf 9372081028500401651824) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 6272559594774731063308) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 882798990016725014) (lf 3383707) (lf 3383707)))) (node (node (node (lf 95118293049477) (lf 3539313) (lf 9003083049351756234778) (lf 95118293049477)) (node (lf 131403519221903) (lf 9150368779262130241576) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738445) (lf 738671705165406228) (lf 14832738445) (lf 14832738445)) (node (lf 16175161517) (lf 666610811652964366) (lf 16175161517) (lf 16175161517))) (node (node (lf 954862087519248516) (lf 8855220860888101011472) (lf 9003083055948826001446) (lf 954862087519248516)) (node (lf 16577405111) (lf 9298113871936450363438) (lf 16577405111) (lf 16577405111)) (node (lf 102762974726248130400632852) (lf 1125984577896005658) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028069) (lf 9002893891570336563214) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 34636696870935) (lf 9372026936926361485336) (lf 34636696870935) (lf 34636696870935)) (node (lf 12684992669) (lf 9150539933640156676168) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 1157555959272161348) (lf 138003542139083) (lf 138003542139083)) (node (lf 1135045110511911098) (lf 9224137730163476873236) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 12416524455) (lf 7527028273677414498334) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878649892996) (lf 725164211797442572) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1056857) (lf 1044912086343401484) (lf 1056857) (lf 1056857)) (node (lf 3522845) (lf 1044946171204288534) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 319511) (lf 3424565) (lf 6272631660065350516762) (lf 319511)) (node (lf 129204361715851) (lf 6862999530218191224862) (lf 129204361715851) (lf 129204361715851)) (node (lf 1777865) (lf 1125976880844120076) (lf 1777865) (lf 1777865)) (node (lf 1925349) (lf 8781388846397831544844) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431691) (lf 3539327) (lf 9224137738959569895460) (lf 113809185431691)) (node (lf 7583703085) (lf 9150666016837537234984) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 93461307203606) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 1044913185855029262) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 9372026932528314974224) (lf 9224317886243199926314) (lf 50031738724379)) (node (lf 12416524441) (lf 9372026952319524274228) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 765703206922960934) (lf 1761367) (lf 1761367)) (node (lf 65978684325942) (lf 9076897040647423164430) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 270353) (lf 6862963500321660567580) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 9298140911126400680014) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 1157555961688080488) (lf 8389369947) (lf 8389369947)) (node (lf 69827243663455) (lf 765696601867108374) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 10403029131) (lf 3457353) (lf 9224119719063502241818) (lf 10403029131)) (node (lf 103915460059301) (lf 9297996769550045495326) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314800843) (lf 765690004797399054) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500509225) (lf 9002776796880513089548) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090458612408334) (lf 6420169578360718196752) (lf 9224317882944665042980) (lf 10035389090458612408334)) (node (lf 1491124) (lf 8043735273822407524396) (lf 1491124) (lf 1491124)) (node (lf 16174948557) (lf 141303753916438) (lf 16174948557) (lf 16174948557)) (node (lf 140203773255855) (lf 7231862345302922264590) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120409073868939) (lf 9371648634557661675544) (lf 9224416979728653418564) (lf 120409073868939)) (node (lf 138001394393259) (lf 9372080996614564446262) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901657) (lf 1157559255793827878) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077785) (lf 6125012668180596998164) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 810742502202318980) (lf 7822239228152575868956) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564849) (lf 9372062998708729348180) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 6272532573176966791180) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 1098968476816801814) (lf 1056893) (lf 1056893)))) (node (node (node (lf 86321394720907) (lf 3375457) (lf 8560199061995336056858) (lf 86321394720907)) (node (lf 25841409253391) (lf 9371927861033094037534) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432139) (lf 1098956382188871694) (lf 14027432139) (lf 14027432139)) (node (lf 1958123) (lf 9002956940865608237068) (lf 1958123) (lf 1958123))) (node (node (lf 46182978256917) (lf 7895918111459421437968) (lf 9076680881059448520742) (lf 46182978256917)) (node (lf 12148056213) (lf 8855337970971087274030) (lf 12148056213) (lf 12148056213)) (node (lf 14631485651) (lf 945840592800858138) (lf 14631485651) (lf 14631485651)) (node (lf 16175145169) (lf 9224119712466432475150) (lf 16175145169) (lf 16175145169))) (node (node (lf 103914386186381) (lf 6862972505321892069400) (lf 9224444009022999085138) (lf 103914386186381)) (node (lf 4094074909) (lf 9150566947541339553850) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 1098971775351734305) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243499579) (lf 7231871355800711905300) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57727112241189) (lf 7896161312436369653788) (lf 57727112241189) (lf 57727112241189)) (node (lf 46184589230149) (lf 88521021857818) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967038111) (lf 8559955859918876213260) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 1071950177184858134) (lf 3457297) (lf 3457297)))) (node (node (node (lf 6346382602072256233604) (lf 3473785) (lf 9224470999834437779482) (lf 6346382602072256233604)) (node (lf 105015105904783) (lf 7379535391378320605224) (lf 105015105904783) (lf 105015105904783)) (node (lf 61029271330891) (lf 765700457271476244) (lf 61029271330891) (lf 61029271330891)) (node (lf 16980517093) (lf 6272559595874242691086) (lf 16980517093) (lf 16980517093))) (node (node (lf 3691192343) (lf 7822230214356251344912) (lf 9224480013630762303526) (lf 3691192343)) (node (lf 1107989974287311014) (lf 9371909855430677545006) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206611) (lf 1157516374705487908) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461525) (lf 8560199055398266290190) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 52231030431771) (lf 6420178592157042720796) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 9372026963314640552008) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 945866983227408458) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732084797) (lf 9076680871163843870740) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416524453) (lf 6862963501421172195358) (lf 12416524453) (lf 12416524453)) (node (lf 14362984648) (lf 747686058225090572) (lf 14362984648) (lf 14362984648)) (node (lf 106390194915959185433296928) (lf 1125976880844029964) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473695) (lf 1126010965704917014) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1220741) (lf 3506473) (lf 1126015363751493654) (lf 1220741)) (node (lf 32438747504683) (lf 9371720695450234617886) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745221) (lf 882782497342234636) (lf 57730333745221) (lf 57730333745221)) (node (lf 1826977) (lf 7748326142271943819276) (lf 1826977) (lf 1826977))) (node (node (lf 7527046286980976582788) (lf 3416479) (lf 7748380198661611896868) (lf 7527046286980976582788)) (node (lf 7010555477762724118670) (lf 9371783751342576058408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407095822) (lf 1157540562887917588) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16174915757) (lf 8781316789903305113614) (lf 16174915757) (lf 16174915757))) (node (node (lf 1253401) (lf 9297996761853464100880) (lf 9076680883258471776298) (lf 1253401)) (node (lf 8120639541) (lf 9298239972726016966702) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 909817295487451172) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982748852) (lf 8560235084195285319694) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 86441664369572614550765582) (lf 7526983236581629083676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 9371873843126332932172) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855771) (lf 1098989367538040865) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025498824769596) (lf 9002920916466635718676) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13490266245) (lf 3473723) (lf 8781388854094412939290) (lf 13490266245)) (node (lf 1053944579064422538) (lf 9371756724247253647390) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1663051) (lf 88520215674894) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 7231871351402665394188) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955787) (lf 6420151563962208682000) (lf 9076680879959936892964) (lf 113810124955787)) (node (lf 11879702697) (lf 9372080988917983051816) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 141300398063638) (lf 5436448841) (lf 5436448841)) (node (lf 69276749652046) (lf 6051225688587089690638) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 49481915793435) (lf 6420169582758764707864) (lf 8560199085085080240196) (lf 49481915793435)) (node (lf 67624059232283) (lf 9371846809433940754486) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577667287) (lf 1157532867514368038) (lf 16577667287) (lf 16577667287)) (node (lf 140204310192311) (lf 747678904554274836) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351717) (lf 6862972507520915324956) (lf 1351717) (lf 1351717)) (node (lf 516129) (lf 9372062995410194464846) (lf 516129) (lf 516129)) (node (lf 8389369933) (lf 1157560360137310318) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 1071941381091704854) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13624270987) (lf 3490125) (lf 9002776804577094483994) (lf 13624270987)) (node (lf 97318390243469) (lf 9371864810638310735902) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398212746) (lf 1157532865903755278) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132506789388457) (lf 8560172032700990390284) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456909) (lf 7895909104260166680592) (lf 7453250308979743342630) (lf 11879456909)) (node (lf 64325524299813) (lf 7822230230848925761582) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 747686059164614682) (lf 1728595) (lf 1728595)) (node (lf 1144045712696787118) (lf 9002749776382260445198) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 981886983952621706) (lf 6862900447727854010392) (lf 9076743951245441122378) (lf 981886983952621706)) (node (lf 12550758555) (lf 9371846811632964010042) (lf 12550758555) (lf 12550758555)) (node (lf 14564368585) (lf 882798990016725025) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554793) (lf 9224065672569438814228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368103) (lf 7600896313666168111132) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 9298239996915272777818) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 8781289767206029213708) (lf 6376087583) (lf 6376087583)) (node (lf 2105593) (lf 909818389160312854) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112711552835723) (lf 3514795) (lf 8560235090792355086362) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 8043555127638289121320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832738507) (lf 1125977980355747854) (lf 14832738507) (lf 14832738507)) (node (lf 16040943819) (lf 9076842996352382992396) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 9371702673355143708688) (lf 9002920926362240368678) (lf 99516339626117)) (node (lf 134702322458773) (lf 8043708253324154880046) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 1157555956453589018) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 9002776797980024717326) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 121508719730837) (lf 9371783742546483036184) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685107381) (lf 9372026955618059157562) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 1125993373518610465) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204713140443) (lf 9224119715764967358484) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10920940896786848227364) (lf 9298140883638609985564) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 125907840344261) (lf 137449759055994) (lf 125907840344261) (lf 125907840344261)) (node (lf 778329) (lf 693631310174011404) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 945863679390810134) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 11074117765) (lf 3440941) (lf 1126027458379579414) (lf 11074117765)) (node (lf 3892690987) (lf 7600842271570151194654) (lf 3892690987) (lf 3892690987)) (node (lf 14027399365) (lf 945844441829752844) (lf 14027399365) (lf 14027399365)) (node (lf 1810593) (lf 9076491715581447454732) (lf 1810593) (lf 1810593))) (node (node (lf 43432789811215) (lf 3539325) (lf 9224119724561060380708) (lf 43432789811215)) (node (lf 8781505959783715618958) (lf 8043735271623384268840) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972619) (lf 1125988427461771284) (lf 14966972619) (lf 14966972619)) (node (lf 16980222125) (lf 693632409685639182) (lf 16980222125) (lf 16980222125))) (node (node (lf 10330573028833030774806) (lf 9371864802941729341456) (lf 9002920928561263624234) (lf 10330573028833030774806)) (node (lf 12416639157) (lf 9372080992216517935150) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 1157552658589745188) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 9224317870850037137422) (lf 2023543) (lf 2023543))) (node (node (lf 999903581619609754) (lf 8043492070646436053020) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819325103) (lf 9371927886321861476428) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 1157562556744679498) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549853) (lf 8781596016378737475604) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13490266265) (lf 3440961) (lf 7231871359099246788634) (lf 13490266265)) (node (lf 24741897609229) (lf 7527109338470707314718) (lf 24741897609229) (lf 24741897609229)) (node (lf 6040420427) (lf 738668406630522894) (lf 6040420427) (lf 6040420427)) (node (lf 16443547845) (lf 8781397853597086302220) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394321764490) (lf 7600743184681767469072) (lf 8781559996377811468324) (lf 927828394321764490)) (node (lf 11879686289) (lf 9371729710346070769708) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 115459526115350) (lf 5436416017) (lf 5436416017)) (node (lf 132507192090831) (lf 7748326143371455447054) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120407194837147) (lf 7526974227183351070744) (lf 8560235113882099269700) (lf 120407194837147)) (node (lf 67623924883483) (lf 9150512902146787754038) (lf 67623924883483) (lf 67623924883483)) (node (lf 1108007568621101266) (lf 945847192018108454) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144050661371592886) (lf 945837291111366676) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 3490021413) (lf 8043564128240474112028) (lf 3490021413) (lf 3490021413)) (node (lf 466993) (lf 8855419056655101018196) (lf 466993) (lf 466993)) (node (lf 14832853197) (lf 1157562559563251828) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106334) (lf 747687700647411734) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7453250302387237781643) (lf 3490127) (lf 7748515301152875118618) (lf 7453250302387237781643)) (node (lf 12684992677) (lf 7896161313535881281566) (lf 12684992677) (lf 12684992677)) (node (lf 42336231399437) (lf 945844441963970574) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 7748542315054057996300) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1220629) (lf 6346391609265000529936) (lf 9076563787469136674854) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 9371765740242601426990) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6040485971) (lf 1157518573057687578) (lf 6040485971) (lf 6040485971)) (node (lf 13577380161132323209296) (lf 7231871352502177021966) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 51129237069845) (lf 7822131139562495524888) (lf 9224416983027188301898) (lf 51129237069845)) (node (lf 9224227824150619963546) (lf 8043708259921224646714) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 909820594022334506) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 7453223277486374420500) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3691372583) (lf 9150422815860589019164) (lf 3691372583) (lf 3691372583)) (node (lf 2105529) (lf 9372081016405773746266) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 666609712141336588) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 1098969576328445974) (lf 3482023) (lf 3482023)))) (node (node (node (lf 95118293082253) (lf 3457393) (lf 9224317877447106904090) (lf 95118293082253)) (node (lf 131403519221931) (lf 7895990182247599030312) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027432077) (lf 141297176461332) (lf 14027432077) (lf 14027432077)) (node (lf 15772246187) (lf 9076897039547911536652) (lf 15772246187) (lf 15772246187))) (node (node (lf 954848893111279748) (lf 9371720687753653223440) (lf 8781596026274342125606) (lf 954848893111279748)) (node (lf 11437260579666835849238) (lf 9371873826633658515502) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 51132995510293) (lf 1157560354500165658) (lf 51132995510293) (lf 51132995510293)) (node (lf 68177774944308) (lf 7748515294555805351950) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 8117414157133615939724) (lf 7896161310237346398232) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058221) (lf 9150503904843137646664) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 1157536168062566468) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052860663447738) (lf 8560054943508725055508) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 128104447402149) (lf 9372080982320913285148) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747289221) (lf 725160913262510092) (lf 117111747289221) (lf 117111747289221)) (node (lf 761937) (lf 882782497342144524) (lf 761937) (lf 761937)) (node (lf 3391773) (lf 1107993268392067094) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 13221798021) (lf 3359023) (lf 1126034055449444374) (lf 13221798021)) (node (lf 129205167038635) (lf 9150368773764572102686) (lf 129205167038635) (lf 129205167038635)) (node (lf 15638077641) (lf 1098966829160628236) (lf 15638077641) (lf 15638077641)) (node (lf 2105553) (lf 7231862344203410636812) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3441023) (lf 8781415881189735350308) (lf 43433863667727)) (node (lf 7583703087) (lf 8855419032465845207080) (lf 7583703087) (lf 7583703087)) (node (lf 16040845519) (lf 90170758299670) (lf 16040845519) (lf 16040845519)) (node (lf 1135039063197843628) (lf 882783596853772302) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 1269787) (lf 8043735258429244735504) (lf 8781596028473365381162) (lf 1269787)) (node (lf 12416622761) (lf 9371864822732938641460) (lf 12416622761) (lf 12416622761)) (node (lf 9002984002601856041108) (lf 1157560355171254308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975031351) (lf 9224416950041839468558) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270367) (lf 9371657643955939688476) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 9150548944137946316878) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1157559258746617938) (lf 1810525) (lf 1810525)) (node (lf 69827243729007) (lf 9224470996535902896148) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 109962438312068) (lf 3547567) (lf 8781397861293667696666) (lf 109962438312068)) (node (lf 11068316686594672459788) (lf 8043618172535514284062) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 113813212455051) (lf 747686058359308302) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 7453250294686092181516) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10035244966473436872716) (lf 9150269686876188377104) (lf 8781596025174830497828) (lf 10035244966473436872716)) (node (lf 16174686353) (lf 8043708252224643252268) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 141303216979990) (lf 16174948559) (lf 16174948559)) (node (lf 132507191861423) (lf 9076491716680959082510) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 102815008776331) (lf 8855139800492854706200) (lf 9224317900536851087428) (lf 102815008776331)) (node (lf 12685107355) (lf 9371927874227233570870) (lf 12685107355) (lf 12685107355)) (node (lf 5973385241) (lf 1071947981584711718) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393817) (lf 1107966880112623636) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 125906229469349) (lf 7822230220953321111580) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788214909369626001440) (lf 9298239993616737894484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 5682236762817187397644) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 945846087204503574) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 42334217707533) (lf 3539285) (lf 9076680874462378754074) (lf 42334217707533)) (node (lf 1433647) (lf 8855419026968287068190) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458444) (lf 1157552657113350158) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1117020815994978472) (lf 9224281840953506480140) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 46732801187861) (lf 7379409277394614468624) (lf 8560172046994641551398) (lf 46732801187861)) (node (lf 12685058213) (lf 9150422825756193669166) (lf 12685058213) (lf 12685058213)) (node (lf 119861130461395) (lf 1157536165243994138) (lf 119861130461395) (lf 119861130461395)) (node (lf 16175194345) (lf 8781397854696597929998) (lf 16175194345) (lf 16175194345))) (node (node (lf 85837127663781805736280076) (lf 9297870665461944008728) (lf 9224480033421971603530) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 7896161328929044070458) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 1157552658992398378) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979483) (lf 9076536755975767752724) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12215189671) (lf 8043699236229295472668) (lf 12215189671) (lf 12215189671)) (node (lf 9445588753034933305504) (lf 9372081032898448162936) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 7231790286609372577804) (lf 14967070879) (lf 14967070879)) (node (lf 3375377) (lf 909820588183601174) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112710479093893) (lf 3408249) (lf 9076870025646728658970) (lf 112710479093893)) (node (lf 105015105904807) (lf 9297942731852075089960) (lf 105015105904807) (lf 105015105904807)) (node (lf 8117504253868195217548) (lf 747686058761961492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980467917) (lf 5682263785514463297550) (lf 16980467917) (lf 16980467917))) (node (node (lf 2080579607) (lf 9150368766067990708240) (lf 9076870032243798425638) (lf 2080579607)) (node (lf 12819292327) (lf 9371900848231422787630) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400518164) (lf 1157562553523453978) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028053) (lf 9076680867865308987406) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52228882915351) (lf 9372080980121890029592) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091053) (lf 8855419050058031251528) (lf 16980091053) (lf 16980091053)) (node (lf 121510733373595) (lf 1157559257807093828) (lf 121510733373595) (lf 121510733373595)) (node (lf 1144052309766652090) (lf 7453367392674450538516) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 15637749927) (lf 7822176178857304195102) (lf 15637749927) (lf 15637749927)) (node (lf 1026937276696404100) (lf 738678858970333196) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 729121) (lf 1071933684510277644) (lf 729121) (lf 729121)) (node (lf 3359007) (lf 1071967769371164694) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 10268844165) (lf 3473717) (lf 7231862351899992031258) (lf 10268844165)) (node (lf 837765199746654346) (lf 7379508364282998194206) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1908937) (lf 1125988426924900364) (lf 1908937) (lf 1908937)) (node (lf 1917156) (lf 9002749775282748817420) (lf 1917156) (lf 1917156))) (node (node (lf 96217938927759) (lf 5756068777307456864272) (lf 7453367401470543560740) (lf 96217938927759)) (node (lf 3288670225) (lf 9298239969427482083368) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 93469293232150) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 1071934784021905422) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 50031738740763) (lf 9372080975723843518480) (lf 9224416965435002257450) (lf 50031738740763)) (node (lf 16711622825) (lf 9372062981116543303732) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254295) (lf 1157518573862993958) (lf 65426915254295) (lf 65426915254295)) (node (lf 69277219209270) (lf 9224470993237368012814) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 1319071) (lf 7822194192156302082076) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 9371927887421373104206) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 1157559260223012968) (lf 6241869853) (lf 6241869853)) (node (lf 69827243663423) (lf 882790193923571734) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 11476770955) (lf 3490121) (lf 7231889373497756303386) (lf 11476770955)) (node (lf 95119232770189) (lf 9371783745845017919518) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053962173398221003) (lf 765700456868823054) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 65978214719560) (lf 9076563773175485513740) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 10035389090458612408332) (lf 6862891436130552741904) (lf 9076870031144286797860) (lf 10035389090458612408332)) (node (lf 1523892) (lf 9371927868729675431980) (lf 1523892) (lf 1523892)) (node (lf 14027432081) (lf 137449758998550) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788374734) (lf 7453223274187839537166) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 837756402579759242) (lf 6198817661073102192664) (lf 9224471022924181962820) (lf 837756402579759242)) (node (lf 12819325099) (lf 8043681238323460374586) (lf 12819325099) (lf 12819325099)) (node (lf 14564384981) (lf 1157560355305472038) (lf 14564384981) (lf 14564384981)) (node (lf 66528306077753) (lf 6272586620770541846548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1026919682631073957) (lf 8043600157037493141532) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1564833) (lf 9372081013107238862932) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 7231763265011608305676) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 1107975676205760534) (lf 1056889) (lf 1056889)))) (node (node (node (lf 95117487743115) (lf 3408225) (lf 8781559990880253329434) (lf 95117487743115)) (node (lf 61026049810471) (lf 9298239963929923944478) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 1098966829294845966) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056427) (lf 9076743917160580661260) (lf 2056427) (lf 2056427))) (node (node (lf 99516339658901) (lf 8043492064049366286352) (lf 9224254833649393369126) (lf 99516339658901)) (node (lf 16443154597) (lf 9150485876150976970798) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 1157540563290570778) (lf 1744981) (lf 1744981)) (node (lf 16174948529) (lf 7453250295785603809294) (lf 16174948529) (lf 16174948529))) (node (node (lf 121506572230797) (lf 7600842268271616311320) (lf 9224471030620763357266) (lf 121506572230797)) (node (lf 8389107765) (lf 9298140900131284402234) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 1098971778372239402) (lf 67626341195803) (lf 67626341195803)) (node (lf 69277555056730) (lf 7453232284685629177876) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 57727649128485) (lf 8043735265026314502172) (lf 57727649128485) (lf 57727649128485)) (node (lf 5100863557) (lf 141302814277665) (lf 5100863557) (lf 5100863557)) (node (lf 17114587343) (lf 8781316788803793485836) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 1098971775351734294) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7526974222789667537028) (lf 3506553) (lf 9224480007033692536858) (lf 7526974222789667537028)) (node (lf 131404458746027) (lf 8043618178033072422952) (lf 131404458746027) (lf 131404458746027)) (node (lf 52232104534031) (lf 1157518572655034388) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175112397) (lf 7231790287708884205582) (lf 16175112397) (lf 16175112397))) (node (node (lf 5838675991) (lf 9371756716550672252944) (lf 7453367404769078444074) (lf 5838675991)) (node (lf 3825655861) (lf 8855419035764380090414) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785941) (lf 1157518573728776228) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664461493) (lf 8781559984283183562766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 34636696838159) (lf 6641539521041959993372) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341791) (lf 9298276015816687157320) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356811) (lf 1157540566511796298) (lf 138003676356811) (lf 138003676356811)) (node (lf 14020102025499227619420) (lf 9224254823753788719124) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15637749925) (lf 7379472335485979164702) (lf 15637749925) (lf 15637749925)) (node (lf 1687752) (lf 747674512614801420) (lf 1687752) (lf 1687752)) (node (lf 1827037) (lf 6051225687487578062860) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 1044950569250865174) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p37322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ccc8c782c1069e48345958d9d23fe2b3a595c7c30f8a2cf43e38b3b06c61b9459986e3244a2c94330861d0f922ce430b86390c6e29ec5958b26991b323439a8c88a41b198430e87c90f8e1f1430b86530ca22cae0d891e70d350d8e595881d22f60d8a595c81d22f64832592c81d0c3a1f0c3e38b3b0f8a2cf458887070dce4894906481d8c3a1f0c3e38b3b0f8a2cf43dc80cf164a069c009920f16220714373835f060e19ec1678b2b103a169c3e688890f0d483e16e8b25819e1f0c3e38b3b0f8a2cf43dc920f164a2c44373835f060e487433d8b2b0b4e1e1c915c8890f9a2074166521d8f861f1c59d87c5167a483c5928b110dce1874383800d0cc61f2459c869b243a1124239921f9b3e18dc90f520f8cc2198c30e87c90f8e1f1430b860d07a60f2412a869b08ee483c2878704a41f198c915920e964b198432e86630c3a1f1c3e2800d164a1c149158da522e62b3a592c00d0cbe198433187c50f862cf4306860507920f0407489c123d60d3c2c88b25166e48be08e922d8eb633da915c0cf0cbe198c3e187c716761f1459e83c907821b943738b331622039407482c112c227041a7819b061a14f42d58365022e48a60aa92278fde1f2c3f18110a44b0d8c006861d04a22ac616e81c486c7187402887c30f8e2cec3e48b390f8a2cf43dc86130c1a488c0d3825115621a6c14e8363046e11cc408851b0f9e2ccc44586e50b461e1a911c3cf07920ba415e522180c601d4001521da4361f143e486930cbe487290fc3df1aed48761e483c1058247ac1a7521b8f861f1c59d87c5167a1f2430b860d07a60f2412a86930d361984328847707ca1c1459986e5241d2cc63e487c50c2e183431680170d261a6c3308476959f1f0c3e48b390c2e18141e983c10d3a0a3424e8acf0d462cc2906c7c3079218341ea817113823064645814b241a33aa908c007000548363e1860d07aa0f3c1e4921102e22704906800300120ba49079219868e0aea907cd6118321f0c1e983c9241e3452906cc190f86185c1ea83d3079248340248043019a075c48081ed00a609545585211822e1f0c3e28b3d17c21ee406792111382485e2d58365242b0554909c7f30fa222343c35211800e1f143e18b3d07a60f040018131241a01240218133164a2cdc0ec875b051a36bc3328772a41f09541178ab0a41b34f43e183d3078201240218d6118c20a1c12e8acea4170d2c160517b8c6245ea904c043028d481e3e487c50cba1a42902c34b027d480e227842ea4031f143e1876d0b0e459a8ffc043000547f616481aea3f708a410551f98f921f143318690a3ef1f0c2ef861aa3eb16cc099816ea3e7192c3a949a3a3e60d641aa89a2a3e726741b189d0a3e347740ac51ef878218140c841318262000a8f4c1a10b6647a28f6c1a106d60e341eb51eb807a000a8f4c5d30c35479e1f285b508ed479633486c0a3c720b41db482b90560eda8f0c7d310d1477e3e68878a3bb17f43f7888710bd476e443880ca3b306842de807b02dd2146443885090cb1f4443285fca3af0d8c2d3823708b2204c423c867108d20ae4158891912622428ead0bd0ac642d2682c8871035340e6828d0307ad474e31283f6a3a30d0c17b82c0a39f193c3a951cd92ae1b9c4aa4bf98cbe1a525fbcbf917ee0f5a8e5c2ad06de06c412a4d199a32346c1eb51c990f620728e3c66d0c3d4716310861e98f30dbc15683d68317067c0c54c7798ee31e41eb51c39a3a347c1eb4c7f85ba03b263ecc7d18fe0f5a8e0c19f0722062a8dcc365237146fe3378446a37b19b48de4825912620928dec349044d46ee332861e8f531eec3d451b98f7a16ac1db8159105a46de44387eea36b1f0436991b3876e21bc4388830a3631f243e287c317521a845d14a8184be09946204a7d8f921f1c5418a7d0c6e2a028d7c7c70c261834371851b09e22dd25b7c44f16dd46b623c8430a2cf459c33287c50f861dbc1a481c70f920f4c1e086bf0d82126c14351ab8016000a8d2c013000545ae3e487c30d7d459e3e287c30cbe1db432f87c50f86154c8b591a5234e1dbc1a491671b2635d431491a11b49459e0e38323235635548b3820ea3570c8c314855322da133c6b084e51a9546a63e387c5035a133c16184df0e11469e32f861ea34b1834302916b0b1a197c3159194a34718ac30f51958f921f148ca51a189ca133a8ccc7c90f8a46628cfc0eb000546760a58126a3371474268519984821a4a8cbc4130ca146562318690a32707740d64cb1803a32c28b5c65f0f8a1f0c2c1876f069245aa8c8c0d51915463e309860d0026005c28d518d829603728c5c7c70f8a14143825189807602c28c3c449085d461638b8b0ca3071c545d3517b8f8e1f1416f8706a2d70c8c30f916b22f5460668281dd1ae545f60089172a2d7071c1e083d3051218a4316862122ee45f48b6916aa2ff34540ee8d9ea2fb0f3c1e981c7040645f48b68d64a2fb2a748be916d1ac145f639a916d1aad2a763e487c70f862a9454e86a114e945ee30f85530f921f146c2862d0c4234446ce81dd035610bc11484490d2d45e601d80c1016145de3e387c30a561ca28bac00522e700ec0015171996e097c650516f8f921f0c13d86c0a2db097c107516b9aae077467f51699aae097c6ce51679b26097c6995165895a0a8431d86d2a2c70f4c1e781d30405) (ReplayFast.packedGroup 6 0xf4c1e4869712da06ec31491f913b345ec12a41bb92da1f143e486970f861f1c5c98b951722184c30683d3079227643728b8b037609548fc86210c56144452387350c6e45dc1ee8d78948f0f8c6b941bb8f861f1c5c987c5172a1b945c58a4712da1f2434b8b910f720f4c1e081a7036209040dd8a8d0d22481c18582a10c72197c9068d5717be36746d1877d03ce200c3e6882f10da0edc36a8261094612c45718b87121e028c14649d9948e25b43e287c90d2e1f0c3e38b93172227640d881bb151a18e43298d9e948f25b453187c50f921a5c3e187c717262e545c88b17144e1b9c4ec82410c5a481c0e181ed1b4a35843e183d307820a2469e825f15c527663e287c90d2e0f4c1e4825523f21884315921e92db298c3e287c90d2e1f0c3e38b93172a2e443dc860d07aa0f240288251048a489c9238a47162e0d7c1838a271ac2367c5f086370c722dc4546802d005e243c4b682a3096214f405f87d90fb61f743e587cd0f9e22143f288310f0e1e0408883b70b56033c19589d902da04c45a64a4780a21f143e4869704a2489c12287c317221ee430b860507a60f0452386290d22481c32f866124862764037890f033a0a8c25880bf22ea1f7c146849d0fa22b8c5c388730d461b42523c0510f8a1f2434b8251244e491c53187c30f8e2e4c5ca8b9107aa0f3c1e48d9f17c20ba431b8639019e2dc4546802d005e000c487896d007a00ec03182a3061a47bc6758c6113b246e40bc8a46a44f1f1c3e18b930f8a2e541e783c90dc61b9c3728b1717160ba406780e901ca27644b681990b560d940ac853d061a489a925c7ef110e1f8a923c7c50f921a5c12280510f862e443dc86170c0a0f4c1e086350c421a44903865f0cc2490c4ec806f121e067415184b10daa21cc3e887df01760224146849d15c602445c352438f861f145ca87b90c1a18141e483c1033216ac1b28787111a1f443f98157022e0d3c2c88b4d023a2e3a91ec7cf10dd2cc602f8002963f2d343ad8b8e94c71f143e48697000a298a34dc00f05d11a5e34d861d0d2d298e00487c70f862e4c3e28b950f922e441e983c904aa47e4310862914c62c5c3738d9f0c6e18e45b880271519298e1e783c9000e0ba2503c7c90f8e194c017865091c71f243e38d9f1a2a196e0ff8658820f0d8c07c923d019e0c043e487c70f8a1f0c3dc860d07aa0f2432d86e3020e29945308a630c6e483c3a2899710f205c43e6886d0daa0a741518a0700de238a083c65b080a041c4738a270e0645ec30283c107aa064c3e487c707a60f3c32883ff015602840ec82030071294e3e387c30e55289e3e387c511ff18a438348e78f8e1f1431487048cb70d8c07c923d019e18141ea83c111fe196c47381928cb7101406787c90f8e1f143e183cf079229945308a6314a618dc37280d51b3e289c310865b03fe0ba2473c3c10c0a0f540c78043019e0f3c1e488e705d2000c00781b91661239e1b180cf01f248f447f83c10c0a0f540c792430f8e1f0c4738bbd01aa2c7a473c405019e1ee431b924711ce1b54924c86d0f9a20ec20552478f921f1c6cf92458c421942921c043019e1f243e1860d07aa0f3c1e48bb901aa034c58e89ed05d205c4920c00f000548f63e487c30c0a0f541e084ad095e1284530891d174a02840c948ff8c26183428d87c90f86185c30283d507a60f0492088ff0326298414e82a3140e238c066805f14f7001400148ff8c26183428d87c90f8623fc53082970546286c471809b235523fe309860d247a146a473c7c50f860a5c14e82a10546239c373891f013e2c3a473c7c3079e0f24921809f11fe23bc53d88e6a4871f0c1e783c915922abc53d8a78a4830f6430283d50782490491e8192a4831f243e387c30f7229845318637081a1b5491fc83b10f621b291ec60507aa0f040c7923b808646aa91cc3d3079e080c91bc009000548d601f8002a4670f64918c0cf0a352cee3e988089667184c1ea83cf02292c463e487c70c46194253dc1b105d12706006800292c3010400149018096000a1b1c7c30f8e2cec3e28b3d0f921ee430b86130c1a0f241e08363120229ec31586210c521cac5ef8da11b3e1ce437286e70e6e2ccc588851b01d603a406780e513820b044b085ab06ca04443f187cb0fde22140ac81550f0a014408b8755069e000c10a804d08ee1a5a912c5671afd488e0cd8110a43b0a8c25886d4a4370d7c3c3520f86ca16ac3a28787167321dc593c887110929ee1b1861e92030d8c40e87c30f922ce43e38b3b0c6e2c9c31c8a7b0c6a0d8c3dc83d3079e0f241e082c1057a483c316820305d200b4013802f03b2033c480800312c2067415184b104320c3429e81110fca1f343ed886d017a1b44044869d0519483e3e487c50d261a440138003042a019c8e54acf90f622223f5c7d30fd52076314861e86c71f0c3e38b3b0f922ce41e983cf0782198c32e8363103a2b3c31a863914f6080c0ec8b2ba2ea0a32567c81d0c3a1f1c331865f0cc219743e48acf0ca619441e483c105820d3c01e8b25804e000a567cd9d22ea2b3a40ec61d0f8e1f14331865f103a0d8c91187050cc21f0c59d87c91672185c306860507a60f2412a921b0d3611dc8f38501164e162c31b8b371b4636042b08d9086c71f0c3e3865f0cc219743318b3b0f8a2cf41e483c1164a0d8c37186e5244a)) (q (ReplayFast.packedGroup 6 0x185c1ea83d3079e0f245c8869722de1e1c12a8b1d0dca0ba45dc80cf01d6486c02a891d046203320dbc0b90f9622143e287c30f922f541b285ab0f8e2f4c3dc86130c1a06dc8b78787163a1b8c3728bb905ba105428d481b96ce1644664480d809a000a118c045000506de3e187c9103608c40db8b1d01a225d41ea83cf019e184c08a42318f921f0c3e38bd31516196465a41b7834e02e43e58885101a1f0c3e481b7036207b40ff8ac10462309491c42318f8a1f0c3e48bd506ca017c30b83d507a6033448e8053053630041188bed040a462a612c7c50f861f245ea83650b561ee4306860507920f040228043008e1a4c3c2865f0b220d3c933481b834e02e43e5881b0f8a1f0c3e48bd506ca1f1c5e98c25163a0b746374b8b8f921f0c05a805317162b02612c6e7060e0b3a5c5c009036200d214cc7c517aa0d942d587b90f0d02e63e187c903321f1c5e987e3017225d429e830d021d02e63e187c901722c7430983d5079e045418182e11975060e109800281731f0c3e387c917a61f8c05c89750c260f541e781150f8a1f0c3e48bd50f8e2f4c3739191197502e618381990a7a0344086405f8f8a1f0c3e48bd50f8e2f4c028805f12ea066c29e830d03062c7414c80b924d92d363b8816c8173001405c80028ee300148f540b98f8a1f2405c42998f921f0c02f897524de29843e28183163a0014001803b007a0a640a480d101da31cc0b98c24830700143e187c924de298464d87c717a6017c4ba830d0a7a01443e28bd50c26183430283d5079249dc93d8003007a05b44f685ab06ca490c0698bb9030603ec07c8bc106c614bc26982b917921dc45b3811b2459060e3e187c9079249dc30683d5000a2d34001803d02da27b402086e324de2984028818306c60ae4649811916cd2d360028b4d00061f0c3e4926f14c200ec01e8c6119d605cc65d4b4d993649ec93b8b4d000a1f0c3e4926f14c2017c4ba87c517aa1f1c5e986130c1a0f541e486e517721454001803d02da27b4677811902362d9c5e482b909a60d8c5c58bc099df338c39a8cee991b3234645527b8f8e1f0c17d872aa4ef00143e187c70f922f4c02f8975061a14f40cd80510f8a2f540679277000604443f187e50f961f343f787db243627b4031805d00ca2b0448e81bb053612ac05f4b4d8c422d3464d52798fce20164388804a487066c92152778f8a1f0c3e48bd50b56168c4f680e9177149d63e387c50a021c12939c3b7021e20bc938c87b0fc92e1e3e287c30f922f543e38bd30c2618341e783c9170d49be9068a7aa4db27b42d580d12436492c086526b905e0eda906c3d50076483264dcc9b24d629ea5c3c51b05d22ee45c38b1ca4d71f143e187c917aa183430283c9078200fc01d803d008230ec8b3834f0b2231ac933cb6719931d6c5e44c9b99361f0c3e4860507aa0f04044819314c205cc53d803f007a333c8c58cc89937326c933801b185149a63128650a4cf499c3e187c70f922f4c02f8975061a14f40cd805107a60f3c04480050182043c48e803100661f9420f87cd04061f6c11f80b705362b028f2c7c90f864792933cc9b0f921f0c650918b1852499c584917109361b12933cc9b1942462c61487c30f920f4c1e0828924cb126c92d518b8f921f0c1e983c1011209741438b089073066c08880bf105b1f9443d87da90432ee40748b1c8fef18a48c543038f8a1f0c3e48bd50f8e2f4c37286e71772039458e42ef84c634e20c1c7c50f861f245ea83650b5606643dc860d0c0a0e0c17781570fda1fcc3ea87d10fee22340c187830b8e1d542c88bc885df0e0c3e187c70f922f4c18187c517aa0d942d587b90c1a181408d8bc90b221d548b3878305de220c449882080bf001400183d5079e184c08a80cf0f8a1f0c3e48605078200ec0c98a6100be0a664f680b980ca018c34b405f832e00ec01f80510f8a1f0c3e48bd50f8e2f4c3dc83d3078216ac1b2921b0fde1f2c400882d00be2b0405c8aa106160a641db838707060dfc584836316ce0a1c0e382b903c606a458e40b98f861f24017802916fa247414d926480bf1f143e187c917aa16ac0cb805124361fcc3e8888d0fde1f2c41c87d906ca00f401d803f0f8e2f4c3dc83d30782017c033891d037612ac05f80b9052a0a7c5848aa1050e00bc0e98b7d0a72102c8f8878702f61cd45298ceea4cb12bc0cc87d9017d47760cc811b0b8e47740ab44378f921f0c30b860d07aa0f4c1e484770872011c0258437179203340b791ef174a24744f68a61011e046c616526390ce1fa2930c2970da945a68b48d34a4bf011c001525d8f921f0c14286c0a4b7197435f521b86ca05628b7c6e724352a2e3e487c3151618dc8b74a8b8f921f0c5458b7ca48b1f243e39244a4b317f40c29253a4a6217292bc5fd24ab1f9443d88608f9f1f3c3ee525391261fda928c13900052b3e5678852a49f1974360524d8c56491e00a83f8a48704449258158a44f07b45f0521f893a100a906c03d23dd46461708a26a2df18f45504be18c62070a545c63915152e4e3e387c50f862f5c38a8bc297231f243e283d307921a5c31491f904a92e2e07c871519792e1e373919096e310941fa4b4d8f921f1c0fb86528fa71f4c3f04b1782e6315a546c7c70f8a1c1a531c53d0221291e334916e92db189c3e487c703de194a0ddc7c90f8a) (q (ReplayFast.packedGroup 6 0x1f1431488e723ce0fb4071869287db185c302865d060712741ff40e38c5202e633d861e80bf1f243e1860d07aa0f2402f80b913da05c48c880e28273105401940e38792017c30683d50f861f2405c89ed02e2001c071816f0f8a2f54001813123ea2d9c5e4875b1b5e03ae32f877281c70f2402f860d07aa1f0c3e480b913da05c43e28bd50f8e2f4c37286e7104102e607187c50f861f245ea83650b56017c3e38bd30f72185c309860d0c0a0fb45dc80eb12ea14f418680b90dc604e40dd91e708ee14043c388850f9621dc3a0870f053314bc200413980be112405c8107a2f62e4205cc7c50f861f245ea85ab06ca0fb45dc830301d625d43e38bd30a7a0c343f180d1163a033c309860d079e0f2428d82e9001618cc21b87c50f861f245ea85ab06ca0fb45dc830301d625d43e38bd30a7a0c343f180cf0c2618340688b1d079e0f2428d800b05d2066409c81570172017c30b83d507a60f945be8b8b020e247415c80cd16ce000c01b8043008a026c0d88ccf1612081c56041398f861f241f68bb901d625d43e28bd50b560d9418187c717a614f418687e301a22c7406780e301721ee4309860d0c0a1fcc3e8888d05321b8c28a851b0f9a06ec1f28b7d020e1e1415c875516ce1d6c5e4859109a62f0407d8a61027246aa3e6c7c50f861f245ea85ab06ca0fb45dc830301d625d43e38bd30a7a0c343f180cf0c26183414c86e301a22c741e783c905d2146c319856b8016112421bc41507e90a663f987d1111a1f0c3e4829881d70c0c3e287c30f922f541b285ab03321ee430983d501d50c0e071805f0f921f0c30b86130c1a18141ea83cf0782045c0c78a610232046c5b38bc90b1a10dc4ba811506061fdc2818c191aee362423b844f03750fb607187c50f861f245ea83650b561f1c5e987b90c26183430283d5079e0f0437285350ad6045c0c78a6102362f242c8858d0eaa131c3c188890f9a214c27a80cf01a60fb22b5c7c30f8e1f245e987c517aa1b941b285ab03321ee430983d5079e1fbc4ba8115019e4852071c7c50f861f245ea83650b561f1c5e9861307aa0f3c07181170ad62ee43f789750fda04523f7c53503320c3406992288fdb038c3eac04b242115ae07187c90f8615ac5e485850096045c3e28bd506ca16ac0cc87b90c2618348d585130a22033c37192148ad71f0c3e4860507aa0f042b585c30b8e2e945308493032515ae2a980e3009605240a2855301c6012c08b805f0f921f0c3e286130c1a0f541e983cf07920d1c2b581150fde25d406880d3163a2ee4330844508c6146c381917b04aa1a4a2b5c55301c6045c21387c50f861f245ea83650b56066406781550fda1fcc3ea87d110b222342b584c701c6012c3e287c30f922f541b285ab0f8e2f4c3dc86130c1a19843c384450dc61b94231851117711fbe3e487c30c260f541e781150fde25d21f6c11512e9038e05c87c90f8a1f0c30283d50782063c53080e31792046c1f6897501f20d8c3f780d1163a206c67b866b05721dca40dc7c50f861f245ea875b05722d9a3f7c7c30f8e1f245e9830d0a7a1f145ea83650b561f8e0cc922887db1f0c3e483c10c0a0f540c78a6102361f145ea83650b5606643dc861301d70f3c1f640e38f8a1f0c3e48bd506ca16ac0cc87b90c260f541e780e301d625d41f6c115019e0c0c90a40eb81c61f0c3e483c10c0a02e41ea818f14c21f145ea87c717a6183407d8bc107da03ac5dc84d30b1e19ac3b740eb8f8e1f1426f80ea87db1f0c3e487c717a6038c3e28bd5086e2ee4075c6e501a633ac63982e10e11038e3e187c90782181405c83d5031e29841e4817702322d9c0718bb90fc625d406983ed0eaa0d3c02680eb00051f8e3e487c301c62ee41e0860501720f540c78a6102322d9c0bb8613079e0f2408a8007019e000c1f6804d0eaa0d3a071c7c30f920f0430283d5031e298408c8b670c260f3c21b8975022a1f0c3e483c10c0a02e41ea818f14c204645b3843712ea05cc18180e30006011c8c88c60886f1f0c3e483c10c0a02e41ea818f14c21f145ea87c717a61ee4309860d0a7a0c3407d80f917820d8c269852f0b1e1c3c3aa84370dce0ae458e443786ca16ac3c18b390e810fb63e287c30f922f541b285ab03321f1c5e987b90dca14d43c18885111222343e587cd0fa21f8c42f88530fe617f427b921b08a206ec2198ba5094a128448e8b7d005a00ac550897506160442075c7c30f920f0430280b907aa063c530811916ce1f143e38613079e00240758007022a25d400580f9170e0d8c15c870881d71f0c3e483c10c0a0f540c78a610f8e1f14309860d07da038c075801512ea03ec5e084d311fe14421f6c7c30f920f0430283d5031e2984309860d079e04544ba80fb1782134c1a4858e836f1f243e2869681731f143e187c917aa0d942d5819900be1f1c5e987b907a60f3c1e480b90f961fbc44281b722de1e1c3c28b1d0dc61b941748bb9019e03ac0aa811707da2b0412a80030eaa1f143e187c917aa1834302804d042a206a1f6c7c50f861f245ea85ab033202e43e587ef079e06dc3dc87c717a622148b78b1d07920d943c386e305d2033c90d86e5177203ac637805f0c2e0f541e9822900a624740668003184a0fb421b4c6f837606dc05c87cb110a1fbc3e287c30f922f541b285ab0332017c3e38bd30f72) (ReplayFast.packedGroup 6 0x25dc186811082ff1f0c3e2817f164201cc02f87c717ae2e0c31b92450a6a2f7c2568539081620ec43d88610f720f5430283c101ca037c0c98cb5177e27bc53281810b4a17f20bfc05f0f8a1f0c3e38bd7170618dc92280730a6a001c5ef872f1b3e343c2568539081620fc43388330f720f5430b860507a60f0418382c70006064c65a89ed14ca05fc06683b70546247a29ac72f1b3e343c3e287c3079e0f2458e430b98c2315c39a8c6481af14442728bbe816b198c4044073816a033c0d387c50f861f1c5eb805f01ae2c5c039802d00562a9c4bb863906161f840cd853d24f20442039c0d7082a01cc58b80b5019e1cbc3e287c30f8e2f5c02f87b907a60f0448f819d0a6a18e4553802f03da25dc3f28d3d061a14f40888c610fd2219c43987d10da11f963e187c501ae1f1c5eb805f0a6a18e4553802f12ee07b448f819d082a01cc58b80b5019e1ee430b860507a60f0439f873d02221fa43f2886710f621cc3ed80bd0da21a741478b0f150e0994131849d1a3e19bc404c62d233114d63e187c5123e067406b841500e62c5c05a80cf034e1f1c5eb805f0f7214d434e86d310de21d443888370fce20243f08aa7005e25dc1868a628fc30c2c0f3453581ae107c62b80b50f8a1f0c1ea860507a60f0429a81ed03aa0a340c98cb514ca05cc671865b8092469229acd9d18ae1f143e183d30782196c69a40d7816a004c3e287c30f8e2f5c02f87b907a60f045c184ad0c6e14e4205883f10ce21cc06b8c570a6a247c01a82a303da1b4c69a87d18d3a196e1328a8c8a6b0f5430b83d3019a035c02f87c50f861f1c5eb8b830c6e02d4009800313da32d206bc7c90f8e196a05ac1a70e5e1f143e187c717ae017c3e483d50c2e0f4c05a891f019a002406b8b830c6e238c29a865b154114d631983f500c2000a06bc72f0f8a1f0c3e38bd700be105420f802d15422a9c31c8d9e816b1cbc3e287c30f8e2f5c02f83d50c2618341e4853502e227bc05a8415083e146c5508bbf1b3e322c60c80d70c72014c5908aa703622b0a05ac3d5001202d430987d08a6b017c25882a3033a1f143e187c717ae014405f87e10fba20dc438886910821f9c29a8b830c6e14e420545358e5e1f143e187c717ae017c3dc83d50c26183430283c1082a107c28d8bbf0a6a2d345508c611b3e35dc31c84ef154e17f40178977061a21e40874aa18f8a1f0c3e38bd70e5e184c306851b177e2d342748aa11ae235cc39a91771af12d366458c81191a13948bb8c86843b084c10e869288cb1194020807e967b1cbc3e287c30f8e2f5c93d8c8c95831f243e386210ca517ce06985a5248501ce39787c50f861f1c5eb805f07aa185c309860d07a617cc2f784b10952247c5ca80cd005a00ac039807100a22a9c4bb8ac313de0c2c1b0924301a62b0258ecc8905d20b245904b1780be1f143e182a105462a9c016891e95431cbc3e287c30c2618341ec84f115412c2639787c50f861f1c5eb86130c1a0f3c1e482e90a362c843748bbe9583033c550c51b177d2a361478b0e950f1f143e18ba900be2c3c35187c50f862ea43e48b0f0d8a024462d4a6190ce1f7a503c2a3096202ea43cc19303022992397c72f0c6a18a437187c50f861f1c5eb87c90f7229845038977061a14f43a2887910f621b4543863500be1f143e187b9243a247a503c72f0c52281a543c02d0ca521fe3e3887e94c31f1c397862910ff1f24328472f8792464430683d50e5e2d340b8472f8f861f144f781990dc61f1c5eb805f0f720f3c1e0872f061a14f453086370c722e0c5538027005a038c48f8051054612c405f87d70fbe1f74449886710e2205c43f87e70e82043c3878003241a299407d80f917862cf41fd82fd03a62ea40e38b0f011e0e1c351826894c31f143e187c717ae1cbc29e830d13de066437187b90e8a21fc43387e9021e038c002800313db1f143e1920d007a00ec5328b1719c51cbe3e287c323220f5430983cf022a25da080cb3d0e5e04024d9c6230c3d10ee0cc836507df16ac909921a836f066490b40e39366038c0db843b0c5e1f1c3e2870507de000a21bc00b086d10ee30b860d08ee198421d49d98c5e49d2080c7c50f862e4c0808bc293670f241e989b313b11fce43387f2936709044d949d3882a00da080c101197926ce31480b91721269632f881c92eb18bc30f42178c52085c30f47ef8fde27a44e9811f132d1fbe3f78a3f02362d8248ec663103920866098ce302963222071c3d30792038c02289d9104123be08f8cf6910b1f143e1860d0c0a164432f876e9043038c023919100021f243e387c50c2e10ec30e87050d2e479c1ff809d0c260f543e8c3cf022a00ca21dc7c90f8a2212071c0e30f921f143e88821036e10ec442c6290d252086027881b8f921f1431486630d251fb631c830b0fc746cc36a47d187aa185c1e980cd0c1a000430283cf0fa2013410991e5093a1fb41208b910c5211dc3f18203082a00d23fbc05f0f8e1f0c5b58639150d1fbe08e811914b91f8e3e487c70ca60ffc20987e28fdb1f4402686050c2e084c8f2849d07fe075420a87e38c2e183423b8b91036606c454647d187920f4c4ec47cb8f861f2c4d947cd865e08323e5c7c50f862c3c581922f15b5041e08e8cf681c7038c08343ed87da232c02c88ee87db015402b89a481c7012c30b80430f92)))) (q (q (ReplayFast.packedGroup 6 0x1f4602287d09773012453ac347044d29363368a4c8e2f1c5c3e387c314e92ea6331824504490f561ea8605078209e4001818f004202b25d2c02100052e8e13c81d897430d1c2c747738ee6459a5b3cba11b4129f631d8a7c96a30d343e287c30edd2d2e5a58b7116a1286e02f87c90f8a286a5a8c7c50f862d9a50dcb510eb22e8a3b9c7c50f860d3450d8772965f006465e4a4d8f8a1f0c5d24915949a023448a47178f8e1f0c38b918306c51c5e3888717165d2bf66c58afd1b652de63e387c516fe1d5c5bc4b9987aa185c1e9800501992bee39a871c95d71f143e185830ed92ba63e487c714da2bac31c8ae895bf006c69a4add9a6a34fc6998d2b1a8a15843cb8b92943716248b348fb91f6023c50d4a7595f62e62535c7c715ba2b7c53a863714d50bbe177825d04ca356a177c2ef1a3d2e9e1768ca0974b0d243b74ba18f2e0d8c5458d3505da32d25cbcb97244a337a5cbc5650ac2335a5c9c7c70f86017c5e6863915352a5e6a2801d1981297e3e487c500be2f1c3ac8b5a93d72a2c3508a970f921f143508757153e297c4f5811b19c52e2e3cb8764970f0d1c2c84b8399c636045bbc56708612a5e3e487c716ee2f1431e8a9695bb1f243e38adc96c707740d54b41974e2bac3508ba0965b08bc1064afb965a1c4c5cb4af984ae083a552ca8b0f921f1c54f875914fa2d8c31e8b40953f1f243e387c5153d2a2e3e387c300be2a2c552863b170129be3e487c714dd2b7e31c863b15bd29de3e287c314f229dc3ab8a7095bb2c14539863d15b929be57d8a6f0c722be25becad50eb22c1a57ec7c50f862bbc576875708612a963e387c315162a92565c25f1a892b0e3cb86ac8e2b1f1c3e18ac30e2a1c4c3888aca8e2b1f0c3e38ac306c61c5457e4b7b9b5636644ec8d78953f2f4454f863d16f52dc63ae875b00e52d9e5a58b9f0eb22e725aac32f041d2d4e8fd869296971f143e18b4f16aa1d5c5a94a6783ba299a556c7c503762d2c3ab8b48942b1f0c0398b030eb62b6a47ac69f11ea023c50a4aab955a1a7c5554b4d8d3e2bfa59ec25d041523be1e9808907820a34213860d0c0a0f241a7859111de2d345688b4f04c62cf25a6c4270c1a18142c883d5011247bc2408b3d146e025c56948ef884e1834302859107aa02248f787c50f86244c1318481141e2bbc5768ae70eb223ba083c10713631a94351805e820f1f243e5869f15aa26c43ae8106967b339c2b38da89227339c1978da892171a8448948f391e6242c04b88d8966701644644a4b811e02445094a0f8f921f0c5268a4b0d42283a590c567085d2c7630686130a360f3c1e482e90f8e32146c08d8b1ade34246c482c909e21cd458c41118332034c18481108dfb1bf430f4b178f820a8431d86d482e31854304837102e12c2615780cc959b17543db4ac3959a461457d4aa18d5218e438d4a8d800a001c0b54a87897616bc30d46d38f821b4a531c4c3019927be38085b70f2527b63e2831b0df21d3a471c1a102e121fe1eb82d104a921e61b2878490df002c3128b7090c30c4c06b48558c560fd241ec62b07f120862a085d9096a186a404c65d0d8d1fa61ed84a708b11f9e0cb849f012e17f4929818682ab06641ab811d02a904de09b80028fbf06641b0805302b1168e3de85a30dd61e1a3eec50509b51cbe186853d0bfa495408640d78a8a0452039c7c30f8a035c4bb8b3300e61f74204c0452421035e03987dd008a035c90880730fba0114204872f1916000c0048b0881af102439787c50f860f54309860d0792033c28d87df02e2035a3eec7dd0fbf00148b980728fbb102439787c50f860f4c1e487dd0012001c12a8b091586345460c822f1ac11f76306861708121f7423b925f00e51f7602f87c30f8a2e5425487c717ae1f241e983c907821a5c12a862d0d22481c33087dd123e1f7c01681ff03da2e0c144863722d22c3a3f2cd9d04be34d23efc4090f8a1f0c3e38bd700be1f2455386530c721f923eec07301121f143e187c717ae017c3dc83d50c1a0f240ce82a3017a1f7c3ee886710e221cc3f3921d0c6e18e45c18aa7005e472c4bb8b21061a14f408880cf01a205c44f747e59b0235cc2278c128813102421284090c4a21fa3f0c62b07ed10261ec80730f8a1f0c3e38bd700be1ee41ea860d0c0a0f2420a8b83095a18dc29c840917be20ec41e887b10e2218442a800b22fa000c6098043008e338c0b78d8113de20840a9814b0bfa15745e7858d098e140c2798bbe8fa309e411340d7977e034c4f740738f8a1f0c3e38bd700be01cc06b85a518ae18dc20a8b828b4b1f243e3841324d1035e039872f0f8a1f0c3e38bd701ae45dc29a830a81af01cc623872f18c21f143e186130c1a035c62945358f921f1c163c62102ff107c328407382fe107c0394101801a48d2039c17f00e61cbc3e287c30f8e2f5c02f86130c1a0f4c1e783c902020ba429a8b210c722a9c1018415005e2cf428d897701aa2efa080c17f00e61f143e187c717ae017c1ea860507820b1c31c8aa7005a00bc48f897703262994046808f161e2ea48b183fb02010b1e0bf80730f8a1f0c3e483d50c2e183430283d307920f0420a8007032632d4532817319c6000c4f680490096060612a84770d2d05fe03987c50f861f1c5eb805f170612b431b8539081620f443887e7248a2f7c29a80cf02fe) (ReplayFast.packedGroup 6 0x113c34b825118292ae63e387c5035a0b0c38341818f921f1430b860d07a60f240c04aaf83ba076c0ea8d3895572ae45558aae957326c43e487c315721a8455d53098cc201042358442a60708bc0d54c738c5631ca927c7c90f86493a980c1a70f921f14224869707a60f240ed917f1a7a07549809303015209e453d8254a607075412b81a70f921f14224869707a60f3c1e483c126063624248828d0422084c0018007260f0ba415f53038f921f1422486970452185c3028427093a291c1058d60a603076c0d3917f1a7a07543e487c508921a5c3e183d307824c0c8b58d8926023064122925b051945ae3e487c50d2e0f4c1e0866122d6110c109828ca60711249818d89008e4c163308442a607069c980917518314c063e487c508921a5c1e983c900a2113c12a8d770c5647e297fc3150ea14bf600080cd056600da97dc16b02de0dc407952f98b720dac0b752f78b5a164297ac01707e94bce145828d054e075a978c5470a7e0ff2623cc45188e186a977c58709b5190639a8640996b10142004cb3996a32cc1eb52ed9c5600ec76952eb9c0200ec75452e9964e478a973c52109994b9626f855309b54b8e0f781d6a5c30b7415f52df89be135296ec58709b94b6e0f681d4a5b30dbc15283d6a5af1de496752d58806337e1ff85410a5d30466088c0f07ad336e66f8cdb07ad4b4e39a8642a5a31c043ba46f389ca1bca967c7350ddd4b368f2842ca59710541ff52c989ca3d92963c2d724694b162a58114a587477c3a252c188f245e295fc22904192ac61148ab0a57b12dc1ff52bb83de075295cc82b0f4d4ade16f82bca42f158c90b52b58a3a100a8f2c41523c94ace0079172a563189c0ff841f0ca94abe26692ad880a4aae28e8400a553100c8e9c51d0e3d109621291d2810f021c0008082a54f136c26c85250af94a962459278a5471dd43b7839915994a860e98658a53f0c543a7529d89164a6e20b83fea5330bac38d5297882a100294ac01d1f654a4e00e8de8a52313fc26d528f880a489a2bec5710afa186a946c50109b14a2e33289b2a5130d2c8c5528784e607cc0ea5285828206840af861aa50713a426652818ac6133a93fc00b082a0fda93ec30d106949e620783fea4ef104c1ff527584c6082a8e9c00b23a549be3ff83b6a4db104c20047ed86461fb2934c6550ca20c7c933c5430e9d49860038036a4ab0c8c929c2eb0581491617581db03ad48e60f681bc99931cd437842e5999207b417281d503ae0e541eb523586720afa8dac4b1236948be2df837911c51eb63d686be90ef21dc5938782a45b09cc0f4c1e903a948a61709190a44f46541ff52259f7a0064763521d83aa486e0ed81aaa42f459490ac431242714748cc520f8ac646b41ff520d835e0c8c8b451f583b607528f9c28503a947c624d83fea3df07648f3c2570415479623c83fea3c307c40ea51dd8356082c0ed825703a9476601e80110005473e11481c4a37f139426647e7870e1f9a8dcc40507fd46ce39a91b185d61c728d7c323041d466623c8402a32b11e4216519186960afa8c5c03d02b605128c2c0191da9460e2b18430a2df0b0c0d7516985860afa8b2c56309a1347e3688cf7a47a217a3f6c5530eed143e287862f248d041e2a9810685430a843f6487f86de21fa673c19923e123d635288f491df0814477472f83361cba1f7c19907dd31e63de920e962f167c8ee49d3819e46ba2f9c5370be5224e0cc91b8822314dc08848878016274a3f4c5a10fd121e63de887890f71efc8b748718f824982434c03d1381219e3e391f290c70c5c63c48378f8e473a3a2c7bf0e891d0e3df874282af06640ab4159833205623d2c7bb0f491e9e3dd87a6816f067405b47418f7e1d023c0c7bd0f0102fe0ce80be8177067405d46cf8f821b3a36ac7c10da904360cd810c8217066c085410f8336043a3c1c7bd0f051e1e3de87868eff1ef43bf47858f7a1e12368c7c10da1205641b88148feb20dc3fa484f90ce213a41fc867107d1ffe43387fe909b21c4426484590e22112408c8711021214e43d8852907721ec41d482390f6208a42dc88710b5210e443884290b3224c42c45fd90d217f242fc8630bf9217642f85fc906721742fe43b790660eda418c831076d06160cb8184817b067405e4187832e061a584c4ad162d2a360d08a8c959b1f0c56649ef8f8a27ba531c1a51611168e0d28a6288cb004423240d78346035a1afc35f0b45281e0ce8a0682ab167c0aa4ccf8f824872664c009244d32f60d091f4993712ec8f34c93936246c20b6c1a102d903360d280cc82d706840b54169834205a20b7c1a102dd064e0cf8192831f067c0c746e18f921b82644c7c122c904560d1811498e719848ca47538f8e1d4a3dbc7c30f6d1d463e387508e9f1f1c3a7474d8f8e1d323a5c7c70e9506360cf818c8323067c0c847b58f861ed23d9c7c30f651ec63e187b08f5f1f0c3d747938f8a1e4a5d4c03f175121860d1886098df0dd48ec4c53809a46fa417c1e5076e20bc401c87b100520d61db85fd23c220d2612c3b7106e20d25eac01d1f6d2f4e01d80c101012f4624d840285231584218428b85160ef41484bc5998200646354bc38c26183430283cf0792146c17484db170e0afa485c08d12152f064e082e88e2f1c5c4d88714902f224c40b4ba19742089a5dfc1f703a9)) (q (ReplayFast.packedGroup 6 0x1d5c5b286a115b106ee3e28a5f0d4215ac569406b8eaa12a43e387c30086000c03580b108f205fc8bb873d14a505fe002817e837308a4987417f80ea1e5c6c584a91af2306c227932280eb1d54254924f07920f0403a834f037206ec8ff817f00d71cfc3e487c500d505fe3aa83c1079201d41a7924f095206e40dd91ff008645dc309860d015a02c409d84dd09b60fec0bf8a270a36463c434818082ff184c30682b9233e076428d862922f62c440bf8a8b16cd06ee8bb875507820f241a786170c0a12740c981bb057207641b1891511f630ec63282ed1851245630b83d3019a2e648f541bb8c0a0f040c983cf057a0bac17e81d507fe100c28e81bb005a23ee3e1891511f62bba48ac7c3136224520ddc71f18c906e63aa83c1079201d41a781b905721834302858b095206ec54bc04314d3000c50ac0050e7f00240c047178086000c1ff8023263906ee03984a9249e1f0c30b86130c1a181424e87b9080614bc17d8a810ee22c0c5648aef08ee038c37381bb085236222d2cb2710b906e630287c70f86184c395852f0eaa0f041e48075069e0af43e387c30e560764254924f0f921f1430b860d0b4a1dc4021800308ee06040dc86968b4b18343aa86050b161f0c30b849d15021c5c5818d8b0ac2366203ac2c10b4a0754254924f0f921f1430b860507820afc5348075110a063c50a89b11696127401d80ad000601ae035806d0d2d01d625481d514d21f243e291eb0e7e01d403b86968e7f12a40ea8a69007a18141e08145027e1cfc0c94a698f921f1430b860d08ee472c34b473f8c1a1d54302859103aa12a48ff81b5000a060238ac043027e01a405645a58b4a0f3c1e082fc8b4b16943aa860d0c0a45dc17d858b142a26c412f8bdf1a5516963e387c31aa216948bb87291aaa1b2e28e87388b4b0f4c1e783c9078235942d281d906c62e9c8e145a59aca12a46a5805f0f921f1c3e282eb0b4a3584314870509be1c6c1f084050c6e19446ab45a585d635942548d510eaa1f243e386cb1aae188432884050e2a1cfc6aa85610b491cfe8e984d88e2b352c389c4df07c116963718d4b0f86184c30686050b16355428884e5176515ae3508bb4895318ac30f865f0b4a493c3e387c307a60f3c1e483c10ad6076439584a91b3a36846d18d350f2e0d8c1768cb2895315ac0ec87c70f861cac315861f0cbe1f243e2873f0952362c6b28db31a7e097c5708bdf0d3e2c1c3ac820e89531cfc2b581d90c56187c32f85a507a60f3c254871515c21e5c6d78d4522f6346c10181dd153a1c4c53447158ad61cfc92787c70f861cac0ec862b0c3e197c1e983cf07920f044d88a9706c62b2c176917089531f1c3e1872b03b218ac30f865f0e6a2c142548b410f722c140ec85a507a60f3c5f2871515860fec6c78a6b04064b3422492f497cb2a5c0e4871916f74ab43214b418cbe0f4c1e783c907822b2e6a28d2b17be470a54bc7cb0f2e2b2a3dccb050f921f1c3e18b408e7f493c315861f0cbe36146ad8da923ca2f7a2b5c62b0c3e197c3e387c30ad645dc39ec72905f6147439e8cab003a34aa39eca970e7232c469947398ac213422b5c2eb0c56187c32f85a5249e15ac6c28d5b1b3a36a46d387391b4a1cd45ef8479256a1c7239cc9d922f6364c6888561155e46a22b5c2eb0c56187c32f85a50f8e1f143068605095215ac6cf8d811aae36846d1870713b21e5c15c858b17be26c450a456b85d612a4315861f0cbe1f243e387c50ad636bc6b5870722f60b0c68d81af045208bc34b8473184115ae315861f0cbe0bac254856b07b21f1c3e2860d0c0a1ce46d58b7b1aca1c1c4ec856117be0ae42c58a5f13621a7c50a47398c56187c32f860d0c0a1e5c39c8d6113b245ec2c58d5519fe15845c981db23511ce63cb8bdf08f24aa22b5c7c70f8a18343028d511b16363c6c487970e0e27648bd82c30572162c6848a1504c606bc625822f22fa3032254c62b0c3e197c2d284a90ad6362c39c8d8e8ad718ac30f865f0d9636cc39a8b050ad610b2365c7c90f8a1ce45f28d6517be26c4582847d041e1cfc39e832b0d961d6434f8b068d971ee402f80730d9a1b2c3bd877d10692f7e3e487c5085a10c42248b71257e1a5a39cc7350f2e1c6a254c7b917be36046ab8da11b461e5c02f80730ef61df438d871f0e721cdc28e9199085a10c456184a90ab6098412d8834a64710b46c54ae18f8e1f0c586805f0c6e1054570532180920d341134c8b95a62ed63ac8b0095231f243e38a8b0d422ed4548863d16e5321e6c884e51b3d2bde5788d9709ce322a578c4e509e2321a572c7c90f862bdc578869f15c94c5e023849301622bd601683fe82ff07643e487c707a60f3c0bf8202958f2bcc57a86e7158d45fe6cc87971b3529de6d7917f14ed2a061e983cf07920f04540931723852d366b0826318c11f2e6b587971ac9041e3e489b1020e2d343e5521f8a5e487a560cac11b394c7e0ea802d263b18141e080b101664c6e021818ea633185c306917908ed4c5e131825f18752aae3e487c315554c5612f820aa62708bc8ee530f88921a5a5cdcc930f920f241e086a10eae286c9878b9aa623210c22c4ae78f8a2bb43e18aef07920f043ac875715a22b9c987c34f261b04f40014b0593621f243e387c3160a1a7c586530b8c5a1a4269cd17903012aee3e487c50892) (q (ReplayFast.packedGroup 6 0x41c035924f0f921f143208d5b0e7a06ac114822f0d2e11ac60a4641820e01ac44287e50e6a1ee42498a8103b2075417581db0e361a8432047e58e7e1884083806b249e355c13187e518ae4c5c0ea48858e7e0f54310806b0cc20bbc08383d3079222146ab88f52612095460988fb845e2aaa47ac7c50f8611e45618da311df46bc3b7488587aa1c3c083806b0f921f1c3e287c30e6a2c143dc8b0d158622143e5820b045208bc34b846b184122163e287c716160f54371806b18e619843e487c30c2618343b685830866144434b8af304521bac0d743d58e7e1884035866105de041c92787c50f860f4c1e783c90782344467f83d51a2e343c39a8b050f72124c6198263041e2b0c191876f1a311cfe03584cb8cc2187a1eac06b0cc20bbc1e783c918e60f4c1e08d030f8e1f0c8bb87291a1a085e28e91be820f01ac330860d0c0a02d4026861f04461a342228107042e132c68b917707aa2e82265c553009a089c19183d51716346a1eac04d2379085e035804d0cc2187c111868d0886089c10b83d50926318400c8cba87ab01ac330804d0c3e088c1148621016a31cc1ea81ab03b646040ea8d2687ab0f4c163861700d61984026861f04461a342218493019a08a41138217016a31cc1ea86130c1a0f3c1e48003000e0ba428d82bd09b221841fd921b00710f56035804d0cc2187c111868d088a18842a991a107a912a63e387c5158d0f566c88223045206ac0ed81dd03aa34ca185d2ad07c106e627284ca820f01ac0268661044608a405a924f037101ae92787c90f8a185c306806b0cc602d430f862b058e11dc34b8229020e06e6688873d0355041e3e487c500d6198c30f862b0c2e183416384770d2e493c3e18605079206e41858049042a01140b7876f110a12740838b4b184235ec0dd8d8e861729d40ea86170c0a0c2c1ea849c86172c941ff42c78cc6091401f8222837306e44d8806b016a198c30f86210c5218ac92787c90f8a185c309860d0c0a11dc34b8229058e12743dc8c9317720c2c132916718d6312c6238c2d17da16442b3844f17090c2e67e8d3d0dce06ba163c9b1008a12a453a82c70802101439f91671a4e34ac1858d348e7f1f0c3e387290c1a18142c884dd0c1a18142c882c707a60f3c1018add035607745c18da2895301142548a7507fe01141e983cf0406183430283c902de000c00382e90e7e459c15e8bc30b2223d443088ef014200e247acd8119c6483c6c848ef8c26183428d8a9113d62bdc6bd473f8c26183428d83d3079e0f241e08d271a6a34f463b84f1152112a602283fb0e2e02c20dcc06b0cc6187c314862b0c4202d492781b9008a088c1148245095211e405883ff0e2f008c00144a987a60f3c10184a91b0235cc0dd8c1289531f1c3e18a6b15d210141fd8729058e12a46c58d2b1b121cd40ee8a9c89530c2c5b18d26861706ac1ef81dd089e3002163c3d3079e0f241e08d031a1206ec5fb41b987a60f3c10186170c0a12741ff8405037234246198d0f09022ba20dcc1b90f721f141638ae915da35cc6cf86e507c10b1e16381dd1a56120461d42c79b02120462b41b98f921f0c53c8a730d3e29b2035c7c30f8a01ac32f876d0c1a18140dc858d09521cfc3b8818083730b1c3e187c500d6197c3b6855303720f4c1e783c907824804695871723850b1e3e187c500d6197c3b6876f09521cfc0c081b9249e1f2430b860d0c0a0f040ec81d50c3e1884314800523d616348bb82b90006063c01d849d0f720ffc201830b005e00b426980f311f623d46468a0f1216257c57280d5158901ae3e487c7058e1cfc0358d1b1ad606e43e487c70f860f4c1e78da311de3514101825f03ba29ac5398a9d14f21a7c57483fb0e5229bc3888db291df06e403584a91af61cfc68d8d8f1ad61f243e281d503b6244c3148daf23ba08a40d688ef0d2d244e254873f00d635ec68d8d8f1ad606e40ea81db0f921f148ee8229035a2ae434b8daf11df112421683e30dd22c1239fd2db00d606e4316861f0cbe35ac2548d8f0f921f1430b860d1a8a097c10582290d2e112423b801b085a4b0463547178f921f14218842f136205fa0dcc06b249e1f143e18d851ab636a432f876f0eda0c8c2a981b885df18b430f41b9a57e1f243e291870d2d01ae927806b1b0a06e423c82ef1a221cf40d582290e2d1cf692781db155e2b0238bc7c90f8a1a5c2b5c44908590bbe30b924f0c0a06e424e92b3249e06e423c84a900d635d46c28c150377113c21641b9895206e40ea81bb03da06020ddd24f0eaa01ac6ad8d850376316c3b888ee837706e498f83fe837306e4254924f00d635d46c282ef18b606ec55d8d38837701ac9278d8503760d8e2a9842e837712a4035924f1ab606e41778c5b26321d541e483c103762a5c1a741bb8eaa493c5568717122506e6927806b1ab6493c6c2807580ea1f243e2842f02ff06e4105407596e2083a035c1bb00ea1d5492786170c0a01ac24e836313622a045cd927b02fd0d8e03a8617249e18140dd806b093a0d8c48a87970eaa1f243e2860d0ad61a7c583875715fe162c09d917711ea31922b5c617249e18140dd806b093a1d542548ae70ee21cfa1b1c7970eaa183430283630ad61a7c5a58afd22ee162a2b5c7c90f8a2df21b1c9b10d42286a0ddc0750eaa1f243e283c907820d3c44281bb16e2) (ReplayFast.packedGroup 6 0x60419188e795f201aa3fbc65d0c3d0606315807300d6095c3e487c50fee01d46c5873503021e5c6c2865d16a51fde039806b04ae01d46c491fb0f971f243e2869707ca239a0c0c18124a61c6a0c0c0730301019e0e680670171060603a8d8a81c71f2c3fb4067840a18d4507806b13d61d54039860d0c0a0f4c1e483c10006019c32e828d0076010c0528181069e16440b781ed0f96038a033c20500d627ac001875500e61f243e1860d0c0a0f4c1e0895f007600f414685910d7e11e41fd80670c5213745cb84311b1235bc8d08d7e80cf1f243e2869300ce1a42507c06b0f921f0c1e983c10512499414349eb80e628520e6c0b900e601ac30b860d079e0f240e68663016a1f945d483e70426000c4e98477000e2e4498349d38c560fa48fc47f78fee2dc45c943e780e61f243e286170c1a1a5c34983e708ed1f96331807300d61f243e286170c1a086410886970d260f9c53d84768f971f243e387c50f962dc43ab8b6516d218e454247cb8f8a297c3e5863915321d6453f47cb8f8e1f14376cbcb0eb22d72071c0e30f961f0c0a187ef19de33aa0e6c0b900d60f4c1e08d65039a3584376828d22ea038a3e5c7c70f862f345b88b6a8ddb18a490384490f8619743e486bf08f201cc2168d50839b1f243e18735039a1e5c6ad865d0d7e11e41fd80731aa210c42a987570ac21bb496f8d54839b1cd41e983cf07920f0438d864305d6076c0eb81cd23850a661e983c103ae0a2205cc7550f8e1f0c14c80b90cba198c3f280751ab635943e58735170102e605c829900e601ac3e487c70f8a1f0c4f589d31ade362c6a8873516fe2e043ac8b4304220f5434b49d393d602e414c86350f8e1f0c4e98d4b1af202d439a8b810f2e35d43218a472302349a4e9c9eb01720a643aa80730f8e1f0c306860507a60f3c1e483c1141e35944af87351702274c5bc8c7d10d21642507c2990eaa01cc3e387c50f8618343028a0f0e6a2dfc5c0875916f22e1c5a14a0f8f921f141ef8449089e1a5c1228c1a93d708141ff847917be1f924afc0730f921f1430b860d08ee4c2c0c047e581720a643aa80730f8e1f143e1860d0c0a35bc6c5873516fe2e044e9875916f232145a18591027a21a48d2818081731f243e2862b0e7a1f9432e80b90d251f9603982990c561cf420083ff08f21f943e387c317be362c6c287350f2e2e0205cc9130c5602e2489c62b0f921f141e983c90d2e4bd442a801104a91f963aa87c70f8a1f0c30686051aa2359439a8b7f17022de43ab842b0b16134c22483f08e7b18ac48542998c6a01cc4898d8900ea1f946b082990e7a35dc315918723f11cf63e487c507be112498089150d2d0a6633180731b1201ac3e487c50aa61cf42b082111b2e1a5c34984490c56136c14c8d76922701cc03583d3078218a448e891313b2187c32e828d22f645d40c049138802184c302852e8e7b2dc43e287c30e79242e331861e910b198c17747e59a2a02d46b0473d968e1d5c5a246418f921f1434b88e708920a6626f83dc80eb01ac12b8074820f076c01a407398e6198432080731aea0a646bd810700d6095c26586210fca1e5c39e47e59ae619046ba86ad08f2100c28e873d0f731cd438c429980e631cc330806b04ae1f143e1876f0646083c5268d4a80e71984489804d121618346398613020e1b8c3dc8511099618b44898661009a1884035864107a60f04249828f038e0a64114868d0ee611142a9807323421f92039c7c70f8646846c98d0d1b2236648bf8735035e01cc3758bbc85330f4c1e086610c8201ac249828f0f721f243e28697089249ec309860507be101414c47b980d6198412b895f092611e457591770c8222145e28ac30f7126c628d84d892bf1984489804d1215244e03586610c820f4c1e0828d008e124c48546418f921f0c3204107820e10cc03583d30782244c2488493051e369423c8257158649ec6d54913886631cc6bb806b122623ec8b54915845206aa489c4330cc231cc6bb80471217110c47dc44907fe23d620283de910b2cbc63247b998b6006465b4107820e10ce330881c820f36bc33087c90f8610cc6b081071b4a190624886be8867198439f877308660ffc20286408ee701ac3e487c50f861a5c108876e8e7f1f143e1876c8c8319843b98d3d00d609e46398d7722d60f5622483de820f1a7403583d307820814083828c842f47ec34b4107808e198424984470806154c2c1851d09a2365a035c7c50f86493c0358661020e0bbc39f8621042e18a46d28d6107aa36ac3dc84930c822d344778dae8f73085c083873f0c523584035866105de34549278da507a60f24984825511f63062320c47909262d3456143d59ac245dc6cb87c30f8e1ca428e87c507a60f3c26885530eda49ec69e820304be29da10bc06b18e6493c3e387c30c821cf41ea8da722ee1ca410b8d9287ab0f54035864118e61cfc310873d0dc61f1c3e18da122ee1ca46c88c870953147426643d580d6190463981070e7a1f1c3e183d51aca45dc39482171aa90f561ea806b18e6190439e87b9035e06ac16181db03ba12a40ea8d3e89531b8c309860d22ee14443f284e509520f842028a908fcb49ec69947b987aa01ac63986410e7a1f243e283d3079e0f241e08229045e1a5c224846b07c6306c272917718211cf66bc8ca724f60074693464187aa))))) (q (q (q (ReplayFast.packedGroup 6 0x17e02f92d885cb017c17248e580be4a1243fc05f254d15f602f857c90fb017c543482180be2082431c05f10fd206e02f91e88ffb017c43147cb80be47b230dc05f0c350f5e02f83d68f9308ec11147c789be133a1e7c3cf14b51f1608d89d08f872b6456d875715a51dce24984468e7f154c8cd471989d2133a366c5cf071620d2355c9d7148a04645a446178b0e0502309c97b140a04744fe460d940203dc4ad46058c86491438e456ba47a21f229ac43108f20f9e8cd840287a719b499043cf96be04644f343c18092051a040c03f01010a660028bd2843b1b9c0d64085807a056c0424217801a056c07a41838a4213420c0c04b0b0a11120bfc757147d038e0268224816b01341134075847e003c0e040738e1e1e92035c00900e9019e3cb871880bf1f243e286170c1a01ac0398067080a14d40718d8102fe198c0c18d8f00be1a443498245042211dc14c8a8b0e7e2a943ac8a7c80bf038c03981831b1e14d46c080670f8e1f143e186130c1a18ac3148d6f1b1202d46bf851109ca060402f863717761d5c5de405f8f921f1402f8757176d060607180730c5635bc3148d89016a35fc272860d0c2614440c186050b1614d46c080670f921f1c5d88637175d02d60bf807301c614d431580b50c5245dc58e8cab000e08c40c04183949a05fe0c180e300e605fc6c7865f0a6a2074177861f0c56257c58e800d000600ec65581818032312a0bfc07301c6354403582570f921f1410b807301c6354403582570f921f1430b860d07a60f040bf818106460cbc66b820b0ee211dc606862b045e1a4c684865d002e0b0414481d30381060603980e311ce35420bfc22900e6038c1f38d5081c7060410e80e3093605fc50d4181843a15ac03386ab016a14d41e983cf01c6291c101873f080a2a2c32e806b0f921f1c3e286970ee608440c08aa50eb218ec31b8a828d570874071849b0a6a315c0bf8d57148e2b7a071c0e300ce101435589130892465410e417f843a11e40bf46ab843a038c315856b23f1038e3e58617043a01cc302849d00d609e423c80e31036334c69391670862159c6bd40e38f96019c20280b50a6a0f4c1e78617043a01cc302849d00d609e410180e31516045c05180ab011211e412b87c7103635d469391810d56074425686370d9a0e144fd88e50b9e061405e87cf0ff9206e03587cb0c2e08740398605093a09e429a80e300ce02d41e983cf04061cfc2028a8b0cc611e43e487c5085a10c4224844f0eae1a5c3b982451841038e10e84790a6a35cc071842c8f9701ac10e861700e6181424e80a914d11cfe20287c70f8a2a7c31d8637154508768dc806680eb07b40e040678f921f1c03a862b232e019a0e6c2c90359019e03a862b00d61f243e28067043a07322b5c4790ad5019e03a81cd00ce0ffc4e9800280cf019c0e680750c5647e4224847900e610b46c041cd839a11e4033873e879308bc8fe41cda59601d6033806b07a60f040e680751aae1f2c23c83c9051a27ac8b9807300d6095c3e487c50c2e183423b82168f97019c03a81cd0e7f355c039817f1b0101d639f84490f8e1f24310865300d6073450781d300e61f141ef8d6f1a9647bc11486930cbe01d239fc7c70f92188432981cd141e25b40ed87c50d2e08a41f381ab19fd0f9e8f3806a80eb01d46bd41cd80e61f243e286170c1a198c0e686210d261a44181c24508ed07360338d7307be038e0398d810f921f14224844f0d2e0914609406780e601ac3e387c30c6a019c0e68663016a0c0c39f83e717521f2c395916301c6363c6bd8c210fcb113c1ef47cb8e7a073214cc0b500e601ac30b860507a60f3c1018a4705310f9e0e6866300e6019c8bb80b50c6a01ac3e487c70f8a1f0c30b86130c1a084410c869710361a4c315872b08ee14448b187e507ce270457b8d7715e235c42748c8087cf1f243e38b75151218e45b94303a2ee1834302858b16a216320e6c067030749ec507406780e61f143e1860d0c0a060c26380670cbe073214cc41504f20c0a104c4e507c1060614c806a80cf08241e4847900ce0604035817f1ad60a6652382811a8a006c635417f80d6095c3e487c502fe10b2104c18300ce36cc03582091b5e1cd41f3864303b60a641758cc10c83148457d43e780ce36cc1048daf0e6a01cc0c184c700d6185c3098605016a346c32181dd1a8a09e490f420980ce08246b580b51036346c11481af0586289a104c067030601ac263860504ae184c10582290c8235ec29787cb0801060e03387c70f8a08246cd81831b5e18a44ec8d7b0e261c120c1c067041236cc0c0806b04ae1f243e28735030635ac10586430c7e08a40ed8697089210b423c83c91b520a6434f929887931f243e1925a8307019c1048db30e6a1b8c6cd818100e6198c05a861f0c562f0c0c181011af61f1c30b860d184211dc5b741838cc601ac3f28ba9000e060c1f3420984120f245268d548793197c03582570f8a1f0c47742098f861f1432f876f064601ac12b8a4d041e197c1e483c10c3e18ac4af920107a60f3c8e182091ab6497450dcc4100323282104c06b07a60f0434e8b2a830301cc0c08d6f00ce363c32f806b04ae1f243e287c30ede0c8c1ef84490d2e1dcc11482091aa1285617582c3057907363b7876d069616320c0c06700e6363c05cc65f2345019e05c81cd00ce) (ReplayFast.packedGroup 6 0x95c0d2819f08f2345a693c0d318e1346e0438bf49a2f02cc68b4d1984ae02b268bc091185534263f587d31a11281e2958d7c90ef21dc3a249e793ce12c41518835076e053c0a98a6124c6281c0b9810c93cf0a8c4f3472f854614f418683650e5e279e0be817b02ee0edc530926313cd1cbe1b285ab09620a8c29e830d106a17f40bc81750fa6281c0a5872e8707067c51b81a107160e0c3f78d11164534369318a610a763432687c615033e0c2418289f9144a1bec41b4c738c2a0f340cf889d111e1e94387874f0dc61bdc68747218c2a181c1e683bf0e421d44639874e9a2b067c0d0837b070228ac681cd110fdd2ef6184829f076e2ef45308d029707067c0d081191a221fbc0d288df09620d5c30a83cd032a27b43a8929f1976296c07586350dc636c43c1888b111a48f443287a11705344630a8607079a0efc391875118e64a7a687c78314b534362578d09a446340e0a580be977b0a7c5de922299ff0b0439384dc99fb1bec4ef4cef833e068408f811d0eb62652675c1a5033e23541518a3899c7067c0d08a3b0236273a3e2c19f03421f1266bc1a5033e235425884a514721acc5184cd3833e06840d1892b0236251a4f3ca07029604324f2c1a5032a06840d189cb13ce2794464893513c60c9c19687bd061a330615184b1184a21d43684a5993ca046452c4cbb823216ac52d4cb7833e06840d18951023224d20c3c0f9060249bc0c34cb3833e06843ae8759079d32c60cf81a10eae1f163e28a3c9957181c30c8045009a1272653c27307ad328618782fc99272dd430d4c8d8952100a643cc871eaa139c8524c8789ca13a47a64c85866e0afa640c335057d31fe0cc819d032e22ec015898498fb09e40ea412f825e31de2d9816e98e71ecc94587b698d717740c74af78cde2bda03dc07b1619319618d86fb0ea5142e283850b0c353186231844498b719a4140822698af100425a84029897197c3bb4c47888a12cc2234c418cbe1e243ba4c3b80160fca619c4b70dc130b626f80f498530d1c0714c2189ca332260dc0090461306613e826d07ad2f8615f830f05812b1e1c681c5158e2f8253ec4b31226137453e84da982b139c2674c13941e174c2224c118c52471a606c4130c4a1952600c7ab0d7d2fb6019800904052f960d281a3000a00ca5efc1a5033e02ba5e9c1a5033e2f1624980ae9787185430386190c1e311c2738c4e977b49c493549eb87420e8c4f58158977706940d181db00712ede23c80ae976b034c1f04bb388d6010434b876908892ec619c876e969712e45a54baf862e0c3c0eb4ba7801e09440e24ba18aca13425cdc33707ad2e6609f85b311c52e5e20f83fe972700c401b84c314c52e46187862d03852e1e01b80310a82130c30d4b83854612c4369482d861a14f4087882d01792e062f1819296ff2dfc8e082c096ff0e5c56281910bae13725bec565099d2de60ec81d7057a0b041c782a7062e0b6c1eb4b758a8e14fc200424f8b2616442e98529080509362ff860b09390926127824907ad091e123824d07ad2dce1cc85db0e4e1eda5b8c0470926110a5b7c4030d861b143328a1a96cf2c1c95e86e096c70aac5448b0707fd2d4e58386e1098a00d25a8c667092a110a3a5c5430e952d3631981c296570e7c2f18190836b06d40ea49d78626075a109c21304d608444eb423d844a089c11e823904ee0f5a109c1ef0c4e00040e082132575275e0f78223044a4b8c4eb8277061e2caa5a5c2a9014603325a3c5d50ed61eca5a2c66f072a0e3405a4b438bbe0e643d94b418cde2bdc6298b2f87fe100c572c5d115c92c46120862d0d3101d6007823f00ea2c2c58881c496570d9c1eb4b258092089258ec561099d2c461b382a707ad2c362de88e283fb00240fe81c2961708fc0078075062e0712583c4c10dc12bf600481ed15f92c1614281d895ff16d430d4afd83820dbc0e14af7809a110a579c4b309392bc6004923895df177c3da4acb95961f42576c58309b92bae113836904452ba613d822295cf19a43634ae58a8221f2570c48108612b7e18a881d0ea52b762d78476959307545648226810709145d4808301020dac09a800d02d92b6e23084110c352b66026866f016a2b2e0ea8ac984460e34563c31115812b161cb85dd0325205e1cb85e103250e461c8819281c719bc071480b902e202a560c2ad06d20f5a55dc5670ec92ae627883e0955f325c555c1a5034600245554aad833e06841a3813e955707b40184aa5834a067c54f4aa3802606840d18c7e953f09e40564a9d802a03ba54cc1a1034603ba54bc615034a183c0d180310016001c2894a918d261a541b98a8b8b761e4a544c4b70d6e0aac3704a878d262a1625e86e0950709ec0ec4a818bba063253ec53f14f3176430d4a778f561ca253ac583088929ce1c885d70276063a537c0470cd61112536c31511ce1d4a535c725253d29a62a1875094bf14fc269852e94a714bc2828114949b0dbc1b482be906f0c7c41b4a478b562c9c8db91db0f0a055c19782348e830c1c3738740853b0a743684a1b8bb6286a513c0b3016217741cb931a94370e6439387b2941f118c98249fd8d0219d430f49fb800e001447149eba49604324ecc5510ea5275e31381be93a7160c26d496d84f60b1a4afc03f04460e3c11249138b5e16d426d48ef8dae1a52473c65f2389)) (q (ReplayFast.packedGroup 6 0x197440e4185833e06840a18cf3036e055c30381a5077e061448187b3043a23c43ad88f8830b06dc0ab819f0342050c6798607077e06143d9821d092a0bc461544958cba2f7430a83cd033e47143a984950eb6022c50c44958d3a067c0ca81a1034628244ae89a70b8e023c2cf8ad10d662b5210ec19f0342050c1788c2b04ba0872178c19f0342050c1e681a5078e0f441df80b3092a33542b08cff19b5061634e82f1033e06840a18ce90cba2f7430a83cd0f3e06143a983258dae1b020c2c295033e06540d1879d06560c943ad897714ca2f5c2e3808d0d7606123cec295033e06540d18a3f12ce2db45b585c7011a0e1c0c2877d0d770c3493742f1833e06840a18ce90c2a0f343ca875d0b8a1d5c3e18a3d071202340c287ff11361ea4387874f05e106de0ab819f0342050c6798607078e183c1df87b5120606dc3c986bb0f3a245c3e1875d0f3d245e67283cd078e0f441df8263185634643fdccd50ac2336c3fcc52b09b91e760cf81a10286339467687970f3a1e7e3e1875b161d1e760cf81a1028633946768797079a0f1c1e883bf04c6097c6158cc71a3233540ec856105d6336c8e984dc8d77067c0d0814319ca1aec67687971606345c13184311856346466a46bb833e06840a18ce9033e06840a18ce50f3a2c0c52e825f0d760bec663479d833e06840a18ce50f3a098c645479d833e06840a18ce50f3a1e7c5ee819503461fe43e18a3712c62d7c14a825f0efa061c66382fb16451fe60cf81a1028633943ac8b0104be087669c8cc682af08140cf81a1028633cc1e3860f07a20efc10e8903036e1e4c57c87f90eba1fec672828d0f2e02240ab47fb878e183c10e81b70f262be40cf81a1028633cc48187f90eba1d6430a83cd0cba1fec5e5882fa38a1d4a3fdc69d078e183c10e81b70f262be40cf81a1028633cc48187f90eba068c3ac8971064a0cac5ee8195061a1fec6608bc68ff7067c1e3860f043a06dc3c98af90342050c67989030ff21d743ac8a5b19d21adc36b8b9d19c2023c39a815782ae33b23fcc3250656067c0d0814319d2081430a83cd032a068c3fc8ced0e9e1fec3ad877b02fe25cc5e687350a7a0c34670882f0d3a1b5c5e482a3236920be12b820517ba06541e883bf19ca0a3456180890b9a129492c47fb833e06840a18ced034625dc5eb8735061a1fea411c04717891fee67083d1077e1fec33a82888ff72f740ca81c70582074c553829f105d1fe60cf81a102861fe469c83cd07a20efc66382890cba47141778ce1040634d466247f9833e06840a183cd07a20efc3ad817f0d760bec66382890cba47141778ce1040633140ee8a9a8d77068c4b9819f0342050c59b80f9192119d632e91c485e3067c0d0814319ca2f740ca81a316be27444b28b690b3e1cd429e8ce11a3e1b5c5b2421d840a181c1e883bf0f66087469c8286843b181c1df87b3078e183c17887930c0e0efc3da819f0342050c1428cc70d7618541e683c70c1e0f441788cff19d2336c8e2861f05de33843a9862b198a080c668851103ba139454a821d15250bc630383bf036e1ed435d881c82af1c3c102819f0342050c67983c70c1e0f441df81a30f2a240c0db879302ae0cac3ac897114b6173c0c287fb0ffe208c44d87a90d3a0a240e382fb166a0c041784157833e06840a18ce9146e272c5af838b0b9e16ac3be81850ff246dc0ab805300aa2acc5a486718cf61a3430f43ed85461b420dbc9ef0c52240c0cf81a1028606dc56b861f0ce619d448b8ab2836f27bc3148903033e06840a18cf30fee0814192819f0342050c0db87590c5218641e883bf19ca1e5c68d8ced0dc21d1c39582fb198e0a2412f8b010ce2187a0dbc6290dc6067c0d0814317ba0f1c1e881a312e627a430f83ed179e16ac0db878701a2223458d87f305be055c028805304aa2afa1f6c19f0342050c0d286770cf22e3c04383ed17e9346e56b87590c3e067c0d0814319ca067c0d081430cc233540d2842f0862112434f8bc713c619e402a8d1a9a730bec1604ad7833e06840a18b6116b6187c330865d19aa339434f843095ab2b5456b853d1a3f0a8c2588d1e9a6b077455349ef833e06840a18cf3120618a41e381a313de1d743ad8d35121e29944bb80f7192134d61e683c707a20efc66d856109963352693c53d24f927be314819f0342050c1e683c707a20efc30f866119aa158466d84db09be1404668820d07c6112448b491f8f2e1c7a48dc661123301042358444922f08a40d281a1010e2fd402b80531389240e15f82c3078e183c0cf81a1028633cc0d28917120e1e4c48182df035e331248bc19f0342050c67981a5078e183c0d188c91166241448d875912321e4c15f89ef05c2349c48b49038452067c0d0814319e60f340d283c707a20efc4838903198a08bc5fa808708d633542b08cdb121f0afc4f784da9207067c0d0814319e606944838229123e2fd469a890300b20fb43ae88be9207240c3ae890e9a6b0694483867705dd247e1e3860f0f2618a40cf81a1028633cc1e681a507a20efc0438ba708d627bc66a85611213136c66d4907920e1d6c3ab8908920f241c3ae891e9a33011c0d2819f1a312e560ff81c0971b30ac02280ae963f2c7c5c6875d17292c7e58f87570eb22d22699c27b03a934ae2b0842e82ff05fc3ad875914b905fe0bf8a369a2f) (q (ReplayFast.packedGroup 6 0x16ac3de814d034a24140d18963033e28dc0ab8615079a06540d0872f096212543a983830c6a333c4398875247a2984612886f060229fc17888371a222cfc3f7853b0b9e217a0a8c6790d16187a0a6c15707520eac1b0815106ba05341b28ab316262d7c3428b5b034a241425881a312c6185405f883914c214dc29e887316b2125436a863518c923e63c384ab0b491f8e15184b10fc523c630383bf0fee1ed242bc6831961210e2588cf7199d1ffe255805510ba210c22b44f5833e06840ab8c4111da035408d859f19a61b8c0d186f70df203c45198a1d0a6e034c18284f481ab055c4768cd318821b8c0cf81a103461f0c3f787ff0dee1be407889c9136a166429b830501aa13d6647856509ea215c3f592228fff067c0d089830716171c0d288bf0c2a0f340d187c5196216743bf88831116224491e87a50e1e1d4431a8ccf0ffe2732476cc410dc6055c30a83cd034a067c0d081a3023a047c45d87c30fde1d742e2838111da26541ac87811106222c448923d0f4a1c3c3a88635199e1ffc4c848ed833e068c0d089210dee1be4078898b12fe035464742cd833e06840ab8c410f861fbc4c7837f196e1b8c0ca832719661bdc37c89df13720c1406a91e31a0a0b3244dc19f0342278c08c8a568e8f1d1c415486f861202fc0a88c24905718541e68751034a068c3ffc64b0ff7192401c47478c320f443a387d18fee1b823e1c607077e08743da449582ae12545ae43cf82ae067c0d083ce8f730f441df82250442011414746ed8482088224ac19f03422962178c157033e06845918a29023626ea0abc19f0342050c1788bf502ae125462087f90cbe0bbc32f8615079a0f1c30782bf05d2003454c861f0c56144224ac19f0342050c0ab865f188233a467684950eee1e5426e851d238a1ee46704495879a18540ab8c410e9e067c0d0814319da33a41e383d1077e336c3e18c910a421f4424a8cd10c561bb42664495833e06840a181570cbe0bc45fa891919aa31046748bdd0c2a183c0d183d9092a14445c4896f175a293c5ab8bab13ba112c29e8357162d1f461df83c7033e06840a183cd07a2336c6488ced0a42055c62082f117ea33a42398cd1092a13323e1c3bf078e067c0d08143079a0f4466d819f0342050c0ab8c4119d20bc45fa879f19a21254254479f8c5611cc21b477d8e6a1812376c4df09d2491c63842f182ae197c0cf81a102860bc466a8c4119d2187c3158cd1089e12541f142f185e2055c32f86ed087e1ddc69c877c8f3b08bc0d7477d8c0e0efc24887b68ddb055c346c65f0eea0c9632f86890c3d0bc6178819f0342050c6638157188233a432f868d19a20c94630468d892a1a3435dc44907c50c9602383248d1b29bc1924495879a0f1c1e883bf09be13944844325803630aa178c19f0342050c66a8325085a067c0d0814305e233346638157092a08bc66286818cbe0bba24ac19f0342050c23c81a5033e2cf41058c2b04ae02ca192c19f0342050c66a82f1198e113c6688325033e06840a18ccd034a12541148b3d041630ac12b825f0166126c6724495833e06840a18157089e334431584490cbe069430c83d10d2a1b8424a84290d02015c5994681834a06844768055134112560cf81a10286069400d8c2b092a082c12b849b016512560d281a100ae016445f88c3040e1adc45e42f1833e06840a18cd502ae0bc42278cd10c56471a192c44910dd0bc60cf81a1028633540ab81b718961eac672842d034a067c23c8494836f0f341df82fd0581055e0cf81a10286055c1788cc682af067c0d0814302ae333433181b704ae08841148241243a33120dbc19f0342050c0ab8ccd0cc61f4430383bf036e1ecc5d48bf519e606940d1832504f602d411082270d82335400086850d0e1f0c58f844f02723342192c19f0342050c6158157199a3394192819f0342050c0db8ced158633ca192c4790902314c66a42f1833e06840a18157199a069400d8c2b008a2edc0cf81a10286055c6668663008a33cc0db8ced18b633941138257158506de0cf81a10286055c66681b705e20a0413d8c2b0036331a178c19f0342050c0ab8ccd0cc6181c1df8ce50f6a0bc41928cab044a1a0466a84450d1a242a340c19f0342050c6728607077e1ed417891ad064b067c0d0814302ae33345d48bf519e606946298cd5064a12562408b8c864b06940d08911173e2d3c4ed875900a601545ce8ab70d1e2e12178c3bf033e06840a18cf3079a0f1c1e882f118561fec0cf81a10286055c666849318a50bc61df81b707a2022469c828e836f067c0d0814302ae33343318227008a061661580191921055e0db865d103a067c0d0814302ae06140db8cf30c2a181c1e683c70c1e0efc3c98ce905e233b43d9874f064a338439a86ed17990c9632e832485e306dc387819f0342050c67483c70c1e1e4c0c28cf302ae197434e8bdd0c2a0f341e882f1092a240c36082950dae33843a986bb040e34e4177861f198e080c662868114cd1aee0cf8195034628dc4b18b5f16c22d741c585cf0efa1ea4186882a892b067c0d0814319d2197430a83cd078e183c1e883bf1a7233fc17791c50c3e331c66d8cc519c2080c31581dd19a214442728a8e85e3067c0d081430cba0f341e88d3905de47146638cc519c2080c0ee8a70830b0f1c30782f10f260612178c1b7043b) (ReplayFast.packedGroup 6 0x181c1df819f0342055c1e780b713961d643f787b50d3a18541e680d30d72207441789e48233068405b89cb06b21ef4086819f131e0dfc0d1893502ae18541e681950f0a220c446888f11223094180830d060a26fc24a89b91a221fbc2e787a510ca1c3c29b8cfd0e9d04360d080b71396067c4c7837f034624d40d288c902ae18540ca85f90bde12ac25884a50d56226c4ed86870ce61a0c1e789a301a61e144478c2506120c04186899b137e12543258ade81a7055c303819f03420efc3aa875901771fbc35987b4816f055c0d2819f01a632dc08c88df02a605f408683a3065a345424a853d01760f3c65d88791112222c93887cf2446043c0a58019016d02ee0ab80d3196e04640a9817d021a345424a853d033e06841c087ef06fa284c1bd8a2b0652069446f83570c0e065430c817f113612c411b86130d1e1a2c52280550b520ea44398a61108e219405d845708fe02242138a490d7a12721d4c1a5033e237c258860707a20efc36a83ed0c721a744fc83838f6a074c8e38288846f12c402982351026298405f417f833e069446f860703420efc341867d0d6a1a1452280870f6a01548e38c0482fb06940cf815701a6046446f81a10f821ef444d8a5b0d061a14522808700aa2f620acc6b50eea1ed20a9c1a5033e055c069811911be0a8c44d81a1053627f4309410d833e055c069811906ae32dc0ca81a1078e183c08685e70bda14c429b853d0a762954528849514821c8468787ef184a31cc3aa8cb30dee1e4a086c19f02ae034c08c8cb703420434180830d060a28ac24a8a251a221fbc0a783cf197632cc43c888d110622440a985c914aa1c944158b831135054e0d2819f02ae034c08c88df032a219425887a511361c3c415414f878e183c37c814d98961e4a086c1a5033e055c069811911be0d5c65b8195106230948f183b7108a48f444791b724c634340868bbd029a054c41a814f2445054e0ab80d30232067c4fc8a41034a237c1ab861907a217940a986d1113619343708159079e1e140bf86b30d6a292c5244159834a067c0ab80d30232237c65b81a10d0a1a0c3098a4500a61f7c5da845882a71794044819f02ae034c08c81a511be181c0d08619077e1a742418a49093a109c33083fb14aa17243f787b50eea0c94522805508ad05360ca80d306ae478c0868c25111e20c491e87cf034a067c0ab811911be181c0d083bf02a602ec2f2805300aa184c355868f0d0e0f3c44d878507da1d540bf869d0f6904360d2819f02ae034c08c88df06ae068425584b10d56226c3418687079e184c0298a4681a7055c0d2819f032a068430c83d1034628dc4b18905029a04340698159092a1efc29e82370c52310447887ef0716279c5ad817d0c6a1f420a9c831106a1f3c0a980ba846f068c4b18159092a14f43df80d3029a0694482819f146e055c0ca823716b60a8c25889e702f205d44164237833e28dc0ab8607034218641e883bf046e0e2c1c387ef15a61ad4370835d91ce1ed211bc1a312c6056424a853d0f7e034c086814d034a24140ca81a10c320f440be86350dc208dc61283a9111e2acc0298c17010e1a0c1e785ab0f0d08de0d1896302b2125429e87bf021a05340d28905033e28dc0ab819503420a6c14a8ab315a6054434386b5079e2d243f785ab0f0e12ac2e785a482fb1efc63c874516be22043428c2505362aca0acc0d3021a05340d289050346055c30a83cd032a0e0c0ac8be30ea618d43f18b5b10ce1fea0acc1570706034c086814d034a24140d18963033e28dc0ca81a10c52310447887ef0f7605645ad82a313ce30942f68537111e2d643c386f716bd0566314874681a704340a681a5120a068c4b1819f146e055c0ca81a107660c04186830505e212545898d110fde173c0ac86f90df60f3c5ac85ab0a6e034c3c383ef111a014c02a886515661aac258868716b505660d18963061a125418082f1061229fc1d78615079a0f1c307886714da2d6c3c9835d079d04360d189630c2a0f1c30786e302b22d7c3c9810d06020c341788a6d092904361e3860f0dc605645af87930cbe068c4b18615021a033c0698b592346146a086c1a5120a0434559829b029a068c4b18157032a05f42fa85ed0a7a1f7c24a87f307060eda0bec1a5120a043455980530536068c4b1817d0bde20e20bec1a5120a068c4b1810d1566014c0a6924282b30694482810d1566014c14d81a312c6067c51b81570b5605f424a853d061a0564067889302ea27aa0acc17d092a1b945ac86e71626068c4b1830d02b20694482810d1566014c14d86e3029a055c30a83cd078e183c174851b034e0f9411b8b3f1a1a204a0bec6e3034a24140868ab305360d745ad87bd029a068c4b181570c2a0f340ca87530706219c3248a7f167e0c2468683b682b31b8c0d28905021a2acc14d835d16b618541e68b4902b212543a988670c922eec53f4159834a2414255810d1566014c14d86e3029a068c4b1819f146e055c30a83cd078e183c37386e50a7a0c345898b5902b2033c174851b034e0f648eb41598b561ef4449817d19cd0436371814d034a24140d18963033e28dc0ab8615079a0f1c0a883cf0f7a16ac1d483af053e0a8c53f8b5b10ce1a1c24a8b490dce14f42558055162606c417480cf02b2339c3f8817724e204321d4c151079e0d744fe8b5a86bb)))) (q (q (ReplayFast.packedGroup 6 0x53408586b50dc1034e039819f0342260c2cf81a511aa02dc0ab8cd3061a14f43df819501a61fbc2e280d5145a05e40bd814d095612c42528a2f147228c434386831512184c3e28a0906c21e141c492e8829b055c039819f03421fbc0bd85c51306167c05b8cd30a7a1efc0ca83c70c1e21944468879029a1f120bdc3c70c1e1d543c98cb082f3067c0d288d5032a18d4326817a81ab12bc06a40d380e6067c0d089830b3e069446a80b702ae334c186853d0f7e065406981790c6a042c0bdc8431471042e30383bf021505e60cf81a11306069446a81950c320f440bc8a390dc2335c06a4179832a053e25880d59a1217f2069c19f02ae01cc66980b70c0e0f341e883bf0bd215742ac85c30b8228c451a80d5022228e40a787b70f6a281c393865f0eea0bbc192820314de034c0ec414f833e06844c181a511aa0c3429e869d07da342443a41118c320f4435986e081ab067c2f48607077e18d406a86d51472042e36b835c81ab067c2af81a11306167c1e3860f10d62c9c43c87c511ce1e4a05bc07302ae18541e681a5033e06540d081a3016e046c2cf811d11aa251c51d810b022220dc3a98867145a18d406a8a3919d614ec3e08ccf10e6343443283010b8a340c1784111821601cc0ab80b70236067c08e8a3b0b3e068430c83d10dc618a462088f109ea1fbc3e285c519620d943c38883112204441d28ceb0f4e192c34e86e082231b8c05b815700e6047408d819f147613d43e283650b3e1e1c445923d110622440d08629188223c43f78cb10b8a042c0d288d50c2a0f3408883a30f4a1c3c3a886350c96035436a8a3882231b8c05b815700e6047408d819f147613d43e283650b3e1e1c447888d034218a462088f10fde1eec0858195184a04441c282f082231eec314819f0346251c0d288d50c2a06541e883bf1a1a309451683890c9e28240e987f70512198c56f410b80e6055c05b811b033e047451d81a3128e167c0d089f102161b8c3148c4111e213d43f787c519620d943c3888924e2044451986fb143a034464787dd152d042e0ab8073016e04740cf811b034a235414f8a3b0c2a0f340d0875301aa042c05f805300aa184c517867b2389042e0cf81a511aa0f3430a875301aa18d40d18947053e0c2430787db14c249c441d887302221b545198a390c9228b429d840d2466488a06ac4b1095e28e43248a2c816f01cc0ab8615079a06940d0814f01aa1d4c05b817b19a622fc0858179096212bc4e68649138505e60d281a1117e266414f817d0179042e0d281a1117e266414f8309033e260c1e686150ea618d40ca83c702e605e40bf89cd0f82333c3f1887310ea498c59d810b03ce033c0d382c505d226d20bfc1a503461fea0bec1a5034222fc4cc829f079a18543a986350346298443986d50ff627320bdc3cd0c2a01cc06a87530c6a055c0d2819f0342068c08f897902f61fec4c8417b833e068c0d0815700e6047c49081a511760a7c18484b1199e21cc43a8a61167602f400d81e4816f055c039814f079a185406a87530c6a02dc41b817b034a067c0d088bf1306273415184b1199e21cc530808b017905ee1e6861500e603543a9863502ae06940cf81a10346047c45d8921132226142588ccf0a7649220a9c83f0815053e0cf81a119c6047c4c940b780e618541e681a1016e273c06a8866816f01cc0ab8615079a067c0d0811f132623b44334073816e01cc0ab81a11396069446482a311360a6c4fe89a0823305cc0bd9257021d043629e830d24e5034e303861907a20efc35e87b5051a1274192865f19561112039c1a1034a02dc464819f131e022c039810d034202dc4e58157033e263c1bf81a3126a06944648195078e183c0698755064e1e4c31488f10fde1eec166815281a701cc08681a1016e272c0cf898f06fe06944648615079a065405e8a610232053c24a874f01a627b462089b917ce0d4c1db414f8342069405b88c9021a02f453080731396067c4c7837f034624d40ca87bf061a053a08cc1a1034a02dc464810d017a1f5c4488a611396067c4c7837f034624d40ab870f0232125441680f901f605dc4df89e10f4a1c9c3f7411980e6068405b89cb033e263c1bf819501a604640a7c3b706aa05444d04119834202dc4e581570f822f9c44d865f0cfa187a069c1a3034202dc49a8301060a26fc4dc8d11029d01ce08681a1016e272c0ab819f131e0dfc0d288c902321794069817d0fde05fc05e87d7030e224403941878232034c0d080b713960f3c1ac87bd033e263c1bf81a3126a18541e681950fb2298459383b70f020c34371874f092905fe0be80eb033e06840ab811901a602dc4c78173197d05f60d0819f02ae0f3c08c85a70d5602dc4c781a51192181c1df817f13b605f404689af0d7a1a343da417d816e06841e78119033e17944e583590f7a04344c7837f034624d40d288c9032a05f20bfc1a1016e0f3c08c819f0bca272c1ac87bd021a263c1bf81a3126a06944648195011e05f60c389bf1a22054e24a830d10621f3c05e40d3879e067c0d080b7131e069446489cb02ae181c1df8755065e1d643bd80d30fde276c3da808f0cba207462f8d5f050202ca08cc1a1016e272c1e783590f7a04340cf898f06fe068c49a81a51192055c0ca81190eb21fbc06989db011e17340c38d27137e344424a40d38eaa) (ReplayFast.packedGroup 6 0x3b0c0e68f128233182c30884b507ea0fcc317851482230cd460c410f8b2a17fc2c9410d8b621e4a06ac2a5050d034e133880b046902fe0078251038102f635186d281770a9c1ca81d3050d02de25c8a7b019901ce303819f03420efc0ab80730176047408f80bd0fde035405f85e50bd2170c4c480b7132a0d643c2888b247a034c3da865f0ee9034e0d081a5033e22ec34e86b307da264205bc19f0342055c05e87ef00e602ec08f811d01aa02fc2ae85e90bca02dc0d18921061a069445d87bf032a034c32f83250c3e261c3458613010e015c605845701c6212460283290219034e1e3860f01a503561e3860f0eaa33bc069c7c30f2502fe0cf81a102ae02f43f780b700e602ec08e81a3023e248429e81a511761efc3038195077e034c1d0837d12fa046405f89950f0a223443284ab0962261c4c8867302b102fe05b87bf02ae01cc05d811d023e067c0d181a1124214f406983a1017a1fbc1bd898106fa25f408c8111102a0ca41d281a51176181c0ca83d1077e02fc42f923d021e261c08d86130d0a1a2c4c88d1f01aa1a741c189788237015c11a410f817e067c0d086830cee1a3c08789908233067c0d083c70c1e16742cd8599132a261c4c58677064a1bf43c9410f834206940cf88bb07a20efc06a86d112f21a740e987b90511034e0cf81a102ae02f43f780b700e602ec08e81a3023e248429e81a511761efc30383bf01a621d4087861306aa0a6c08885ef0b3a166c4ca89870d062644368869d064a1ed2088c88f033e06540d085fd0f0a02fc4ca410f834206940cf88bb032a043c2fe84ab0962261c3438990821f067c0d0810e81a702dc0ab8073017604740cf81a30342047c490830d034a22ec3df8195021a184c069810f8b3a166c4ca868f130d034e0ab81a1033e01cc05d811f032a02dc3df811d034a22ec0d18921061a043430980d302a22652086c35505363092069c0b702ae01cc05d811d033e068c0d0811f12420c3429e81a511761efc0ca83590f0a309444682a3053621944c8861309561a1c4c340bd816e055c03980bb023a067c0d181a1023e2484186853d034a22ec3df81950eba17141c080bd132a16741ac8785111a223c4328c25095612c414d898713221a1c30940bd81760e0403985c50eba02dc0ab811d033e068c0d0811f12420c340d288bb0f7e065405e859b130e1a0c34789910c260a8c1aa87e3184a18dc44e89850f4e1e9434f871113120fec4c640bd82ae01cc05d811d023e02fc1c085c50eba1e5405b819f03460684490853d0f7e06541e3883311221e943878711131a02f430a86070a5d02fe0d081a5033e22ec25584b1130e1a0c4c840bd9896243a05dc073033e06840ab80bb0c52310405e811b11e21fbc2e281a511aa167c37180b719a614f43df8195017e112425580550ffe21942b3888d183e1dfc04387c50cf2187a05fc07302ae02f408d819f034202ec3148c4111e21fbc2e2859f016e334c186853d0f7e28bc05f86730c3d02fe0cf81a511aa065451c8ceb029d02f60cf81a102ae02ec3148c4111e21fbc03989830b8e069445f86e3016e334c186853d0f7e065405e80bf139a034c1d5829b133a1a1c34289c511f21f12069c1a1032a334c0d288bf033e260c2e380bf139a0e2c08c84ab029a215c4e240bf854612c408c40bd833e06844c18157017618a462088f10fde0e2c03981a5117e334c05b87bf032a16742cd859902fe1f144e289c9139a1a3c38082a3133a26d41ad80f7021902ee0ab8073017e034c08d81a10b3627142cc89c9034a22fc05d89cd016e334c04581a5034222fc25882a3061a14f430a860f017a1f6c530927110e6488c66780cf0c6e146c1f289c2817f06940d0807302ae034c08d88bf0176273425882a30b8e02dc669830d0a7a1efc0ca8118817706940d0807302ae034c08d88bf0b8e02dc669830d0a7a1efc303819f032a0efc0bf80bb1332043c2fe88650fa61fac4468175133a0a6c05f89c50d0604443e289a30eaa1d5c41a87ef070e1ed435a89a682eb05fc0d08cd3061a14f41e683c70d0a1f1443d89b503620ba40679222817f06940d088bf0536015c05f411182fe0684343868313461e143e2410f80e6055c069811b034202ec4cc81a5117e02dc669830d0f7e067c25584a5095e27144e389c30d0e19344ce811105361fbc1c5817b029902ee0ab8073023605fc0d281a1117e171c05b8cd3061a14f43df8607033e06541df817d095612944e289c70d061f1408787550eae02ea087c11b0342069445f819519a6171c0bf817d0956271434187c50d0e268c14f814d0f0a05d44449271021d05fe0d0859d0b361f1434189c482fb0a7c08cc11902f317f43e980bc829b06940d088bf032a17bc25589c50d0e1a0c4d187c502173094447878481a702dc0ab807319a60c3429e8615034a067c0d0860f11aa260c2cf80d30fde05340bd84ab096228bc51c86870d06184c075836100a6307c2f9924308e648c451940d3833e034c4f881a511aa02dc03981570c0e0efc08584ab0962335c5178a390f6a19cc34187748217334c0cf81a511aa0a7c0d089830b3e0c3429e87bf032a0f1c3078d09111e21d42fe855f0b8621e451887c50f26035451c88e70221035631c8cce81a7067c0d288d502ae068430c83d101a633ac14d82950c2628243438a2f0956)) (q (ReplayFast.packedGroup 6 0x10453d44b19e3a13c4745445f9cee13c475a440d871a0f5a1d0c45f07410e1e0fb81d686fb3b1c2788e7886a30df41c340d381aa12c4069800d0b8a173c1b485c30a52186c001804110d20afc15e82f3049611bc298830707c210141ff84b9010e038420c8032860f03d426d87cb0b221da436f869684970e342f94181883a100208dc36b02d9034e258836901aa06042588385057a0bcc17b83a305d618dc32582bf14f600f4191862107b216ac28e85290496244c06985f904ae47d40d640d381a6093425483fe81a7183c2cb851d05ee0bac19182f30c421a7429d86db07ae0d4419c85e5081a0f8c2fc82570e3a1c7c1f081d50f7e14e418387990f36129c0ed811b03561cd4069822b18ba20d229dc60f0b81092e3a682bd057e146c26d8591067205b41258c5f18aa308c631873505922c62125c51b09b6186c29d846f0495192e114853123ba30fa2e0c6970b821e2c50d45c18c3a1b042e086968c6f18847638ec31d920c2e1858afa8c271da431b4385807e29ea0c0c0d509620104310846b12360b342b7838503010da62928b7509b1060602082cd0c3a060415f83690c250e161228ba9058e0e1431bc36d0f25184e15f82bd05ee0d3a2fcc20f1dce3b8c57d8ee88beb111c6238a788be70e3c0ec424b8496031c04345ef8bfe180428d45ed8c16184428d45e98c3a1afc33e876c8bcf187436d82730d85179678f82c91d1914ee1c683d706ba0ce429d45cf801a13fc0b280f48b8f122c36c8b6e8b8b068c0d080ec8b8713642018c5709ba13fc5ba85d31036186c0d180ec8b830db4653440d881a3c722d5c4d909ba16b428d441b8a4a106c200453b8b2218042e889b08a63094c12583d68963035429d847f09623c2c2988e8289630e8c25484b0870b0e142358b630d2d12c620083ff0bb214bc29f84b08b530c8c5d445a7835a0f8431e86f08b4b158c217453b88fe3b021f2d2811d4d0ea60fb803687470bec15e40d581aa0ea41d1853b07ca169c27883a509be136429485250b52003426d80f50aa6059430d801d0b4a3a622d4c01d1ce9169e27883a509be3b4473d800d09b2136c07a85290a4a154c0b2861b0b4b10c423c855988320ffa29dc3a309be14ec7858f0106fa085c29ed2171d6914ee272853d1da50f0676384e51d810e8e1d183c1079e137c29d8f1909b214742958f1d1d420bb448f837b1e3d14ee26f84f11d0e136428e852b1d1639d4176891f06f63a321e7c04113810f062ac83a380823b6427883a287530ea429d83cf075214ec2d283c10a3a14ac00e84951d4516961d4853b0b3f1884241453b9db2188476a83c10a5614ec76d459d8aba3b5a2cdc32f22d9166619182be8b2b149420043a981aa0ea422b847f1e123c2c2988e830c423c1c0ee82bd05d604040e8859384be3b822aec01d1d3d14c616486f107c2073431e86211e0d0ea623f8ed282eb16b42da844481ab0ea41c2853102ea0f3c1c28531075205d42ac83a509be1874278801d09b2136c29485251cea003410b80f502ca186c2c8848b0eaa11bc36c86c30d7e15741ce8767040a03522acc3cf0a7b13941cf4175874a137c30e8ed909ca13c47698e7b001a136407a84db0a5214940ad81650c361644245846f0db21b0c35f839d02ea1d9c5d480d581aa1a5a298c3a90a6214f41e783a90a6214f400e85588abb3a942558e948ab318841e0851d092a3a7229eced90c423b5429dc735078214748d882bc8a6f1de434b4495892a2bea298cedb0a33007475145178d921a5a1d2c4df18be13c41d245158922100a258c545095f003407944ab86920afa206c2c91d150fbe597844687db160c1668a7d088d0ea61c2862108d20fb425583ef081a0ea40ee84af079e06b43748643080a0f6c8ca83fc8753137c1d48f06881b137c20644ab87da12c425544f58b5a186a258c3c1095f14ac1cf44ab87da3b4c29583c0895310141f044a5803a3a521f6c3ed08fd125617582bc8907007474e447f89520f02234c4571d75116620f840088af0074748440d87523b4a1f7c4df07523bea1f6c4e507cb3b641e7c01d1d410f0665a83e0876f00747d643b3868e0afa1d7ced1003a3a621d5c5190c12145a1d4c52b09b10e960d181a101e2308a1d1c9c11cf50e0e0208382874311a430d439f803a3a6a1c5c49107130ffc201844315ca111a1c3ce8309e23c2a1b4c3c506d20dac05bc0410c3a110c05b8086870b124498443838c3a0d921bfc47926110df627284e71d110dee2c1891a86cb133c1f185530527112422240d38526034a1b0c7bb0d990d761c68b9a86b315145294357807a2392150c7bf05410566316815886ab197c5d9421b8c622b1a109c21b0425020e01f808280eb0e3c03a4353881e2b6a14bcac903b104662598118817b0a5c05e432d86222e42192c46318250c8656c81d883d309ac0f4430d8cc61bb208fc62b023d0c263308c60860b19946004085801a0212180c31302290bc62e88a5e859b19ac53a42c5808a2a92151c045153d0a7e13d8ae685370d1c1e0414d8cde053205fc62d017d099e1cb8c6a80f70dd403d4237808e2f4a0d8c62d174d061e1cf8b8082ff0124556417d864227620bdc54314d505d61c98b46816b19bc05a4159848200240e24157838200041124151863a04520a7c4b9019905360268444823f118c21b411b9d0a) (q (ReplayFast.packedGroup 6 0x892257c045095d1aee00e86ba930319841f74977803a3b72487cb97083e07dc003890e92e3124c1ff496f80363b2a1f7c04707dd1b4633586d092cf209419940db8332066c06d496589ce2c72367c663218d12b6256840b247e1b3a4b1c55312351e1e593878692bb15948d049198cba1a623afc7970ebd245e176891e8677198c121833b0449244616f81c4921f07545a580349213176c3d7490585be06c2481c6d70ca923e62788cc891eb097478448f18566080a476c0191d950f9e2a983e6888f124c22385531829107620e83fc91cb123c20148bf8cba090457445178586145c385489d89ca11fa44dc561242a1ce2449c01b1d05224600d8e8c911f4684750488d8ac24682440c56321d521e654881c490eb4bfc38548738f6e1db2437c4e725cd21ae00e8fd890cf00647fe485780323b5a3bfc4e7099e1dfc1f14849865e2e2a39fc73f0881211e249840281e303c463648439dba20fe00c8fd2907300647e74837803a3f5a343c6870e5120c600c8fba8eff154c3bf482f9d9220b600c8fbe905700647d8481b80323f32183caab060d205600c8eb8902709ec33482969017139c64647ff80363a623fdc4e525cd1fce00d8ebe8fe3006c77d45778aee1102183cafd25b607b403581d703860a941ca83068fdf126c5cb47eb975e017a3f1c3930f6d1f7e3868705063629a23edc7d30fb33b4c3ebc0191f911f4e00d839e8fa33edc00e90868f9f3edc3e2c0191d8113560ba84d48717199c1c547c380323b223e0c40507f91efe00e908e8f7319ac30f47a5803a3f02172c06b25b60a94172479b8b7e1a5a3ccc0b71b691e1600d8fc68f03098c5aa477f889205323bec52b08011dee00d8fc28ecf14745d0475180363a42237c01b1d4d0ca623783288e9b0b243a3c4f123191cee3148e5c8b4f13c416485a68e5f13c47b6472d83a600d4018841d06011c8622784ee8e2718a43108f128e23098c10744998932123430d44eb8a5a12642014407880e13ac1f046fb8c5243c2377c0191d511bb600c8eb48dbf113c1f146d9816e3722368c58908891b3630e87ab0bd21db424b848b0f16186a142cbd109360a1458291f315ea289a0c0c52703011af61ca82868d77006475d46b980363a221f7c23707dd1ace2498237168119f627392af0cf91aae00e90848d1b006475f46878e5a0e6457743ef96e2124c1f744ed8c5613b233ec4e707c119ee0cc819b01b1170631085c08cf31884314914c8cef139494046738c5a18ac70b464f8c563912325c6290c42399231fc5e1031d18de20280368c0b37e43178dee8bf3077498145f38062168c01b453d89ce14f22f2c4e709ca37822e1c6291f511706314900a8b3f18847164597967621d229ec4e51ee114ee00c8fe68a2f1ccc32144ed8c52188489c44b1858606b2257c61d04f22b2c5d1447591ea00ca1f2c349044905460a880348783034c01843a589e20f8a1c1c2a907ad0d461cd818e84571eac17e40d3822a153c01a40b781a60e9405b822b07062ebc16c835107810e0e200838309b10f0600681d903ae0b04153824b07ae2f9454c8383880a1c4a1a8c0b70a562ebc115800d05b20bdc15c83510a620f5c1c184df09b6003406381f1006200d406f8ae5010d0e0e00680c703e200c406f86bb010d0d4603982f1153108ae5d780b706d20b0c1ec82e90b5604541e383670a560d4416082eb0c6e08ac53d432988ea186a115c001035a076c25480368217174c97b40b78c420f0425880b7095e29ec01e838507060b0c1f28f0b189a31447708eaf09da06bc116822b035a076c0f081d503ae095c17d820f1e1a0ca4197810b259d0f96272853c87830e0c31082c308fe3c2c2d38f06816f2ebc02080b717810e0e76083c107060f92277d28f07bd0e9606982c3074a14e427784df09b2136c295855308d2145c8c9859e8a2f188476c8ed51da23b6c39a81af085e08a422483db259e18fc3bc851689df034c31082c309de14ec241d193090514ee31082c30a7513be06983a50c420b0c7638c311d860da41b08cc91d9214ac39484d909ba100c62b85ad23ed0e960698621058613bc1e083a5232612c2277c0d30a72188416184ef0a7629ec01e8597035a0f840ee84051e0e483c75845979e02169c77e453b9db2169c76a44ef8a723b041f2cebf14f600f41f244b19e0e139478944af9e02139477d445f8c3a0cfc1608395044d0e9676c84e51da50df600685450a8203bc02e803286c30c6c3a9407d8342069403e4307975e0f5a129c149024d02de23583c506e2094c05b41658886174c2c740d5872a017a069c0d501a6137c1d28351001a085c0b285cf09b20f3c1b480f5000614a403280630c360afc15e82f3060d05f630e848b0db21afc3b3869682cb137c1d28351042e0f3c1b084df074a0d4400683c101ea000c03180650c4212bc0be8165020213947838ee106fa10042018c57080a153c8fb861b0e5200bc24b8f0d03aa2d8c39a869723ba190c3bc81a90ddd0df627286211e0e14741d182bd23663c321b0cf0b1e023ad42b1921522ca3c2a1a8c37d06a21dc422f435186a214e431084df09b2136c1c2851d0a56154c258853b18ba3a247808f131dce13bc27591dd045a08ac218842f08f20f6c22583ff0c0a106439d887f1e3e0cbc3b28361025114ee2788e851d0210bc1ed877c8a73) (ReplayFast.packedGroup 6 0x17c41d884ad12ae19ec43d888923be1d143a086390e1e254c35a87b0895b0dd42df89cb0d1e1e4c4fd88e3028e2bdc07985d5134d0cce0ce80e9032e066c450819501b606644908215128e17ec2fb83b5076225643318ba9044a207c1ba8315061e0c444aa8945127e0ccc25685bf0d0a1e4c4a986e30c721b542b58744895b065c0cd8315061e255c33d875911fe36b2199c19b0332065c4908375128e17c41d683a70eaa0b4c4ab80eb10f631dc441811712cd0b4e0cd8199032e24841ba85fb076a0eb41d385bf0d0a05bc4a981170c721b544138332842b0e541c689d081d3036c169875701d20ee41de8b45072a0e341cc89d10bee06640cb8049007e011410a80290dce0334305816f18fe25e44c8897d132e18ec35084ac842b033c2fb85f1075a06640ce81971176037c0708cbd02de234c46d88df0b7a16fc48388d911c203ac6c686eb183a113c27b8acf0f0503a60ca80db05a61d5c1898199033a065c4028215117603a41ba823b07ad03a6169819d0eae065c0cc82151176037c022803f0092001c18989f312fe06f40fc80e892ff06740cb82d30eae233c0cc88bb01be234c189897f0cc608841b587cb02de0ad44fac5bd0f3525fe0cb819d12fe23324f9c219057d26fe46689bb837a25fe0d4899485970de434b423f97d200645f84215842a06541698313057e0b641eb82af0552198c1104215807e0114373802b0052012402682d30eae001c06783b507620eb40cc8197042a0d2411f82b918fe25e44c8897b059625fa11fc19701be03841b581bd197a05bc2de83f309b608fc4ca89bf13e606a44fb89f5137627e24f9ca23144a26ec51049bf9406280450289bb87b627aa4cacc95003230ba11fca1f13fe27cc11f8a4093070abc1548222903f089c11282a906ea0f5a402d21105a50b2e0d4863b0596079c402881e8eaf001c1cb84091386062a373c4c5137d1b96189816b0a0f182408a42d390c20c4c08a854f080108fe0d489e8827700fc11f821e826f08e40fc81c0824b0e5418640db81b63272086c2df137503961ba83d7055a0392074c7cb057d0396157803081b703946a980e918f604940868d5d09d2036a092c0e51aa603a463d800b1a8e139c06d410d803230f40ca81251a8e04340014125882a18bc1fa83ff07ee16d4283849881d303946a982eb242203a46a38007021b006461e925f22ea010c6a68c031996041622785a481d3066c0cb841525560412031c37500c605a2072c2eb0276043409282d305b21b9c072813701d231dc26d4137833606640ca819d032e248444f839716fe030c1eb40e58336065c07284d9193a14740824125821a04ec00382bf024a136c07a836b0dce31da092c13b021a04dc15f838d000e06640ca819d032e14146ae812509ba05ec372836d0dce4be44f888bb02260f5c64e80c3003230f2373d1750dcd04962a98ccb032e066415f832302491b9e61e8019193904de15f826714e61372086c13b000e043415f8c85232228243ee84dd09b64a446ae817b0f2604dc372c199032e19ec070897f132a1b9c4c9467b8336065c8e68944821b04ec0cd819705b20b8415c8d5d0bba161c0868d670cf61d5c07480df09b2253c4ab817b0dca25523abc19b0332065c4908983132a03943ac84d91436265a33dc00724a1177615c84dd09b603a40a1814500862b1209ec37111c504ee09d82c30cf631ea09dc199032e0afc191813b0242332a09dc2bf2322359c50c85dd027a04ec49d80028bbb066c0cc8195033a065c26e84db1436218429f889f12421d5c56285dd0b6e031430d4a19857e321409a84db0b72238c4fd91ea942713f426d493b833606640ce81971242007c45d47578336066449a893b0eae24f2504c00726191036187840c81ab0c3c1f280d52379281e17a82d3057927c607680f30b7205ba4f7c0e5022927b67578efb0ace3c3a137c27f04dd27ae4f589ed0ac6159489649eda26e159c89249eba0b2413c2b0904c93d327a481590230ac240824f4d1d50ace15948554881802e2d3211ec04d0cde08f22fac5f521e640cc2b390e08beb17d42b28561206117d6440903c82eb05d42fa49e78cc62c424f2c04d0cde088a4f1c2df0c6206fa398c2fb0e6127861608ca1057d209e91e882693bf276c86a90db09d23d724edc9db25923d824edc4f109ce43c24ecc2d7057d18fe056863f016127463318226939f131437049cd8b7e05ba4e5c5bf175205ba4e4c5bd02dd271e06f816c938b0d1c024821e9387012400149bf856e03324ddc21b057d26e61ca82ab07ad1eb624b87ac86ef1a543488377136b16dc3c945f58a7e17d24d8c5ad0a7e174430d499b93360fda4d7c41909120ffa4d3c5050b15268e18783150e0d2686766899d80323f0a4cdc3f915ca136a3f3c5d30c351ef61fb83f50a7e2bfa397c417257a19422e6c25d04c643ba073c4e50e5d01de03b80e7161902de02880b6894717343f342e58c620b921bec53f06f90fb633583ec88771ef421d43e58cda0f9205ec4a301790c9633083248273002c09c46d180961b4219dc04906750e6e1cd828e8ddf00743774999818200ec5e8849b015e45e42ee835084df09bc1eb498f80120cb2257c41f0cad0b1616284ae852f18845cb8459083e07dc2ec86570a8614ba13cc279058a01143318296931b00240e14985808a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2433d8d8680c70dac03d402b80ba00b40cd8195033a065c01d806300562284061809b1286081c4a3836b081a01ea015c06304520174023803b000200b40cb83130156030c062809b005200ac3e5811b01c20a740b4816b06e216e40de83f3042208cc1ed8a2d040e282a14ec05d01560c4c06187cb047f037c15f4233980e08bc68042119466081c50840e1941a081c51740ab80ba018c01d802f06d60dc415f402f8bee17c41d883ad033a065c0b4816f019e037c07085bd0b7e234c46d88d911c21bac1af88892392214c16784f703520f6c466802f11ad018e02e803b005a066c0ce819700c6228446783750421018e02e8047007600040168205033606540cb80c3013a08cc1ba8c6f00c6095465e816f065a18b42df87cb07ae0e64075823f129a252c4a88957128e1d6c055423f8052037c0e1423380ba02740cd81971282078e01583fe823716f40b5847701c21f82074c63303810176016819703c603a408d801f005200ac11980df01c206f414e805d047e27fc50182cb07e628041ed8c430032328a165c4bf00e20f14066423f932a08bc11f429d83c6046c121c01f000505b6189850702d908ce0f1811b00562184200411b83c6046c372811b033a065c07488cf03c60c4c0168205000e037c07082cb0176234410388d506d61f2c0b782d30b7a236208dc19d032e001408d88d900ca000a08dc005033a065c07488cf03c60c4c016824311aa0dac3e582b911a60a74430811b11ba08cc2dc85b311a2236c26b88df05a6132446681bd0352342a14ec197033a090c46a802d040a0ae40f183130f9603a400280e1053a234416582d3833a065c46d8449005e07c446b83f307b6310c12e8d208597065c0ce88d3137e233a14ec197033a234c46780bb137d090e0748005033a065c46781e3005a081410388d10176233401a854f0602037c4dd88d2846711240ca89b90f3605b2074c1e3005a0dd40749221042308142f883b1075a06740cb816918ee05bc06780df01c2237c2df88d311b62384375823311aa0e341a78755042108ce37585f107620eb43ad8211a4561e0a0f1c19b033a065c45081e301d30dd403780e90c1605ba0f1c19d032e066c450802d040a17ec1da83b1074e17ac0ca89410422251c103894301760e54154828d050e24fc34e81c705e60f5c1b889450352078c4018af11986225c436832f0f4e0a744ac86b512a508460cb819b033a22841b582b900f601a6034805d000503a60378a6281b7081c4a1407b82d24be400380f280e301c44e4402d81b603a403d8049007e01141088233032e066c0ce88a10dce000401692fd0c1612fc0b78375059500b60cb819b033a2284373802d0b462e4c1e289f502dd08ce10880db00f6011401f8049009a0004074819b033a0e5c59581910bfe180c2eb85e125f605bc97c83c506f2033445c80eb006622cc45788ab0eb6326c6c684291159084606d807b008a00fc024804d01d2066c0cc819d032e248444f839716560644373893d0bfe180c2eb85e1126e033497e893512621a7c15486c51b0610a4497841508ed02ae2148d8c810300c418880e480f708441cb80e901b6065433180811752089c11282a504860f5c18a830f062208cc169807b000e00c203dc12f0336067445988b7115201ec47188ad029a17fc2dc85bf03261c2445880ab0dd222bc2148d8685a7027c5318603032508ce152819b0332067444f809f0b4608ca040c0db042203a40cd8199033a0204121824506660b4c44f4333872e04b40b785ff031d0b4e10882d304ce0ccc050800307a7008c1fe42d3868e036a11ac6210cad08ce562814f07f9020606d866304220e5c07483b507620eb40cd8199032a088c1698081013e08d44928333067610341eb8929062a0c4449c8923035208cc407880303ce18f438b892c86670e5c0c54235813e0e5c11a408181d2036c2f883b507620eb40cd8199032a067444f88a5025a0dac3e5840d062a0c4445488b7114606a4119880f1022200c44581e710f618e445c88b50b7e1a0c4fd808102dd0b4e0cd8199033a0aa4136889f046b04b40c5421181d2036c0cd819d032e22841698663130608d40cd80e90332065c490836b033a228406d81950f96103418a8311128a255449f8333128208441208943095a0f4c31a863d0c7207744a489530046168c5838685026247cc33d92f90e1234ea1e9c19b032e25544a285f70be20ec41e989570cf621ec59c874487a7066c0cc8197124217ec2fb83b5076216fc342816f12a60f4c36a879310da1b8c96144ad8336065c4aa89450bf617c41da83b1095a079c4008803164e21b443d887112ae1a144a944ad8336065c4aa819d11420664490863d0c7225244a980230d0a04c433d92f90e12344a199c19b0332065c490836b033a22842f883b507620eb40d48233101e2044401888b03ce21ec31e8957129216fc011813102dd08d60cd80e90332065c490836b033a22841da83b1075a065402880c1018e01bc3e5840d12820c444a281b1046a24fc40781a9100630bc00d81e285a70ccc0ce80e9032e066c450819501b60664490821513a20aa44a385f70be20ec41d686631752089440f8315061e0c444aa893f095a1d5416989570cf621dc31a863d0c7225244a980230d6a2d4a256c197033625144aa819d11422d2c0cc89210bee) (ReplayFast.packedGroup 6 0x230c0c7825f118e17fc30185d70bc6232446587a9112a2264428884d090a10a44608c9b08ee23141ec84c909e5007e00f8099000501be010802b00c600a40e3880500cb0e5c04485fb076a0e9c2f58199033a02940538043013222f40c788c30bc6232c35282691032213c243402980c600840cc819d032e22ec49d80290136000a014c1990042065c015819d117600a44bc8063018a030c63f8089005a17ec2f58065132201bc42580710c6a01ec37089890d3a121a038c19703320084031893b033a22ec0388081131101c6037884b004206640cb897d0056067445d802912f2018c63f8089005a17ec2fb83b5076217ac20588411676079412f848680df065c0cc80210056018c49d8c7f033a22ec01489790bf617dc1d891df1076027c4c4807100de265c3878723132618f43a1409f8332065c0ce88bb01030274001407b8c6a18f403d4071907600840cc819712fa00ac0ce88bb005225e40318c7f011217ec2fb83a70bd61a94037870f0f522264426848680df102c31a863d1326154497f40658332065c4be85fb0bee0ed41d8863b00ca079412f806e80cb18ec03840638056008401685fb076a06640ce819700ca018c45d8c7f00521b9c4bc89910c7602044c4814f16960abc4be897b013e200c43686d4813f0ed41d881e503ce09741178be8810318ec0ce8197033222ec10285fb0bee02044cb8399249202f4644897d0d3a0aa414640818c7617ec2fb83b50d3e01be92486d280cb019440b8065005600840cc819d032e22ec63f80290192031c4bc806f0c6a18ec31e899100f7264c37085510d5e2b7a037c1990042065c015819d117600a44bc80c718fe00b4102806f0332065c4bc85fb0bee0ed41d881e500e3054c403406f838e1af40e5897c80cb00ac0108199033a065c95a81e311762b14463402b833600840cc8197124200ac031c397158a064c017c5e1080500ae01081990336065c490819d113e028404f89270132030c1cb802d032a00ac4928207125600bc1eb83370006099c1e9402f8332066c010830f125200ac4928311124606a40ce889f032e248404c82f30102000a015c19903360674010889f018200b4102802b07860192015c0210332066c0cb8921033a227c0618397032a29341eb4021805600841cb8195005e0c3c1b883d700c6030c037812b000600841cb802f06e2065418783d700c6030c03d406f832217fc0b7406380e2018c01083710336067401682b9072e065418783d701560394037407180c600840158371025e066c0ce88b3061e17c41d683a70012001c4fd82b905d205a42df88ab0dc6045c45c875b00e21e0a03dc9fb0bfe064a017c06300560084017807b057d02ae153803080f704b403d4081801233e400e8c9480df229c4528207115501a615291e080cb0f2c4c7825480c70084031812b1009018e01083970056063c2ff816b01be05bc017c36b057d00ae0108397005645d40c9402b804200ac1cb86010602056c8ba818a805700148b98069000a00841cb802d040a066c0ca819d010200c445283110176229c10388ab025a1f2c595819100060ad42eb85e100ca010445a86c5116622bc45686a30852360a010c02f033a065c0cd8063114200ac0108009065a02ac4a082af0f96059c0cd819700c60084004802d040a0cb40ce88a101562504157819506ea0f5c1cc89590f96251c07089430056472c0f6806f12a21d748c892091a82097463340ab804200240cb819b00c600ac0168205023604c44a380ab01b5046e1148021001200b4196819d032e066c03188a1005606540de837101c2250c1038131128d0086015802106e23212055c11b01750086016802b00c6065c0cd8205026602ac4a08021026200b40158063032e066c102813301562504010819d114206544a382071286038418881678c6e25242d1811b80de4822055c37504a900860cb819b033a2284010893f00462524003800b00020654119816702c20dac1b88947028e251410381a9128631d408d8b4b12a61314055894f13620ff2055c19d032e066c45083db09ce252c68585850155059e0cd8197033a22840118949000e27ec5868166826706740cb819b00c6228401683c5055e0aa44a08943040e251c099800b000e008c4fd8233161a25240b3c5b912960f6c4a74133826200aa031c0630056001c098823f00c5046e1da83b10c762c242cb81e681c30e541c140ab897e11da031c02f0626018c0b8811480c700ac642802f0626018a038c883104a0cc2037c1330005018e28388e280bb0e3417e402f8ee200ae0ce819700ba00ac0178063242201bc06088cf06ea05b2037c02b00c648443724063805e00ac02e802d040a066c0ce81971142250403780c306ea05a48d28254805f00ac02e819b033a065c114802f06e2018c45080c1242205a2031c37101be271c0b485bd053100be0158a7b00560384031802b00e2059c121802e80e31824180806380560174016819b033a065c45089450186018c4a3820712860e545a58071023616e42de894f0156252a08dc02b01c102ae0cb819b06f2255c1af88831116216442280ab01c32a3400140ab8892065c0cd837912ae25342fd85f10bd6059c2d9844112a210a43ad8c830ad2139c22a4071832e066c4a6819d114206540388c7702de0f5c4a5844112a216e42df83150852)) (q (ReplayFast.packedGroup 6 0x1f6908807c833718641e8826880fb181c307832300e6067c0d08193027e164403e8af7016a066c1e883bf046e08fa0cdc0b505820afc0398615034a068c0e9819b07f600e203ec323033e068409f86070c1e01cc2c8807900fa00641afc2371855066e26c85ab08061c0c21e861e80fb0c8c0cf81a1027e181c30780730b2201e403e832f0032066a03ec07d00f1064e0398607033e0684307858f0326162a1abc01d1a510cce00e8bfd05460342181c079033e068c07e810312950b2e03c829d846e0662119c0191855066e11b8c68833300646224169803230fa095c01918d103c600c807881a300645f5407d803208dc61f4079848601e4654807d089206940d08ca5089e2fcc043825101e101e6330807880fb01e403e8661195101f603e865f00f301e440e8cb880fb109c03e811b193e01e465c819f034204bc1b180df17e6050400080d100fa0d8c0398323041a327a068c22f192e18c4488407d80fa32fc21785530ace066c648407d80f2304465c40798dc603440958bf3046601e401f824500f901e60958bf30dc603441198079008200f40d281a10236021c0b48c91195211240d180ef09be1694657819907c632920b4c12b17e61b8c068823300f200ec61383cd078e05a41744233879a0f1c006869a80f306940d0807900fa08cc652412b8256309c14e8409053a03441618c9f0f3a2a8c64b429d8256309c11b8c6d0dc6034402882c30c2a06940d086190c1e32a41218ca50a3611dc278844f231a24344ea8c9100a605fc08d8ab484d31a6434b86210dc106de295873082d3069c0db412b8256001c54c812b09be001c0d281a3027205a4652412b81a21b8c1e683c705d22aac0954219833e068414e41338082054a078c245026503461998c6d01e21b8c30a860f0486146c13480d1184e067c095808b04322aba068c0f104861b8c30a86190c1e0c0c028833318da146c16580d1046e11da068c1a103462c544ea80d112d10b2e3718243194a03c4181833318da1854307851b04d206841e383bf0892113c02a8057195226dc4cf80470cc20b242228c970aa6090438c8caf0596274c1a782be8667001c2e240f1848632940d081a309be13c4078430397e6090c652803b05a7001403c42cf800a01f2157c19f03420aba165c585011d0abe021813e812f011404b429d8b0a012c0a04269834a06840d188fd118a03444584243834a068c09c423388ca046a0dbcaaf025506ce47391bd03660f944fe8349012e18541e683d1077e471c121828f04d206dc1198a770dea1d4a134c3bf07f60c144f04243a38e46f41f283490cda09ec16082fb0d164a8a11fc491051d06ce0d98621238d08ce04b866d07a20efc113876f0f560a3a10cc2c9144506ce04b86150c0e18640d9840107fe0d248de807304f612742c18d390a5d06ce0d281a3036600e2108c01d1a4506ce1e681a507a2068c5f64097812e471c0cf88e717be06941518615079a0f440d1813903660024003820300720fec31485aa812f025c0d991c6812f08dc1a480968367239c0d2819f05460f341e881a30062080c0d983e483cf0d2416041918902460a048c4e70999023e0cf81a1032102360d2819f0342023c479808d1552014c4d4408d811a0244521407f8c561a6203cc1a5034201f403c807e83cb06940d08133010d078e303860f009220342c841a98cda086413d92a2833b046c043419b833e06840248140833306840d185031539065e23188548327012c09f4167a37604ba04bc0010c0e067c0d0860f00e604fc2c6408f834a067c0b3808f03260164467809711d1064e0d2819f034222f404b88ba811f067c0d08057011e01544bd4167832601540b34193834a068447580591185046e0998aab0235064602181408317006462441718902098c5614167833e06844d5808d1311046e099811b0d0204be30383c70c1e0efc0b3411b823604cc0b8816d025d05c608d8133003634dc0b6c65d05dd05ae0d2819f093602ba097c1a5033e0f441df828918b2010c056411b8266181c1e3860f077e046c097804305de197c0b3c34f0b2201ca08dc12b07a20efc34e8289034a067c056811a826719c41e883c704aa06940d0813304520f441e38255000200ec0b381a50346486c0184169895200ca0b3cc310032325a0adcc45003232920a9c1a5034204ce002807e8263181c0cf81a10c1e050409f834d0b1504be08d812b803604aa096c6190c1e0c0a095c0191931046e61380e5803a30da070c1a5034600ca06fc0730c2a181c0cf83c70c320efc070407980f2112406f40e186ae0d3a06fc1a5034611d206dc5090a1a186a069c393069d031e18e80d6817b07ac0eb40bb8bb214ba038c071022902ae5a58038814f0bec052c1d7054e0762050c65f2545027e0f8827103a9026e13981d5056a2dba04cc6c1092e1eca040c7b7159a176c26e407b86320af2038c5450a961362037c54b13dd01962a1836080c71d4c10e86e0805b189c5ca402b8a7e16dc30d4029807a01042c84025872a0e3c160402186e61e4a00fc02b00c600a400f8021004a000c05280a7144e100a010c02b062600a41cb806f05fa0084003818106010086014839700560c4c031806f033a00840cc802d003e45d417e870f011217ec2fb85f1074e17ac001803501a602940538043008e019406788bd144e) (q (ReplayFast.packedGroup 6 0x62e0148530830b00a42854111805204420bfc029048d05e6014835c82ef00a4124416b80522e1a0b4c0291831059e014821a82b700a45bc41538052084a099c029158101d60148074826300a41a9412f80522d02096c0290641017e014805e825700a443f411b805215f2084c02910f903fe014882081f700a443140f9805247da078c0290ff903be014861a81cb00a41eb40e18052100c2e98c5709b20da427a40df85d602b628e8afa811b00a424784910c3616dc04640978052118c315883d07e200042098411081e0c941c583090c3616c4046c6910d320ac4583407d8926283a03cc0290b5a144c2958c570fce100a014c243005101ce3158463141e00041fa405788c6198434840538a564a5a018d31110b900a6018840501c200c42028079034a068c01c8009000e076c00c802900a611ac11b8beb184630c40e6930318be247461f402d801200b2029c619034a183c0148477000a068c0198405006300c41ea8028806300a40298c0901e2311401d82cb00620b3a029c60f0c32014c01440558a0a0b84386405380a20b2c23b4031825a046a014c0790062066411b8031005201e40d281a1034603c462280970236021c0398c0901ee014c02b805500b2229202bc1a50342068c029892500ae227a039c031034a06840438073181100c603c8019005200c4368835f011a01f4028802900621b4403c81a5033e06540d083d1077e068c0568001008e2f6c06f80e501f603bc07c8c23050e052c4628933131627544d6810902ee1144229829502f103ee30a83c70c1e068c289851105c227c207cc0790c2a181c0cf81a1034603bc611814b1266262c07c80fb137a277417d852e81cb06840d184df178603bc61140df8cd606940d1858315da10fc1fd8032815b00a401882cd015a08dc62740ad806200a433584450aa6110c03c808d07a20efc11b8491051a007461b81d905f6060c631408f83b64c0a046c029006201340d9407d806201f4078823717d501f60998031805201e40d281a1006201f40478bf5010e023408d408f805202b403e80290236197c0d281a1010e01e400e801917fa2fac157808f050a1da40cd408d812e08ca03ec031005202342278cd500fa02b60cf81a10092185c098408d805201e404680970236014c07b807380e6037a029c1a10346014c497408d80f200a40188019033e0684615808d015a01241a6813e815b01e408d8c3f003a30dc5558053186203dc11780de80a706940d1895b00a622b2046c079033e06840d1898701ee24ba039c1a5033e0684039898700a62362039c1a5033e068402c8057117500c60148073012e00c403ec1a50342046c0438079003a068c6a78c0b1a522aac683822f01be03dc0c24031834a06840148073012e046c0438079003a045c30c83d100622ff468e844f032608bc67d80090cbe18b4016869502ce1b82018c1a5034200a403980970236021c30a819f0c1e00c40578479085a113c21889a50aa6158c60784db2422146a018caab000200a40398097034a068c018803303b610141e88001034a068408d808700520f341e383bf134a1f945fb8c17039a06b45f782c30b8901ce03c8019003a06940d18c3718922aac03980010066101403e87e517d501f601f81e480e701e400c801d186e00a40a98beb134a2aac6188c5f0e9a48446114029805201f40468073015a039403c81a5033e0cca072c03f05a502b60d281a1033a3012046c073011a04bc03e8079034a067c05682a301ca007466340e580e60234097807d015a06940cf82a30c0e183c2c880e50256056c303860f0b2201e40d1801d1a5e17d48b280ff12d5056e0d2819f054601e41e683bf09ba00741818d430a56159c17e8b28825701f4039808d025e02b40d2819f05460d5c03c40e580f2113c1ab40ad80f202b4227818a815b01e40c586070c1e164403c819f034602b40788c2b0ace291407b896a815b04ac03c408d80e601f401486070c320f441df817f0236353c22780ad01ca30fc146849d011903960bf8d4f06c6023a056c0ad008605aa056c02902fe078a039c02900e601e40cf81a1015a05fc02581410aa6056c072816882b735a41df8d591716358c0ad82fb046e4bcc0ec415b80f2007468e40ad846e02b2072c04716a102b6014807902d201cc303860f029a2bdc2a9858f00f200646348607077e12443da8c5901ca06dc5c58c6280fb00a46a48079034a067c0ad82a3042100a60148205034a067c056812f1ada03c403e8c44830b061445240df834a067c0d08a0112f6015446740ad80f20a74014c20500e606940cf802901be04bc07882191892010c57c80ac84330814097811b089e064c10c808f047f154c9014219845e01e46188aab01c9064e03c819f034618320c2c1a10346249402a895a81bf00a411b80df0922014410283c70c1e0f44330881d05de1e4c12a819a81bf03c433086070c1e110c21f804b0b1e081403c83c7077e08641a782bf0586007461b8aab0f3a30c2068c22f22dd00a6078802917d608140d2819f046e04bc605807d8086023c0578553235900a610286070c1e037c01482d280e701e4303860f064601cc03e8029030a0abc068832300e6064c0c28219055e154c0ad9203031601e20f1c16900f10616191807300fa00040f186070c1e01e42c8804702d201e40c2832f0255) (ReplayFast.packedGroup 6 0x1c4a276c6bd0cf213b48ba87210c951af630e85c107de1c4a2e0c0190b8111b6273928088bf1874024845f07610fce008846d07e50e3e16192d707a9037e27b80df01c10d7e1c7835e862f0c4418b82bc8d6b197431088ee8d5b07d40ea46a1862601ea34fc22101e20afa34dd2eb008600f46dd46958e6a1c6a214c3e508511a1691a82bd05e60392341c2c10eea0afc1b9830f01c919ee623844508ce03ba100c20101c9165620885948ce34b9c85946578cae4a5a31cc63901ad195e28e92828c830bac3204649803a1ffa31dc8391db1063600d8eb0805f2a04017818c8c730c744eb447188e20fca31bc5d90232127230dc01d1fa917a600c8fea8bab187436385d50e4e337a0cdc3ff080615042f4819b19bd17a62ed85d10bd1186600d8fc48c2f07747d946158c5a4242309c01d1f3d183e2b187188c1b006476745a588921692303c0191fd1180600c8eee8bf715bc07745498e0e1c342a492fe8a131cd45bd8afa80c70f0c1e2864900c5070e0e182be8853002c94b8415023210a41ff43838cd60e0a247c6290a111036248848e87cb10541f243ed80161032173c62507d9059e1738166812f198404b40578c56015a03ec04700f904de00481368b5f0cd44ec430780120c1a1b1c31106c511462d7845086a7151c1a945f78b62184a2f8c26b08a517ae5b181d48bc7002440645e1873a21ca2eec28b0552257c14745d58bb2176c36340cd819a00ca293c22f2629130e2a084c301dd05ae29380ee819b03bc2a280cd056605aa15bc2b7139d173600e8e328b9700746fd45c5a07600747d545bf8bb61f8a23bc6090c2211da2dec2b10dc116d62d7858d0c0611da2d9c01920090e8e29583fc84970e8c17d824a81a71eac06945ab83ce035606a84aa876301241a38bb9076208922d1c2d505b603922d0c58725de46441a5920b0e024b4407583990cca33fc04044d58cd6160c21f448f809a19bc2958aed0d0e0b3c2b784d4859f14ac24782cf0801165e0238192863301340d9c66109ae0c2419281b3012d01be18c806e8afb0104920417f81ca05fc0dec1f9037901d63168ba900ea0b1a1a2c34501c9104e1a383d687a316140258441091e122426d84dd028214fc2dc80ee8263123c244801501b60f4409883f88493104c124456b8eba1ab21a8c0af06a202c21e6c629079915a602d83e3029230b22a8c5511e6a3fb427390028aa3154479784f11fcd154627484e51e55153e21f84430096163a2a6c001006514c625087bb0b9614c22a5c7bb2571150e1cb80e48a631684299885f108a1fa2289c25f04ca3a52288d095213213948484295803a3a5a073c0e7052a446203bc37100ed14361648cc888b7116c077450ba5c20b740e1c1c3057914263c887048a0f10fc0db840289ef092c15e44d7891249e2125c2c1014b0d9c12580a509ad13d616c92348333011c0cc44f38a5213ec07744d7975e0392166c7690599134e17d920a8493189420083ff0492189421440bb880202ec1ff42cb892e0b2a1f2d29707ca0ffa262c5b90a2112b617082bc89330b741d1448780323f92242c0191fb111d600c8fd4817b0bcc05e4473808e1dca053ca0707460bec05382c106660762232c52b01c111562018c570ba606ce2d681b2826b0dac09a89cc88a7198c3e444518ba612cc077443d8a9a1d3a214c5d904211096312800b08b2109421b8b970a7e16d42ec824901dd1086209877c83870e340e281c3062204ca206c633060d102e33589748233046493c43f780e2152c180807a850f0ee41e2828687eb0d241ebc2bf07ae0b021f6d26d24ee104c1f2c5d907a10f6e117820a87af0c3c05a80e3168a017a1eac2b925450f4e2318fe687a300541fa83f70966036a1e6c6950d321e441d04391809a06620a0c141072205121c5c6c307161afa1e3c6211ccd05d62c2817509b90efe2958ffa82eb18742c2804b02e9038607084dc81f3100c62b80f8876b13740bac17509b50ec615f8be100bd0eb6024920b01aa0eca1d3c6c708061e548e943a1856a0c44072439d86861ddc1cc82c087270aa4066438b873a1eca1c4c43f0882187400083f8863f18948cb8c0d063e499c9364383892210fc8dd846708ba19fc20183ff0f5a15040774375871a03921b1c38d02650d7e1b680e4805300a495b435d8a0a13621abc2b50c9a2c1a1a9c5b5097603ba1a6ced30b9a4322199c367071e0392074c01703aa075c44080e9072a08620d1c04903450ca636b925a864318749344303878a0ee4112821f0cd20a3a172c62112050b4e3b2820f0f2a095c40442cf8a9a12d407742cd89a61c32165c48b01dd0abe23983f8853b321c85090b909e23d42073c0e7220213a47b442958a7a4412146c01d1e6909be2c3920b0bba4642134c347058107d60f881f501c90926259842107e9091e2ec83f509660842085c4d902161372121c005005a07fc598823d883e00d20b3c01302cd08de1e1831713e108ce33583ee8437086c26c410d896a130418240298052043210dc0291335086601487ea842700a4137421180521ef206dc02901b500ae014802a83cb00a44dc4175805205d20f1c0290479035601480d4836f00a44d841b38052324a0d2c0290651068e0148812834300a4172419f80520e220cec0290931066e01486cc833300a41f6419580520e820c9c0290715)))) (q (q (ReplayFast.packedGroup 6 0xca1f9c00b082a1f82063c5250a5210541e980ef07e6032428180c702710f4e00884fb08e10b1624586650ed60b1435f4309881e0c241f8438b881e30ec184c4b324f105ae296816a84a7094c07a41b788c2116a08ac38b0cc219ec22184890ae901ee180807b0229065e31086dd24d1064e330809708c6135c0db8309087e00041fd8196821b197c1c7406387a6018c08684910b2e064c28a851d259616b47cf80191d5516b65d08ef900323fc20c9c04b0325163e40a8fac87a7018c28a851d07a61342247c6ed1f510f4e24886670aa610fc24888fa870700641b0c01b1fa50a1e00c8fb680c7124403183ff0cce10fc202844907be0f4a069c62d060d018e03183830c5a0c1c2cb87da80c7018c1c18193009614542e8804d050e19d428a810d0922199c1ff854119be187c0698a1b091e1afa069c2c1057a034c1b0872a891f0bd40f285d4850f04340c983830a2a174424883ff0a82013433385970872286c3638287049614ba21cc2c106ce0af2031c10d0326012c1c185150ba2163c2d885ad0c1612441ff85410872013402086670c521a4434c86db04aa018c24743d387060f4a2bac57b0bf50f4e2ba810d0922199c1e9843f0a2a17442a785ad012e3f9a1e9c3d30aeb165c1c1857508c618022bac383021a1244333859715ee110c21f804b0aa614542e8854f0b5a025c8278eef226e44040b9832f02510e0e08684910cce0ffc28a85410a5614a41c5843f0ade0e0c077438b88ce1174077438389820e2a086c49107fe14542a083830b0615fc2ba80ef021a14ba262c4c51c251af670f84e51c2d1a7e00d8eee8ce70b0c0d681db03ae075417b82710b45193e311815b250e0bcc17b80e50b460afc1b6870c8c970b8415f43338012070213ec33f01c909b686f856121a9017e136827d00be0ccc4c2463f8036370a19ac33506de08820b4c0e502d218fa0dec009047206f231fc045018618fa100c3170401179630e83350d3d1706135833501c91256055861d05de37a430e82ef0156115470c84950a423884125801d1c25125605586730b8218741778455237e3862032c2c1057a1dac032872a88ab02ac30e82ef0b82192c2f28e130496388432784950a3a115426e464f8156092c71085c10c96136428e84948bcb187417780ab2525170605586290c3a0bbc70f40ab815617043148df90496007471845c1815618ac1258703015622742e084651be51706055889d003a092c2328e2a815702a431583c70156170444e8e4a8b8318ac44e8def0a4200747138495a36613da055c0a90c521b4c7378df9015648442f292e6815718a4374861d07de394c02192171c1902a6055862b0c520f1c327873b0152170420080bb0a8a1252321c4f10a19170672f8735080a190a054c1db03ba38ac0ea84f705d637cc2e084010806101455c8ddb015248422e0c0ad1cbd12560d681cd0586376c00380ec81af00746f940ab878e038405584db01ae182c31a81a7092a1564292862908a212dc01a831704060ef4156870713c113fe0d78431085e08a423c84490d2e0b1626083fe81af0f1c07080ab058a136c2a985290a4a1474077811b0ae6035c27f82eb096312c415e44ff8c52170427f801d0b9b2bec6fc40d78c52077406b84ff0b8318a42e08afb1ce11706314891f15f61b446fc82850dd113fe57d8e3081af0bac27b82c11bd638041918103025100d620c83ff097200e401a86a101ad12560708525078e02ac1628495033a037c31486ea892b038429485250ab203ba162c4db0a5214946fd85c11bf6154c2b8856f0ae639cc72a8e0f0b9a00646e58285058a39b471f8133865e10c43b286a5041d02ae1e3863501c2137c0998dfb0d7a244c27f85b707ee17343158e4b09ee0bdc25483ff092a02ac0ea44959bf607c40fa8a4d0d2e2d9c14284948d7b37ec29485250b8303bc20c83ff033a125600c8dca826703841e381330a3a137c24a82c319910d8e1b1869682670f1c07086290c6a1b4c6fc801d1c6213dc17984df07c60f84224840507fe04cc0ed81d5169600d401c80d7800e035a099c6290dea394c09984b1057d04ce1ff84f705e60bdc17885290a4a1474315862905721af401580ef0b8213fc5268133258a039435682a900711af61ff84f705d60bdc2f6848b0972001c7358035123e07c43428e708b8311e434b8a890d5a162419b8e7116ee38322cfc2bf0582278418783b905d10f1e3108df5078e00742cf43c78c42092c6fa83c70e12170431086bd1cd213dc17982f70496187400c8dc5050a027c04080e50f1a2ec2384c4ed0ff618843158e468e0f17dc34b470581ca1a143c683d484eb0cd4022845301c902ce13a80b2876b01341da47039c4e1c0600e8dee8deb18741f786eb8dd237e207cc0f90e511ba600c8dc8815300640548dc2898b006c6dc40ed81e603b45ba84c48dcb14a427e80ee8daf168c34246d38c5218ac72446d19cd62bec73640eb85821dd4075866516e516261dc83c506721a0c0758665010101de000834b23221b442c4807702891af627b82fb1cce0bac6fa86bd1cc6247c28e85210da51b5628e891e8d7b37d414286bc8d8b286c36240998c3a039404d827303aa0e8404c46d381c23962366c2fb15051b165a184028d870b6464246bd80323712325c61d0c420bbc70d45c18c423962276c4ed0b82) (ReplayFast.packedGroup 6 0x40ca2e2d1a1207116b605c8531035e40bc4d2889d207114c60d78531206506be1e181ae8b271334216844909be30ea2a3c5ad1d710ede7918de70a5a3a3a0d7c6130a8e164c11383b70ac2480c00e801b035d16b68ba8e108b27184c2a389a5113a18022a3c5930a63119400f43f9a30e0fe200fc01f078718ac06a430b8a060fca123c62f01a9042e31587f681ab002c94b8415048e0ffa00fc54701aa042c113801f113640f2121c38d069e0f0c17e401f86160354085822704860edc141840504121584901801f1c1a006c254d1751d690a0e3658400803f15849018629095207748c9828305860af436e82911a562c7400f85308953382400d91751d61090e113824306570a4423c8b968487090c19581c92095090e32e89b320fa139412182088657089c83c825f262a13bc1ed82290892384400d82991d710c2e06a810b098e089c80d89e9182a480c79d8dff001a45cc237410b82161712150c25f041e15ac218410b844e042c1509033074e0e1470042a18216164c113823f874e242c1c28494815b18a407080ad20510726310890a835f0724747410b844e042c0d790331f360e9c00c832a835f06bc11f90672086077400d930306163aba0d7c01b1d4e45d43908dfe8217089c06a82a1035e40cc81e82eb0cea40dc48f851d09b2042c26f84a907f906be11f902320860bac00d8eaf20de336436284ef089606bc834849b065106be3cb825f262a1c6c354820f035e074211fc01b003a08fc74742a1844e0a84819902d0cea40dc1608323074e1c44195ce010d3629ea150c2270542006c75784ef089e0c2e8ba8e068543188416086d706461fdc00d83a7041e097c75991751c1508fe1d381c9a2ea379a0d7c22d06560a8206ac1c911ce0354817901f20a2077482b82eb134a142482a40d5847e03544d2889d20f5035611f88e7039213fc18581af01aa40e481a8349057e0b0c61040d589fe03541a482bf031b0b0c8c940d581aa01140c641af835e471a185c2eb134a16b481c903509ca0c2a2d6c6e90cbe077430f86d700364c0c24a9175016d08fe11f85c4814302848e3423f8392239c11389a5047d0e9e227842f25ca0f8a050c3490cda0e9c4f080a1072a1a2c110423f847e0bac2d69033207240d457d851d09ba13642a984df08620f8423c87c08b5b197c175861f0dd2077400e85090b8506be3368349057e0b0c18786ff07aa0b6c1098221045206ba11fd023204a0bac11f901a874f0d24336836913c209fc1ce85c7023508fe4d2902900362bec753851d22ea137411f8dfe85cb16b420041c991ce0b942e281c9206a40bc15e82c3134a308481c41c98392414480f81dd03ce40fc00d9303134a3aac7029055007607344e08f40839313fc0f382bd05820b0c1918631041e095c12f825d232606b48388eb10392199424d83a68c63464c82244ff934a18c2172c5c511ce089c17289a50dce40d48199039057a0b041618cc909be136c09585530ed213fa373c6e705c91ba600e8fa48dcf197c30f81e7057a0b0416183230dae083c12b825f04ba06bc8c990711d6208bc833849b22f2115236bc01d1f39180600e8fa885cb180480d4243880a090c0ed82e48c6322748144601803a3e622a3c613205d10a63158428844f180411383ed209a18c4830889d0a8d18c630082270a2f18c41834227844e18ac2a384c70851089e8268517044d1ad68e886d68a2f092c300428387c2137c28b81ac844f418c11390610506151a121c3e3089206ac11486b4844f40841218629134a4194113905f0c020a1475680191f41089e8318797044e06b416186dd857e0af42a483230ef21d82369c1d503ae095c1758ac32426247a296c00d22e5090e2a3906304864184141c4e525ce3e82121c1db0c022694832824320be34cc0ea904104ae09cc141820f064609d62d182be848718043cb822720ba08f60ed81d503ae095c1758aa0844f18041c382eb123e084628e84588233002c20a8401023214b4108405f80be089a088c111067e09d20ffc00903fe2e5c12192b1047a027437346d1801200a2079c00705c212b432580f302260172343c63105be4adc15f8549071a1da43c88159069d142e009850a8b231f7c26d89a50b2119ee96380e48b5b16b41ff4547a0b6151c82e860101c2119428e84f720c60bac33d8afb20c10cd619a8c808cf718a4232906309ee0bac070851d134a419448f87f720bd151e82d8547206213dc07084650cea0bac831851d20be247c47390648ccf17bc97b45918b621642189c2bd057e0e3417e831106264982300c547206117ee2b88a128bbf03bc165855882a3054401941f381ca07cc17e45d5803a3fba2d6c525033909b613690d28b2f177c3d74593803a3e8a2a3c01d1f410d4e1a983fe8a7f09044c24515883203ba260c4e50de101fe330807e87e31a641f8869680e712dc260807287e3188454440ff8c5e140494680ff07e1130e31583778cc20dda132c69d04c912ce619807284cb0d34132859287a3012c2c283d1088112462a3854109b110462088b751875103e0db84d909f213ec200840f11ca03ba1c4cffb1fea1cd47fc42cf859e1a1a0dbc1b70a4a1224279857509b506de93c85290a4a06dc279857507111186008896087a3124c1e84351808e0d4426183fe88b7002c2a0853f0fc1108e0058423018a)) (q (ReplayFast.packedGroup 6 0x14c25482210036239c2a38465003a05440e38e9d1d463a840ee92d3080a12c4086831282a31f741ae86290c960b8416640538952071c47380530952080c00581170576105400180e106d2013c1ff852902a20f4c16585c48407006c14a801b0952239c281405383ce12ac18785ab000200fc1a4805313c201c41de82028a072694029801d1cea3a7475186431d4101e679b805380a601e2088c5030221080e10185f280f31fe4295818100f213622a3c36901c214a42ef44a989521f4a291c5a5086d12a600d84a901720a542b189a50a23007444744ffa376452a26ac5630c560f963e3927e82330f9408c44c9934a3a82254c2bb0c91123e27384e51f0d01de025807687f3012c8d543b78dde3a3a03bc07700050ea600d8e76873f006c75e439180c63b1214ec9a505390aee11982ba8717269428842bb85760dee00e875086630734785425389be132412942f985f20d0c16042bb87ea0aea180c01b05290aee29c83010466018c15d811f00360cc44d2889d1e32149c6e4430184660c02198cdbf0a4e3bca18dc5271f250b663c482e885770aec16c801b04660e7a16cc7b903320dec1c882d90603006c25242fb8f722bb429485830ff2274c33585e100561a2424484d485b3149c24a42bb8466018c00d855c8567137c1fc428389ce1b7a0bed27f082a002c27c83f702a2221c18b88f082230e2c095405f808a044402f82be829f0ffc05d85d90c221272063c74f253e0c6c15e409d882a4a5c1ff851d08f2164a00fc3c3003d00de05c801e806713dc070859500160c2c20a800306020ffc019803705660274063814e81034a94279812a803f05f416c8081003e089c14190570576226c82c42bb934a415447384f720a219047cf428387520204198801f044e0a0c13c82bb20fe3adc2b08ae1085e41dc227896d1c1d0aee48e8279044e0aec446848e8577089c839907d09ca33241f182c9089e0aea141c4ff050641fc75b856115c241dc10e84a88507163c1db8631043a0a0c202820905f50ede1db851f89020a4227fc4ff0ac2147c8249313182a383c2968f448a3f02241dbc561030634ac2278c15076d13fe044904b2626151a257c561030512a6446907a8753007c04084c7052d0cc600f81a50102007c4d2889d05f7411c7d49313003212a470642d98102407c263822709fe27a48d09029240630546ff8f3b001a45cc2188ea709020874813417d8496007a040c01f049602020adc2fb03cd020600f822702b60204836904f2046419c0be906f1f460b64821827900323aba16cd04f20ce3e8c98984ef1c0e112400c8eaf050a41a43cb823d05b105f683684ef089611344d2906b0eaa337466c84f705d62bec7d1851d0a46147c201885d08f2216c2b684308103020482b822702fa3eaa151c2630e222b84240856a81530a8c0228ba518f90206040815b003e02a482c905101c213dc28e82eb123e2bec829821d20a90b6648a82988153007c0ad808101c213dc28e82eb01522474485826b0cba247c38e90730e6a41f2135c2f705e609ec69985e5013102a600f84f705ee0bac070851d044e056c04080a904d62bec19882d90c521bb42d642d981c2147457d87f70752038429285290b22137c27e80ef01c2147438e83e307c21124202863d07fe06ac0d684b704520b0c34b82d9057d0cc627b82eb01c2147414283310c520ea683e891f0cb90cc6070851d09ee0bac277844d07520cc432e43a985ee19cc15f854905b31e441a7426b85d6038428e90451f4a41cc48f861320e23824142821d0fee006405b40ad85b2173c2ef40a9a056038427b851d05d6247c05687f7204d020600f80a9010105f6277844f0032383c8ba8eb68103415c1358eb70cbe13dc11381a52092187c32f91d1074e383c0be907701022b843f6871084d7197c27b82f323a20a1404f8704844315c4948409b8596026a054c01f0152069632f85ab069212ac0f391d1175e06940ea81a981e208820d2c26b03521e3407240ad815a4092054c9a502b6007c054905101be4152054c15b003e089c4d2865f0c3e038428e83a909ee0bac25780a902fa184c22a417d85e64744070852906d2062c0d2858904e61a1407282b90f1a03ac0be811a8b13038429481a505e647440c581d50b8e04ac08d802b0b120e8434b40a981c2147427b82eb134a197432f861f01c213dc5b982f3134a184c2e180a88cbb41c457d90748b8703842948369034a47440c5865f0b8607542f582570d2e083c3c6832301ca1ddc138855315c202da2e1d1d103b606b416181f10d0916b67d28afb0b8512be8228afb208d0ea681280df20510aee7a381011c21056e00f815b052d05ee1078323035a0b0c15d415b803e239c0ad862101c213dc0bd839383ee12ba0adc62102b616b4179807103ee2efc20f8b9700720ea425c80a3000a0e4a327d29d08360384372864e8c633acc00c8fa68c2708bc300d20d04190cc648f871d20fa33c467a904b0e6e1c7c27787a30f42112c4328833105221642b684310d4a083c105822d0661171625c849c8b5b1f7402a85b1049d14c6175891e835f03bc20b82e4803f089c0d785ad003e14c4123903d2072158438c8d2b1e7a112400a87c71079007e11381af0b5a40f400f902f0c0215842e2902f043a158481b8ae11a56113c60a8e010d36270479e460188ca) (q (ReplayFast.packedGroup 6 0x3b9209fc019083e0ffc23c8b7703923f8a088c4f705ee038456282eb0a52147420d8465084e044418280ef082e04fc1d88196860b15cc14d81979dd63ba448f8ee48223006427b82f705d60384294851d08ca109c0cb813f02223a9474f891f1d4504fe1ff849d096e04fc19041978c3e0ec47f1845f1fba247c7f0411181c213dc56285290836105c077857302220a6c6f68fdd1faa12040dd403380660c242138033032e007c070852b0cea0c1442b80191dba3b6c18fc56710910c1618f8fcc857318347e24197832e0382156c6510cb2023c1e341978cea00cc5cb83fb0a5614a4213849d049a2bcc25c84b7032e188c32886550e920ab43b882b905820af41a085a285732b140bc8070855b0ef415682fd0d2e1be415e4197972e109c294849d07f614ac0cb42558ae60c1426d413d9d9600647e04033884e04f400f82b9049e00cc23c8b76806704f4213801f006613dc15c824f08ca1b14404825716a9093e80780191e2d00ce09e8427057213dc17b82f301c214a4232820504aa0ffc24e824d15e612e425b824f09b600cc3718359007207c40fa85a3057e0db427685488067093c26d84f705ee0bcc07085250066146c0c592110d2e013c3c98379010d095609e82b904aa13dc17b82f301c214a42928205083203bc152c18b1226126c34b425586ae17aa0c5ca4d0316095415286ac893716c401584da8573119427b86c501c2149415c82db8c9e031c16d83fb09361adc950449b87f6075424d86470d5e187a24dc3210d810b6e1ff82db0c8a193430f86b103a90b6e5b786bf03a6187432942b989ee0bdc17980e10a5211942138b9707f612741268af3096e093c26d81970c461cbc32a86f703e6293434b413f85ee0bcc16d413d8936038427b82f705e62b142928465084e04f4165857309b616e40a1833701321fda09ec0e107f613dc17b82f3158a14a4126849d15e612e425b80690ee201c419b81f5006901c615f864b027a01c42a6813e81e30bdc17982b9066e1c2c0fa8359007101a617b8069057e008434b821901e2075224dc3ff028313dc17b82f301c22b142948525083203bc2b9929109b616e40a18141066e05e400086ad05521cb2034c2f3066e05e43c980690d2d0b6e311865503e60b6c64244919d76120e00c8fae863f3f4c74981711fa10c268c28fca860b16e40a042818ae6284a0f2d26d24ee140429483090939066e93680ffa4ee14a41268af3093a12dc07f831e82bf137c1f14111807a17fc0af8573028102ae05582bb0222007c021803b003a45d48d592111bd23ecc1418f248223485c05540b18462126c8f880450502008c05840b3803a3ed2055c03b17a902068ba8de280cb45d46ee403b803a02cc088803b11ce014c040806500a645d42d68df680cb0774029930300c9020680491f117a212440408fe9074e45d40554065859a3f748f88bd1080a12440408fd50fca120a01dc1110076014c15d8065003e40048f88bd1093646ec2a0819b0af216042ef406580a6044401d88e70576045c800866523e22f4424d91bb0a82066c2e8852f0b1a1eac31483050b621b1c5d881e500c905f68ba8e5a82230aec088801f021a1652088c56d03ba12c42ca80b300a60b3408885b70906014c4738111059a071c2e1817d1fa9170e3a685bf934a3f7a088c2cd0a5a37b41668111074e3f522dbc2cd1e5116562b681dd0962014c01d82cd1fb115b6059856d11ce014c0e3859522ea37d41d38fe902fb18ac0be45958a5a37d41d381111fd115b6473803b1ffd02ce02982bb01660b347eb8053057617e42b645938442151a2c7cf850a5a394227fc1dd0963097c25882eb03a10ace15984ce87a7007479840b391ce0aec7fa403b803a00ea055c0ab0fee398a01dc053059a00ec0598053057646ac021818e816700ec1e980b289d710548f843d38576239c029917d1fea17e46f8418d8c5646ea01dc03b1faa014c8ba83d2807700ec47380530b1e13fc0e5859322ea0aec275801f031a4642275c5630e3213aa2c9d1751be9163e02982bb1fae0a0c24144ff80a60aec27f856da2ea37c227fc2bb11ce08bc98a84ff003e45bc8c844ff89ce463416485f90cf213fa059c2bb1fad00ee01d88e700a602cc7ea80530a5a0f4e0e58dee81673da47bd81dd260615b201dc03b01660f4c0e58053057614b400391ff003e158c8d084eb934a37e21e9c0530576001c8ff89a5003e19dc7ef40b39e52072c0598052831f485c00f40b3a2ea373a01dc2bb1fca014c15d803b1e5a030c00f80b30a5a37c2061c043242102ce08b84f5140e0be4072858f09d6030c7fb818f093602ca01dc8e700a60aec1e985930076165402982bb0b5645d42d6c0ab237516ae8ba8e508b4b45d472a45958d3a45b4191865f057e0b0432582c32546464c3bc86f3229900ee908803b1c6d164e47382bb1fae17e47fa458f8a4e3f5a1e9c3d31f0645d42fc8dd8835f14a40d745038fde2e5c20f85028b1345d471c4583a2ea376a2b6d1751bad15ae00e8dec8abb00747f341e585ea0792281c48d05ca14ac09585710b6e197c3b685bf0ee912a600e8ffa890745d46f643d39ed60b3602285aa84071dc472141cb845e4c0c0e5820a828f2e640a3405391ce006c15d8053003e46441618482821b4b742c385a12322482c1a5826f01d60c3c3c682e880a7) (ReplayFast.packedGroup 6 0x3c40e388e70cbe049474e80a11d2a0c8c8b6408b80e200cc0e380f101fe013c7518e7502823a5c3198017043600a40e184df1d42022c1618cc91d39050674f8ea31d4a1e5c0e3862d02823a8495b82df120a0afc6da838d089e1ec417e83cb062e268c14789e304821a3c2898ae2828313c41f1844f1b6a01d474a859b09623a3a099c16d01e1049625581e706920b4409282fc8237105421b8139000612fc03092fc81ff0b749708013057a0e3419682fc81e300cc078803b00e2115a078c46500e203c40278e9081e301c4078804f1d4503c6078807101fe013c08d80331d3a3a7c75281dd0f2e06b416186290db9046e01981c71d3a3a840ee81cd25a606b473a840505860c4a078c42701fe03c40f280710066013c74f8ea51d2e0e9c6da8b97070a11e41508e9481e3109c07f808b00e2013c74b80f108b22e5c20f861f0a52127425b832081ff0874085807100660a5403880330fee0074078c3a70f31022e07f926c80e3006c019404f803a00ce04584f705e600cc0d0808b04aa00cc027842700e1032e07085290a4a1ad42fd81f101de1064065803880e30384292846506ba01ec27b92ff05e60bdc2948629123a062c038859109fa03bc20c83ff15e612e425b869700721e440fa407181c213dc56282f30a52149423282810ee2050407783ff097203c403840359fc6247c7ee40338066013c04580e10a52149427b84650cbe01a40f88035023603bc1e385e080d30bcc17b87048067022c0698069009e022c27b82eb01c2147423284270066007c0d2813300320932099c0991e423c6c77485670265069604580e10a3a13dc175803305e6119439e890b04d6115413980190e420692139c721051509ae5d48379058d01a6027808b084e01a2126c09b2032404c1518fe080d3038427b852902820ffc24e8af3049a12dc034410d868e012432d829b0b5e2e62064c56715c1026e57d9011123e405a04ccafb1e32247c78f404f843a013a04ac6b50bf6026a027c08b09ee0bcc17b804f0cca46ec04a809901920f1419c831d0ae2151a064c4f705e60bdc070852501ca0ba42f386db04e60afc24582cb03aa0f1c4898362813346ec27b82f305ee038429284f50442039416585e6812b48b433d404f811613dc17982f705d6038428e8465084e09ac085816d0fee00cc04c80c9003e013c1628033011613dc17580e10a3a11940868019012a3efc80a85a71e6d025657d90171fbe0cbc2b3820f012a10c2086c10d1d163c74764874d016e1152086cafb09e5013e07085290a4a013a064c0e10a4a032403d810c858b0a2c00c81a485173bdc056cafb1de9013e90880ad009d06967f78afb1fd9043607085290a4a1dc42ef81410c16069497e854c819313dc17982f70d86039413986ac81171194169808b01720ae2050c2bf071e0b02045c2d3134a0b14169808b0cbe1a04050861f0b3e15e419180191f9a1c447e1408b858a0954169810d02a20c241108b7f084e197c340861f01420a2c2bc801901c20da49088fd11f9a3f3c7e185290e9603bc027873504c6032447b808b142d028605081e6858b0b4c16285fb0a8d0b16169854105e2136c09582c50d02167a178c2d30a8215b4070866509be0bc41ce89e1069246ec34085811fa23c9c7e7850d1f5d160600c85799d9a02dc6dd86131d7515b612a8308821b1a0408645418b260b4a1aec50506ba14942a045498cd20b6a2a0c629095a0b8443a449b892a1fda169c4650936150442182d30dde3e6a169c56716ee11e42a48edb1d9a0cbc5c582d31dad152600c809516aa3f0a24dc541084e210c07085490936007c2b3856d0e7a3b3a2b6c01915c23f147e692a506da0fca2a4c3850a91150623285790ada15043b880e10a4a01ec2c0849b8936006406a8ece8b03165475d8ecf1b7616047664595890600647e18deb1f8a160698181db110d15e63b885488adb15b418582b88adb21a42a4c54900320e9c6f54549874e36ea2a0c049042b0d1c134821513c114fe24a91a68a3707640ea82eb03b61422280cfbd1fbe4c4c6fc44f39dea0e9c36c44ed803e130e2b38b77065e12d623c82d2847b1cd43cb8067047a147465a92d289670e146e644b1801e47aa24dcfc501ab18cc06a442180323f4212ac1ff04a90b3e2278b2083ff00240ff800284ab18d44738032836f018c16740ff836e03fa0d2c5ff04a9056e0ad81a483e70c440f943fb88c6130a18ec39d0d0508de18e8236878f17fc24d43b58cc6017a1d8c06305f50de613b85c086db13e42794359960e12ca182c6630a7d01fe231807e853f19bc1da40558c52015201dc1a70075023625a808c835f14940d7424f95061b1414f40ff884203fa0f2c62503c904467518b8b1d3d00ce0198111049e0c2216dc26907620e545dc424f88ca13dc12782db04d719a4135861e85b73b8c00c8fda849f13dc17580e108ca1474127819b00323c5448f8f108337402448f900c832f117c48541118cea11940198111084e065c00f884303360724766419b8ace2b8440d419788b214740cd8edd1db63b5c0cb8ecc833720fc0cd82691339066e28e82eb00323f4448f8fcc832f14c41344111884e119427b86c5027e066c088413f89ee106c23282db01c104462138111003e04fc0cb81c91dd5065e27b82eb01c214742328197123e072477441978392))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c22c803322ea13dc0fb8bbf121e218401c4035806600d40238661022100d60a8803322ea00d48638e290c26421201ac151018a00cc01a921102a245d471284551c26389c7168dd30fee38bc02e8e35063e169c00f80991c61017601991752422374c709805d1c5900d60a88035018b0e9c8628613210500d60198043003e05448ba8e2508aa384c7138e2d0fee38bc18f8e35006a374c02ec9a50b4e38c201ac03322ea38b4021800106ba017471882c31992137c09581ad006a031408341518066038427b8285013e2d9c03d852905e60bdc30582a480bb13d4110816f01ea01744f8413f874e38ca092c6171fd103be04c80ee822300cc2498110822b24242cb84028223110c239845d0aea149420e41098f2e2aea07fc1f9066503be019804709260fbc423861d0a520d442b784fd088216ec3ef40df8c420e4a052c03309262e5a051c51d23322b0a04cc28100f703842948525006614541724041930200ca01cc0a3007100d6202841907c2137c095403381be00cc03d83b701be01ec052803388ca00cc031803501be167423280df006a00cc031821a806b00cc01a85e30082037c07780991d4a3a542cd8e92813300d402080df01fe03bc019840f001207fc0148977003a0c247678c39186a3b6c73d8ecd1db202645aa820d0f2e2e2c20384f1157223e4130825b06b61a542ab855f07c6129c17f883481df00d401985e30032010406f877b0f020d8206fc0d30069029600c801b1f3502561078093025101ee0ba8033806a07fc019809508ca3c0c019809500820ebc04a80df00f5025601a81ff00360254019846502a1025601a816d00660104162807b806600d407084f70a3a0bac28b82cb123e1c748a5873522a101063408035806a103c03d4035806a010404a84651d91025604a80350082119428c4095808200d403d80950212032c76d409588ca00d402080951db6010401a807b0a72026e9898dca812b3b341258ee8808301041bd8035008201ec1c880631d76038417d84f70a3a14c476540418e1e01ec01a806300820254052809b07ae0a7c1918553003a0442052c03500f601042c283d109b6112426f83e30529026e031809b1d663b9429c87cd045e371a04dc4a50a4e166c29c8db6812b00d404a81e7008301ec01a809500820294092809a814b018c1eb829f01960c8c2a98b8b1dad026e020806301363b9407085250a5226bc07785752522284c7438f190a720f246e3409b81322e2c2a984dd0a3a247c17582bd0582029448d81a481330c8c16082eb0daa0382020cedd01c213dc28e85250a520bac020809901363c5a04cc0630132284c4d780ee8083038429289af0ae900d600d8035090601ec01a83b100c6038427b851d05d604f4418891f049620b201ac07b0082239c08a803507ae0a7c06583230aa6006c031842110362e2c41f4035803600d204dc661238900d603d804102ea239c0318019006a3f0c7cd8fd30f023f3201ac11511ce038420d809b0a3a14a4077857514264a4401a8fe1202a3cdc1e485391bf500d627b82eb00c600d409f891f1e6640441e485391bed04fe989891b1bf904960ba807a822b239c29587f909b215bc0db83a325e2095204dc4892535010603d804101360454084801b0841045600d813f0136010403d817500323f0c232807b00c640ec3c090f68137010404a807b00c6026c1eb829f0646154c1c18b8b0435026e00d807b01360454092813f00f6010400c80631f9a098c93a8ac316aa08bc23c93091c0104fe00c801b008202547e94125803201043bd41158b0a0f4426d844902bd026e00c86190083025403d80630496038429285290196026c0208019202640643c08fe0808305d48248661022a187c020931308a9026e06584f705ee0bac07085290a4a14740ba824b00c60064092819b123e00d47d3832f0136083c98982570f9a37dc0ea8229032a19841e6412580c6403c219809a819713dc17983d706f204b204ac3b100f701ec01980cb012a0ebc06fc0330496038427b8f030a3a0bac50d813f043a3bf457d8f00812b01ec33a80330196014c1258f0300f6025478080df1df9032e09280ca858b00647e341258066092c0a8803300f6049427b80e1143604fc10e82eb0a3a006416242cba29e2bec8aa42c59fea2bec7fc4125824a006433a824b1ff602547fc84f705d6038428e8afb1fe902561b4809509ed054600c8ffa80f701ec01983af00f6032e01980190f0901ee019824b01c201ec7818019077d01ee07084f705d6147401982c51dfe247c782807b1e022bec4738efc80f70384292815100f6032a162c0e109ee0bac28e8033058a00647fb891f11ce3ff2162c0e10a3a13dc17580191fee3fd448f8afb1ffa26947fc428b95f2146a139c0631fad09ae096812f04ae11e4561417582ea0f442c280e10c3e136c294843506a5095620b8574849b11a400d84828487006c841421b8036206a0f3c01d1d49079600e8ff0834b3b347548dbb034308bc3e641098a561fe420684d90af62bdc1fe92f10211062e21e86528283006c77641338d1a3ed2092c0191f6a00ec7e340539da2014c75f40f18c5a142a045c243057a10e417483bb069d01c61768afa80df137433384d880bb044c037804f857a017415f403388ca013c03880f10da23a840388133009e3a7c751808b0066) (ReplayFast.packedGroup 6 0x92c10d909d213640747d882378aca060a10dc21b049604cc11b823f9f823a443c08f988267086c099804b04960fe40ac82378f86148427b82eb0032247c76541599e4a3ecc27383e302b2133a10dc21b0443092c01190b5212642cc00f89e91091008e92f884709260ffc27b82670046208a10dc0af1e9e092c859923b213e139c9738fb4815f092c8ff849307fe008c05742158cbe482c1a5919105e64a8c100c37305b107de012828e83eb17ac15a8b66839f3d3c60a909e8393006c73c41c383763ebc973908c83773d24273908281df03bc85341b789ce39e20d7cfb31f6e024479241a58926202a0b0c66302c10676337891b048a11ac16385dd0105066e2b082b2833319bc02683b9078a0a3c57541959d7645d470941898b460af20bac449249905be1a38ba882c305845d4416da6120b1c235824507e10586984846b058e246c122815f8bee0fc2092c2f5024905662a986610525054627286de82974c4c726413f9b9226946e64129894604a2095ce89134a3a32091c001049103660199007134a400a037c0d900dd0316005841500664a5c06283fe820f1dc400f4103898a0a0c73c40c58bb202ec30880c481ef08bc93a40ef89ce3d5a070c7211ba2259471140df8ac2480a06cc459070e1c9406f40af808600cc20180af019b062466f40c78e423862062c5450c120332047c08f03a9014e0e3801b00a502a620a803308020ffc2ec845b0a5d029644e90e6811700647f94027846231f45d180a9004e099c200407b84ba2d5203cc89d1d4101c600c900680df00cc14b405d84863af2020c2370be500d63908e5c806711940208033006a0fcc20a84fb09f20fdc0ce842306da0ff2020c30b006b01040e4803480730bac27b403580ba00cc02080e1035e029420d803503fe45d420f80390a0601bc03c8071095101e6063808b0b3e041c1a08201046901c6020803301c206bc5cb84791426154c218406fa19e38cc309908c80bb010401980e1035e4a442a980a501e214b401a8b97083e00e423c8313058610c488890b30f3a3952020c0c5006601c402080e100de00d48ba807b032e01742ea8041006601140018009003e45d42e5801d1f7e01e43a69014818b00cc2048071806601c495980350012034c8ff925f0d0203142ea84a90b96113c00e901916423eaa062d0dd1c6640ec87482cf21f901c6037803302a201c40238199242205d40454071806a01c4019917502a20314254801d074e37ea062ce33074e01048744071806a429c89d9107006645d40a88e4b0bf24372037c91d0da200cc8ba80ef006a054402e806f006a00747f0900d0bf237ea037c01d1f7d017686e813f21d100d601a888500e20174019803503fe002434091ff0052497c078806f0a3a0314113801d1ffa3f5c1c4871d039e2d52062c033256603c400e83a71bea373c6fc80c509e228546644071806a221401a81ff006600d4038800923fd01c602e8033006a4acc06980090d0200a4001925f01e201bc28e80711c523f1c11390eb21ce438c8638f5f02960cbc57d8103024101c601992b3011201c406c8123063e05b407b4123874e1a6a07bc3a71c5d03661d38e3480e30e9c712405d806a07fc02e406f808201ba02ec0d900ba00cc01a80090d0247fc014925f01e203dc8958fe5224e1474038411185be056207bc4dd0d0e01ba06cc05d006600d49598009183647fc34080f1003a3fc47ea8f9f1bde019c795405d806a07fc01a803300ba034c004925f21a50176019805d183600d202ec033006a4acc069800921ae431471391ff205e017407890df1eba019e2b3832f2339017601a802921b63f1401991ff205e4acc71380f11eba052c316865f0fee070c05082c30646036407b8120806b00d407081c9006a010409181110066147402082cd016208fc02e801d1fee247c03382eb07120ed4092c2d50579048e01a80410222010401982cd008a45d403d8215003e048c842908f059e384a091c0330a3a010416680b1024643ac87190e5123e019c1758735057a439c16a83b4824700cc0588045242245d4091856716420e9c218844d089638b47178dd317f62ffc23e840702121d7c2d3885d064e1e1a091c033059a011490891751ece38d43a6891d21f504460888033006a0b3405880e10a3a065c00f801d1fca3fc47f585670f2e247c92a8764822301040708033006a01149089175059a02c428e807b21a6437c7e290d9042a389c7ae891f003e052c2b38103024501ee01984f718fa02a403d82f703ea099c083c0430ae60cdc0b081448117022c2cf40c58b9a37d201ac03322ea00d406280a5172e11e40839295003a3ed40dd8de8820f11640198b9708f2140c28e87ef22ea041c0528613003a37f46f882a11bed041e052810702220e9c8898fd7122e4432088ce411bda245c71d4107a206442448b8fd4818b00d40628107006645d49498041003a0e9c7da4107806645d40838041003a04442fc83a71fe904466fa849b232637dc161859922d9041e020803322ea15ac1d38836818b00d401991750c364a543809303003a049202ec01d1ff900d60199175006a02943f78459172e107c28e850308f200e402e80c50376431c84290e5013243aa062d0c52106436486f8099923e28543ce405d8c6a38947098e2f1c6a1e5c03386a70e661b241564039883e)) (q (ReplayFast.packedGroup 6 0xcbc0488b8b2626163a017d217005d02be04780270152023c00f9217011e0a1405480ae81673f5c0c19110815f088485740a98046001c92f40538a62014a04cc0150565023e061802281133ff43908dfc80bb445c5c5911a805f444c9898e56804709e401780231ea23db498985828047092c011802f00ba442c05485890e42440202ec285004600bc02e915d216e022400f81a102f902260119143247644c4390817c80bb0a14011802f000a017400f810f04960454047808903420264055c567065e1e5c5bb820f08f21a8c12b83ff17920d5c0ea408f804645d49898e4e80bb092c02e923b0112023c89a8721013345d472f408f8f2e1b4c02981db05d606ac48f82290a3a100c200847906ae10b45618449040e14dc3b04089a2ea02069898e6080bb008c1259149228e1e5c36981db039a06b48a282c30c520af464286dd05ee07ca017c285004600bc00f805d0102485c7b540818496485c7c48f851f161594424405d804600bc00f805d0102485c1259111222608dc7eb4081803e0a1490b824b010215940d085a5109216aa040c24b22ae3ff443780a9225900be011824b00ba0a1401780811ee63dac7ba84af1e510206011824b0112023c04c923b095e02043908f7c813315848ff824b1e663cdc3698b8b05224c4c02981d3064611e46e78715019a100a047c08f1efe1c848ba8de4811f45f49898de48113092c7c48f851f163cb42908039123d00be125802f0112023c2b080992476060c1258965220d02664b2923b1fa9023e8918fe310de48ec88440898496008c7eb911110de48ec87f402f80ba0a14017889b050a00bc91d80890496023c8a091750e4239ca047c86f22ea052a044d3131bfa45f433e8ff0805f092c0118089005e02a48ba808f225221bc8a9408f8496023c048d3131ca9023e290886f0132080a017c02f1be245f433e8fe4805f0f247fc84f705e60bdc0178271011d02267fe915710de48ec896405d850a0014860824b004642bc14290bf095e3eea011c0af0045014e0ec81d704ae076c0bd402f82f209d2012c18b0ca9001601980250fa2009400282790f9d00960028025075a00bc00f8089059a0174029856300363af41c292031b71014e0028025005e0224166805281130094002802f075a007c166815b1d76064402e802f02b1017602e869d005e04f202ec005059a0092017c00507ea009634e81af005e0174048805d0d3a009202ec69d00ba00bc0d787f280bb00bc34e81af032e11bc34e8089005e06bc4b78565038e006c26781b700b9022618c8004805f1a740d78197000a00bc04480ab070a0382055c427003e064475e40898d3a00bc012c427035e04f2002c0dd000a04748508fb70f8a42ac8ba80c6800b009406e80050166071c044801b1cf2139c26781030ac6041a044c025023a0e7c0024025800a1a7401280dd015602ca002c69d004a037408e8089000a092c2484005823a070c34e802501ba04740ac80eb23a213dc0b982f3078a07c435682a90782001410a865f003e187c2b19203092903ae34e8025023a429c7d9829d25cd02260448159033e092c8419175032a113c901842d0aa6158c23c801f0806010c1a58145245e03aa0cfc1590112067c84181bb0dbe06520cfc09f02e71a7427b865f00d105668428f4f213e139c12586711f6904f620a800b252e18dc1ff411d8d3a02e401240dd8d3a009403b82bb0466047c09e8ebb2102421c80d8f490376098c267820f023a0c8c8b480dc827b047c34e802504661f3c335869d049613dc03483c505ee1ab4154872d0002056400c8e791d9221bc75e402f835e065c012802f027a27a40e7413d827a1244026866f025a067c12b8479049605cc00c826b1d9105ce5618fbe805f06bc0cb80250392086c00f810f13d23afc842824b216604543cb8fb5005e05cc52e421b863200920e4c319216906be0cb80250d66007c4f481af242e073a0d7c197004a1acc00f84d50d6627a400f90b51e9e3ed411b90b30e3242c43178118832f065c01240ef809246aa012c025217a42540779023035e166c84341af804a425407787cf130206bc12590ba835f42ac85e831f204503be01287cf004a03bc85087d123fe02bc8558005018d03be0129095217a03bc81181af0f023b020d7c02501de408c85e807d215647945bb40fd849602a2077c02524761f3a048c1c912de006c4b28ebc804b0094126802501de0244213801f13d203f47a5909d035e259484841af9e961c6484c862f0a4503f621389e9003e022407e87bf065e166c7a4919d032903f67e0859b1f5d0246077802501223d2c84e9093203a159403e8c152121024604880fd003a086a07ec0fd00fa42142cd801e812306bc0488fb48437423c0dd8b7d203506be03e8fb481fb01f485a40ef81de009407e923b0f7e0074099c1bb163903f60778fc12476086a077c02501de03f435591ff0086124c42383ff0a3a04cc00e81bb099904ce26b83e90aee05aa07ec01d2476070a077cfb524760246423851d035d00960998091049620bc077852101fa247c17581d9004a4bca07ec8ed01df3a4428f8fc0812304cc213818f0266092c08a923b0486024486180ef163902461258521012215843cb8291123e11e407e840319be18e42e88972812314847ac80912151090e7e0821b9e4a25947d941338266) (q (ReplayFast.packedGroup 6 0x874780405380e200e403f803700e6014c44d8f2080a701e401b803900e201fc0398721242e007c02987711b8d014e290805310de02ca039c0731e0501fe1258071007200dc03f80890e42372c047c9a50cbe02dc30f4089806e1c84290875500e200e44378183237e485c2a9812b027e4a2400f407f9e0614848df808e80f3092c03f807900e200dc0448ee91e42037c1c28dca811301fc290807900e200e401b886f030646fc2b185611e3e007c7758e8d05c20eca03fc07100fe056c774407f80f201c401c803710de060c2a98563003e0eb41a587211cfa462c6de407980e200dc01c8edf04963c0c290815b1e0a01cc0d18ba1003d01ce78285211dfe21bc48f91bf1d020bac2568f0080e3092c01b807100f2028c00c80732032223410e901480e701c403c80a3003201ca03cc0710072006403f407180e2087401b80950072006403c818f01362234044409b8e421dc46fc4079806e00e4038801900f1025600c8071006e00e48dd8095003e01e439087710929025601c8037242e01e610e809a80e300e403c80a30032025400f8039006e01c439080ad0ee237da056c17101131dc4044407180723fdc7fe826300e1025603c80a3003200e490b80951ff9028e03c8039006e00640518039006e02b439087710a7d02b68c882c30f3a1dc46f840a38032007c90b89a5013722747fc407380e6404a03fc24b1ff501e603c8019006e00e47eb92170e42007c3b88dec80f3006401c8079011a063a03cc0370072056c046891d003e3ff44ae8ff88073018c03c803900fe092c786407f807201e4784807f1dc2026c78786d32626076c6e183cf1d0610cc198409b80fe02b4770407f9e1204b4097824b07ea095c23c8f0d15863c3a03cc01900f200e403f4079803200e48008039003201e404d8263007201c4803409ba00219ac3aa870f0e22239c06c832301423ffa03cc0190072400401c801900f2026c01c8fd8813709ac803407987ea3f62038c0a300a500e6031824b007200dc038889d08663c72038c03700e2026c05d843300f102ee29080bb099a4c4c2738dc7079e3a1a05dc52110de4c4c27b82eb123e3a341e78dcc813700dc038809b1d3e3a941358e948137026c0658ee48137148406584f70a623baa038c3f5234e01c477489a5016e026a038c071113a1322038c0710a42469c98991bf134a1b62038c3f51d2a14848df89a51dcd00e601b8019007210cc44e9014807300dc01c801900e210cc05d820504c64c4c0628209080a100428e80530372258c6fe40c58a02037480b4071886600e400c8037113a40447ef826b202d00e60389313007102ee44e9010815b184c01c4071803200dc1fa889d0b7d00e68d38539092900de12580370072018477780711df2018c045c89b1dd901c677b8eef09ee3a5c175852111ce26940568ef080c3092c02ec0c5082a4a5c53d80bb082215140308138807300dc02e80711dde3be4779824b1dee1e5c74b852100721c7a038c24b018a105494b8461029d017612588e701723bbc74b8ef70a423bc44d284f723663bd201bc24b00ba032407080370a76022c242807100c600649898df323b213b2045c06301150386070889b01c2032402e8063090e00641398063012a007c8ec80c4812b0cbc2b2809481c3032402e8063006e038407591092626485c0838e4c81d7018c00c8fe3242e4c4c00f91d91bf9038603188668193017401b86cd04f619a46998a8305ee1b14360833507410176125805d006e032421480191faa3fc47f282a31fd5032602e80370852032489b9131224a44d4369848115c2076c56189eb0356095c11489c4819300647f58ff10a3e3f92048c01f00323fcc80080c9200d0236331834700920cec5dc82250be209dc10c80e505e64862039c51f2031017601b80730496024402e80191fde3f54046822f1fd6098c7f88def01bb0dfc561408da4ea3faa02ec01900b901ce1258037011a01cc00c8ff11fd63fbc1318ac301ee11e49848dee80e7023400c8fd500bb3fbc7f8826b1fd500de02e8073031a037429d80191fca485c98980370ee237ba06ec47523a2199413d83491a6606a4255407391ce02e403980191fd2197c4d2824b1fda3fbc1458323014101ce00c815b1fa9017603188e700ba0004303405d81ba0004335824b0c3e07d4039805d0c2649d400c849504523fbc1aa80a080e719ac30f8613003214e4302405d817217a202bc05700e6017206ec3f5017211d2042cdf3010a3cba066cf091e3219dc77940c7845249d2059ce8d10d23732057c1011b9102360fa86610c56118c04b80570dfa0dda000c65f09ae024431581b308c6025c000885516ea0232055c0110c560aba054cebd00663b040a88ec6813f00147a94091824606ca046c08d0a0d023e4d28f0080d3113c2b440238046197c142824b09ee027c03440819ffe1a54801407f8496401202ec07f0b7a015a017c005216d009e00290a28047008c047802f0a5a0a1405480af004e007c1258081223a445c8858e392236159c04891190c960c8c02e40919642113c880823d05ce4452040c24b022a043c040832f01224c4c72d80ab1cbd02be047802f0152007c0878285217a42dc855824b04f2045485d80ab212902465968e4e805f023c011852d050a02a400f80af04f200bc90b856504f2092c29680cf0166) (ReplayFast.packedGroup 6 0xd0c32f831d05820bac1ca83d50f1616342e99179015a074206cc11101e200cc01080d90c5a041c32f92c701c20e742a9801d0aa2133a06cc111006a046401980f10042042431681070cbe4b1c07083bd06860e7415f82c10b6a0b0c1ea81150f16163430186e117f208a498a40358ee2008408480350cbe18b4083810301c20e742a9811101e2071c06c811b8602006c2884119804218b48dd4115a262456c72d8f8f0e8e41a2088c0b90041043688d91191992445206cc04301b104263168107258e0be407040d9a58e482c8c8834b028e0b441cb82fc819b189c0fd81c10562009201ac0330012006c00e91ff1d3500860108111006900f622f803c80f717fc2eb88e300f5008601a862d0cc609040048137020e00b40e282d715220384010833f04fe0c3204cc347164900f601e8137021a16bc1a3826917c2150a03dc3470092051201ac0510069019e004925e80a3198417740358da2014401a8067221e00cc44e910a80cf1b4406a8033006a03c403380e7163a0262033c035006621aa028c03501aa186a01ac6d100f6019c007803522e60144078848f099e006c78285650ee2089a03dc05100ce00d406a912b01e200cc7bb87190ee227aa028c067001e00d4078805122e601ec35c807b001e45cc078888d112101ee273800f22e62c74050405180ce00d406a807b01e23dfc2b0805101e2069c6958291093e1dc47a0832f01b22d5203dc07b003a3fb203dc05d03c9019e03380cd22aa00d4078807b091e002400d8f01099e47fc06ec565044d033601a889d00f700d403380d501e23ddc89580330012006c38c8eed23fe27aa033c03501e2019c03d80cd01e20a32066c4e50dbe2c746f2407b92ca037427386df1ce1019e01a80d500ce03c4004801b1cfe47fc90b8f4080cf01ec724913f0012006c77a91ff00ce415203dc03300ba002438c801b13d647fc77c4035806a003c01980f1019a3e4403d87711e8501ee03d91731d05033606a8035019a003c01991730fe1033608481ff00661dc4066915f1b2a45648358b2116ee2d542b3832f080e00742268128819b13c401983e3089218b4128801b05323c3c757859b0fee0332084c033224a44dc3b8904f0b36130c8984035806603540849145006600d4899410981aa00cc0849125229203c40198f8109e20f8420280090fe247fc8f882270b36450a084c0d501e200cc08481151bb63e442278b211e8600248ff8892822b13c4004803307c20f8c202844f003639846e191ff23e2381c2cd8e5a821300cc0788e451ef244dc033904f0012006c8ff8eee820f0b440fe4091802e0242070c62d01c1040e16b8c8481b3096406c87cc81d7113c1d240e181ca05dc07f40d9a3ae1d8a01ec03d001e117c1a385af161609a409d80d9072a039206ec4f108fd036e023844681b308e40e082a7043d032654880218dc22a14305802113cd031659e8eee8177113c24a40b787860c02059c13109ae19ac04b846301b615fc21f40ad84be23d2054c415002a4a941ff9297092e0df406d84710bbd028e231850f00ad028600d81e6813745b48574099803a3f8a04ac76717a10246319819a811f002c08d408d8cc205b2044c2790071021601981188103008c8434037834e00da011c023007101e62b084b5052101be0378e9100721aea037c01b0072120a030c62b0ac2026202bc063012e064c1fd926d06b2015c1e289b4807300e40198060807300dc01c806f00663b02037c039006e0064029c0331f6d00e6125803700a63b240378521098e00e475e869d07223afc03c8ecb2376087405b80a90d7a133203cc0370d3a0e442578ebe80df00dc7488053898e01bc01b807900323ecc7da877100a501fe64384cc80f3131c0378019006e063c7da406f80c600e202ec5610e3100e601b80391d823b14002805d1d7a01e475f806f10d21c846dc406f806e01ba03cc0371d923af47488521237e10cc763406fa42e3a9a01cc05d007200dc4188771006e00143ea80191f663ed4029c7211bd100e601b8287007200dc4184039806e00e401b882d00de014c01b882b003208fa037c06f006e19ac0298005105600643888fb906460284325922480a700dc0029211009a00e600f801903223ed201bc033049601e402980391df600dc03f87210ee2370a03fc05300f23c340408f0900fe3c3c01c801f13da021423c824f08064b5477085db065e08741948f0b05163c1a042c4311df5020603c805300723bec03f80370e42370c3b88efb1e1e007c18f81090b523b8203fc053007201e477d80370e42023c6e140798496014c2d9807f043a01fc01c805300f200647f98081006e00e402990071fb2400c390806f1ffe146c14584ef04ae0cbc22485a70416007c11480848103014c6998a832006076c175850900de3ffa03fc03900a601e400c8ff300fe3f64040817120010206029900680ff023403c803900a6024203cc05300321d54387815b1fb232b447389a50cbe03647ff84f70a360a2c39a82eb04ae0c8c38e80810a12028410585c90702077c0f0869d045a152a038c03d232205741b99205030e2ec2029c03900e201e40298e9911363a9203cc05300e200dc01c8e990e42023c6da40538496014c10e8037007201c403f824b00a601e43909217003e022444687711b9902263b88dc880f3092c78187fb00e7)))) (q (q (ReplayFast.packedGroup 6 0x19e0168067009500b608990fb01e6131c34e808d219a031c3168661001200b407f809d150a1b84619860b0c06153a079c51f014902367e780cd006643c407a9039075a03cc8ff81190016023486d411981ea05bc81c40f59f9e00cc07980a5023203d420480cc823303cc052862b0066148c8784113806643c207ad0f113be4a02079c66f07de18ea052c113014a0f0c86940a5814a19f47af40a5814a4214009802901e9029605282270ee203cc71440f581ea439a079c0f30c26431a08bd275009503d61e1889d21a503ce10280a5044e1b3c16d40a588fe03cc8748fc7014a049408b84df09ce3d7c00382e10c9612b407a8323071a0dac00c804b22ea05a47148b2d218d03ce38780a51f8e4b9c26f84e701e63d7a089c03321c103a68ba8e2a819b006400e804a804b189c0668025055606d2064c62d022502be33080c8813b18b443c404b813a3b3c0258ed100663b4c057800101d2223476e40e9813a046a057c0e91cf60274767804b1da2192c05789a51db903a60258ed100663b4c04e8ecf09ce03a49408ea881d3045c04e8ecf00963b440198ed309ce1b7c6dd869b0231027604e804b8cc200cc76980e91dba047c767804b1cf610cc00084e516fa1f54754404b80663b4c0748edd09ce0d945be804b1d51046e08d8ece81d303a42058001023a11843dc8e7b07ea36ec3198ecd079201ba074cecf086603a208ed2cb013a18ac098409d9da200cc04e8ed282372694074411980663b4c001800d0cfa39ea074c0010066227476940af895a0e3417080331da62c7426f891d00663b4c2b08755015a480c6dd405781ca268c0c44001800200cc7858057004601bc76c803b11363c7a02bc0af00423b64074802103da3b62000cf0100ae3c7c00080ae80af1d5402b80af9dea00cc785811b1dce02bc780877f009a484474440af8066046c77381191db2045478f8ef51e1615844b29203015e3a2208dc11900ca3b6208cc0d300710456010803b00dd044e0f6898c81b307ac06c411181b6009a086c9a513bd02d602680b508a609f2059c62b0165030601080c08213123c5be406b848218b403540c983d2013445f82410c5a2794071815302120d7c0f581bf05c60322084c62d04822a1c4f3410384760e6c0a340d783d2035c0f140e780420aea06ec005211103665d781be81af0cf41a240c180760b340374041800e0f2c0898040805700ac2f684da8057136c26e85ef0055028601980d30045026e011908080ff00cc062403580420284058807f006a427203fc0a1016247c40198415018a01fc060809a80ff01fc88440c580ca4472060c063014202c43f780c5003a03047fe40c580ca447a04dc01b013602c4259409b8036026c0328eea8137026c0328e408183006c0ee930302a2087489080b11e3d02fe27283e2816f0594222408da1ce43ec06f8e3081070234235891b0b62020c060819c812f135c02b8325030a025a039c4c71eee27ac38c912a80cb00d403f8065016e006c0398539017d01ce00d803b004202fc3b8801f00e6485c782859b1dfd01ce44e921700e502fe00e81cb1b6902de03280330fa501968ba803500fe02dc05f8063034a124c0238b97242201942fc831a80cb019427f8dde817f072c23f84e70076008400e8df1242e226c00f80c31bc902de01a81cb0066035a03fc0b722ea00d403f81cb0e02072c05f800b0076006c6e684950336047c6e040bf801601f48ff841523e2109401d80bf045e17e4293820d20e20cbc8b040bf8042007c90b8e510b36395a03fc035017e1dc403f803b00660f0c89b91310b36413a05fc07f00660f0c89885271c8901fe03f809b00660f0c34f409b8ee2266203fc07f0066026c05f822f0786031205fc0331c8a109472c409b806617e431f407f806647c43f784151c8a17e48974035806a0084037807f0136011c908806f00c6069404f409b804201bc023921100c60084037807d004d01fe010806f008e018c0199211005d00d6010806f006a01fc8ba80bf0042036406e864b0646039c04d40dd800a027c70e8283215d036601080bf01b2039c85790b101ba097c8b683230206239c16082bf215a0bac16181d10c7a1302081c02100de42d42cd80c3044d039e05f80210e424a4a06cc3d9000a321c70e86df215d02fe06c80210786427c05f806e81b300840028027013a42ba03fc035004201bc8f8840500fe0364296821d07b2321c1f040d9804201bc8f8840501b2087406ec20921610366010821d07b201bc8f8840501b246ec05d87210d7a0f7206cc06f17a214743908e231c3e15840dc407f806a0874010806f23e201fc20a909e80ff0084037807f017f485c061801e80ff00840378bd10a3a47c405f91bb242e007c8ff83eb00fd02fe010806f17a2147439c87a4815b003410b80f502c60d3a02ac0070c960b8402a85050fba04d407a40538ac2037201ac021003a014a010c1c7004218b432f89a5006a0d242d78241060a0c341608157072a0c441538213051d00d6028802101e200d408880330c5a041c32f92c7021203841a1839d057e154c16188e701ce133c08640358042239c01a80210c5a041c06c81b105ae03840888119021202b41a180bf03f2197c019831d0582154c1ca83d50f1616342e99179023502b6010862d020e06c416b80e1017e07e40ed81190066) (q (ReplayFast.packedGroup 6 0x71c0cc8083009a19bc614834702062ee2005c663001a0104038806b0042027c01d8f8b00163e0c2128f7705b6007c48e810880e3002c00683d3001a008404f806b0cde104c03883ef075208445d04071801a00ec337801b07de3a32035c04100663e04006866f00360fbc74140418066002c0208f8d084a0e147bc87211bb50106006800b07a60cac019800b001a008404f803b1f2a3e442128f7f113a24747cb400b801a008404f81dd003a006c0d58229001a008404f803b1e7239d41c282310016373c795866301321acc00f82cf1e590036020806b0019017e01980ec80830224006403d963a029201ccf5d10d2389a00bc66300be0eec1e582d503120c543e3870a801b003401e80a5002e00e40c7403f800a036a01cc033007a029410283ad01b603bc0668039089e05bc48e809d005900e601e80a51a56005e00b8039089218ac21b4039806600e416687d88073036c0198017007a029400589c3164240ca00bc03d014a00cc10280cd002e010401c82cd007d0106019803d014a113c715824501e500e6019803d014a081406680170072113c020891d1c560d2408080f5048a17d408789df07562af2020c033007a029422780c6807300cc01e80a5001a08140668017070a38ac01c803f8bea10ba00bc205007a033400b8033007a0294227816f1c55005e01e84ef0149003600b8033040a069c00680711ec2004c1189237007e012416e8041057a06f415f85af06e9005e3198017046249fc04781070a164b12038c0cf00e20354019803d040a033407f86d113be0f8a038c1a7040a0354006403d923a013401e80cb006600b418c90d5082640cc0388e2b0bc602043a692111ec1010e0a68af7009a19bc111815f044900f601e84c70086008a01ec04d01f21dfc01e804b0032484479340f9840a0c6406840398072045407c8721014903e601c811500de018c87783f504ca0f6c86440f79c5621a47b040db806602b6056884281af195c123802c815b03dc05680f921e502b686f90f301b6437c87980ad01f6423a056c0d7015a38d207bc03321e6047c86f81051c6a03ec07b908e820b118405690de81ef00cc87980d701b7036c7b340d7806643cc06b802d05c20afc07b8323207a0d1c59690d081f3002c05291ff242e40f206bc03321e6139406b40f781f200b406d8f670c960c8c07d908f015a38d459690d101ee041405240f7800e203206dc0ad1c6a03e401680fb211e139c36f80a50c521fdc33090f901b6012c1b280f7009a434207dc0f90da200b207cc4e5098e035a056c03321e611fc01990f309ce3d9c272802d09be0b8432584ad071a0404056402583de0092070c00f02fd036601080a480ab192c256816700460154296803881af11fc879407588c2029201ec66f09260f9c239400d81a200f460d80d1007a01d405282310162037400687211c2501d6359803d80de01d401e85e3014900f6025803d0da200b40a8888d1c6a380424a91bb032238ba03ac07500dd034686280cd0d660ae2066cfc5218a029401990d5019a0b341368534815f0014817408782d603e203bc7190059009e03780b1004d01c648e81608003006c000406d8042007a034c005242e40ba021c62d015e035c12080d8805708bc0688068800b02e41d680770696001443492e104de00ac032803b1c2a0e2c84986df212100ae002826f06964b84011886923220b0c1d6804300560014137834b25c2008c914802d00ee029403688692322482c16183ad089e02ec71580710ef21bca038c65f0eea1dbc089869107320ac407d402b800a09bc1a592e1004621a4914802d075a4644161865f0056008c021406d800a09bc1a592e1004648a4434919105860eb432f844900da00b40158043a10643143ce8e268057008c1d68077014a4644161834b085e154c3bb877500861de40a486f3010200ac715406d80ca00ec1c583e3212100ae37990c9045e016a002d19124160c3c32f802b234e18a431682e9004608041dc837106de2ec407085530232021c34b84492322482c18782e9078a0ee40158023075a01dc17e80710f560a248ff806d231211e408d80650076001484b411b804610ac05240878c424644905830f0cfe021c11582b682334644905830f234e18b4100865f0c520ba45d883c5077200ac011862102320bf43d58727160e30cc1fe41198cbe00ac8d3862d004603848c8920b061e18a4174820117620dbc1dc80770d2e2b7423b845109760bf439383fc82271a6434984bd15b9038632f919124160c3c1a58c410eea0e743c680e105d1010e1a581450286010c0c3402b869616842c3802b0ee9042e1b78367060503fe052844f00ea38aa07ac22901e7112414c87d8818f2ea4715409d9c56389c4468e3480cf0294227806707c634ac21784e721a2158c7ad92292059024601990c909d200cc86484cd0a3a11fc94b90c480cf02fc016c02d21ea019c03180a480cf044c01690f50216436c3908e310ee2485c81c402d806643c4033802d011b485c052402d805a047c86d402d805a422c04690cd0122029429c8e31045e045c04880a5006643c492f8007034a3d92048c03321e2019c2b18ae10096480c8ba8e3080cf019c3b8903880cf38c404690cd005a184c845402d8d02044c016804b21f6019c052809121b6037c9598e308123019c052809121f5) (ReplayFast.packedGroup 6 0x3401080390076063c1c29211000100ee003800d004201240c74039807212342ac4039806600c4003800d0042007401c860b18ae0304301858b0076007c00d8eed0832483a01dc03b053500e6244812e8003000400681c7068e0ecc01c810b093a051c201803b958a09a201cc00d038e01241a383b3021601ec0a340318e7a001a00ec007006600e40068385003a00bc01887211be500c60068385004200ec018818e8077003400e80c109ce259436f8dfc8073003400d801d005e3a64019800d01620114908800b005e007433e8ff2806301242a49211001500be02692110003018c0004007805e034c0178021134200c401d800724be00bc01c83d900aa036201dc03b0cfa00e2018c03b000e45cc8ff8031242e380a018c721007100be0198007007600e41ec8031013601bc92f91ff212601b4236802e800f00ec01c8031000e002433e8f4a807700cc01890950042034c8644039878600e4018909100420c1c8624039878600c430a4037808e124c4b8840507be112439f8846806300cc0d38023002200e401b801b003a00c474a8047034a48447944031807200c401b403980660f0c0d380230c36004201bc03700663f62018c033034e008c00883d9007219f401880530036030c76f403980660f640d38023002200ec01784e7006e2c747f140378066069c011801d002100c67b5802f1ed100ae093843b0ec500962728070802300440308025092a132a012c5390023018403480a500220094018802b01b6158401c802d0c521fdc01b864b05c2010438684df163900de6e98f630a3e00da01cc011004a00c4052802b01b600e444680688023018400683d9007e00f40088e24807f010c034803f0c5e0f9403440438f3e01a401f802d00c21c646e9403d814a018403481a7019e005401e9281003e21a424a803f056500f6052803d01b602e4021403d89be02940308039007a02ac6e9403d89be01a40ba8d2a807301a403081a7007100c601980a5004a00ac06d806100d2033c4b28d211a4a00f427189df09c218a43fb90d9052234ac23d847d006100960528069001a4314012803f182900e6052856100723d7400f832f00f2015a01bd175006d015e713805721b10106191804101b50186006861300fe00b4048807f005a01d406d80690c2600347ad806b014a0184012406b801a01ac06884e516fa1f54816407f80d201d406d881d0cc2226c052407580e201a430980b9113a034201fc0a5034e158c2b0803f003d01ae05980a280d300cc0358e2b00d20294019800d219208bc03190ef1302045a035c0690a720292034c03300d20f0c86a406980661c847158771006601a437d87f721de003486483d900561c8421385f515c203a401b40698066003486483d90056036c39080331c56109c00690c9034e01a47b080f70a5a007c5aa84c3069901a601984f1039a0b242d38ab903b61bc487684050e6608d2015c03300d2010c015810d00661b7c71580330c0203d41f1402b80663f240198019006e001c01580e880d3010c0d3842700d5010e019806921a90046019800d2192010c86580110ee240b2008c01122e6012c0c880748087003403f80431eb501fe019800d01ae4322038c9a50059005e314801680d700144d2801f0cee00b2033c1b11c01015e570852d0095013e92f806e808702a453d402f804a0084021802f009e3d2c01d8f750ac2480c3b88dd4809f013c012802f2452015c00d800723fe3baa02bc025005e21a402185612406006c00391ff1b79013e0128021008600bc0278f691e963dc401d888d1ee9013e30d88690042015c84c8e3d0076113c027405790d202fc00e844f1bd9009601980251ed201ac8624025808600bc02b8f5b00ce14f40128b1d1ee9009601980671ee2008c05e91d109a6464496380e51ee60b0c0128cc91edd019e01985170045015e019886900ae008c0338e2480af21a416e919105ba015c22780c91c49015e0098029009f34ac05f9120808700cc880910b005e00cc7b688690e4238e2017c033005e013c02183c300a644048858f6d2192445c0109095007603145bb82cf090238e42968ee080a70f0c027804300ae029406c90931ed643fc01d911300a6134426791a1221e0b843258323000e094a02bc04f242e010a027c033009e00cc011807100ae3db2038c05500e2485c79f4071806601ae02b802280ab00cc011910b1ed643fc02a8499221e44443fd8fd6809f0fb4011402f878600ba021c06d205900be019802f0086026c02780a500ae3daa027c033005e010c04d806b009e485c81f406b80663db4864805785ba0322027d217205a3cfc05380552092411c3fd8f9c808700cc0d38023003e0234864402f8042007c0218021038e013c01790930e423852027c03b00ae013c04a803480af00cc880910b1c720b3c03f40438066008400f8043003a3f64027c01b242e3b7a021c0330a5a3dac90b8f6c806f00dc02540418ef21d8a017d08300ca4242000c00b001a0084073866f009a00040378033012e044401740018d6600340e381990cde039c010800113ca038c19f828f07960aac48e804305d211742338a8b0d26188402781810ea6021a000c04d001a039c0198041038e0664337800b045208ec03580b50776000431480570f1e1a3c05b4001a3fa0002035c23b001a071c0fb4041801a))) (q (ReplayFast.packedGroup 5 0xcc0058021000600242be81b1120a0b747ae800f205e0014136800c801f00cc0108009120a06c416e8f5d0afa029486a856300190026004800e801b00cc03b90d4801300cc0108323001a00b402880a521aa03c47ae805d0c1e0022007c03300420144052862d001e437c136803300024354106820f1a5610c43b2876304521124352877912324362007c033004201440528e270c5a4354002850b205e3d742b1919c801302bc86f40038016000c0198021015a0024012847e801300cc01080ad001e00cc01080a50da200b4963800900261f9455c8e2b1ec24b8416e834300be1a8407040138066008491b80a5080a489c22787d725d9003e01980210012497c3ec40038016003c0048002801b0b7c15f4003800200cc010800d01b2004c7b08029005a005c819832f074a0834107857d000638ac02380590096024c0904017801a240406c40138026240400080330026008481987cd04520b7431681c4801f002c00680d9001e0084031801324be012c16e8019000200847e6862d239e49d2007c47f0066002c01086d113b500360198021001a005c06f89651ba6003c58e802913b5005e019800d0042109c3aa86d10756277c00b810f0bea480c2178e2b04a203d455e40178066008400686d1005a3d8407584b11c5500360198021001a34c46968013019e005c07b844f24061f941f1842d0aaa156c29984a10c5a17f43fa801b02aa2ac402d401b800218b40098ab10419005e0008033001a109c3aa8021206617d4590832f15762d543e68b7708921d8c35282290c5a1de448c90ee801b033c0108d2b089e003400b82dd00cd005e0008561065e19dc015400d9a5621a405d850a801700cc01180070102420c006800b014a00148478561002e00cc0038023001a002c0528005211e04cc040401790d2480c709400b806601bc01180070016420a006c0330046001c8418017001a029200bc0330046406c01980810046005c06e8677043a00b200bc0330102158c0378023234200b429689a51c26037c847400d8066020401b806e801700dc040400780ca0006005800100c6001c0588031001a030400e801b011600d2005c033000e003400080b10062002a000c033000e00c4000800d003a1572005c01d0d3d0006003802f000e0004005866305b600cc0038045003a00c400680c1242227ac00b8072801700040058409000d002e01c800700160074018800d0042009c44d80330062001c00680c1003a008489e81dd035a0b0c1c282bf07663934191801f13d6467201cc00700160074018800d018200e422c851d25060cac89f4039923a001a000c007001a00c400e8141000e) (q (ReplayFast.packedGroup 2 0x4319808500090006000806500de000c07e800909d60372004c033000603f400480a5002a020403791ff031d00260018015009d00160008065000a0024037807d000500160198009000603f4002908f211a020405284af1f5d0016019800301fa0024040806f04660294002818e80130354001c00b01a6) (ReplayFast.packedGroup 0 0x1c05080110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37322 : (runProg 6 (evenMask 217) (s37322,get4 s37322 0) p37322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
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
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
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
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h73 h75 h89 h99 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s37322 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3509,(R Z7379 u75 75),(R u65 Z20 65)⟩,⟨(R u68 Z1034 68),Z5213,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6052,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2473 112),Z6933,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z296,Z3864,Z7489,Z296⟩,⟨Z1190,Z5369,Z1190,Z1190⟩,⟨Z1993,Z6196,Z1993,Z1993⟩,⟨(R u118 Z2773 118),Z7045,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z522,Z4848,Z7645,Z522⟩,⟨(R u32 Z1419 32),Z5579,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,Z6361,Z2170,Z2170⟩,⟨Z2991,Z7149,Z2991,Z2991⟩⟩,⟨⟨Z742,Z5061,Z742,Z742⟩,⟨(R u32 Z1576 32),Z5787,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,Z6608,Z2337,Z2337⟩,⟨(R Z3180 u54 54),Z7265,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3572,Z7403,(R u68 Z179 68)⟩,⟨(R Z1090 u81 81),Z5238,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1856,Z6100,Z1856,Z1856⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6957,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z335,Z4734,Z7524,Z335⟩,⟨(R u32 Z1219 32),Z5414,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),(R Z6248 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2796,(R Z7065 u75 75),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4904,Z7686,(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1458 96),Z5652,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,Z6409,Z2205,Z2205⟩,⟨Z3031,Z7172,Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5097,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1627 32),Z5832,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),Z6668,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3228,(R Z7299 u75 75),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3660,Z7426,(R u65 Z227 65)⟩,⟨(R u118 Z1128 118),Z5272,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1919 u97 97),Z6124,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6981,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u68 Z380 68),Z4759,Z7563,(R u68 Z380 68)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5505,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),(R Z6292 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2835 u115 115),Z7088,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z666 u73 73),Z4922,Z7768,(R Z666 u73 73)⟩,⟨(R u89 Z1504 89),Z5713,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2273 112),Z6445,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,Z7192,Z3075,Z3075⟩⟩,⟨⟨(R Z932 u81 81),Z5137,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1647 96),Z5859,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6893,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7319 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z277,Z3760,Z7465,Z277⟩,⟨Z1163,Z5309,Z1163,Z1163⟩,⟨Z1955,Z6160,Z1955,Z1955⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7021,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z498,Z4782,Z7605,Z498⟩,⟨(R u89 Z1343 89),Z5550,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2140,Z6326,Z2140,Z2140⟩,⟨Z2891,Z7111,Z2891,Z2891⟩⟩,⟨⟨Z707,Z5001,Z7839,Z707⟩,⟨(R u32 Z1533 32),Z5746,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z6484,Z2312,Z2312⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7220,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1004,Z5178,Z1004,Z1004⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5942,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2436 112),Z6914,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,(R Z7341 u75 75),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3515,(R Z7384 u75 75),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5224,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R Z1839 u35 35),Z6062,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2477 112),Z6940,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z300,Z3876,Z7497,Z300⟩,⟨Z1196,Z5375,Z1196,Z1196⟩,⟨(R u99 Z2004 99),Z6212,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u118 Z2777 118),Z7050,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z569,Z4858,Z7651,Z569⟩,⟨(R u32 Z1430 32),Z5583,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2177,Z6372,Z2177,Z2177⟩,⟨(R Z2995 u121 121),Z7154,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z765,Z5065,Z765,Z765⟩,⟨(R u32 Z1581 32),Z5796,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,Z6620,Z2341,Z2341⟩,⟨(R u118 Z3189 118),Z7270,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3595,Z7408,(R u68 Z184 68)⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨Z1873,(R Z6108 u75 75),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6963,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z342,Z4738,Z7530,Z342⟩,⟨(R u96 Z1235 96),Z5422,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),(R Z6262 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7069,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4908,Z7744,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1480,Z5675,Z1480,Z1480⟩,⟨(R u99 Z2226 99),Z6418,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7176 u75 75),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z894,Z5106,Z894,Z894⟩,⟨(R u32 Z1632 32),Z5837,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2363 48),Z6700,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3236,(R Z7304 u75 75),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3679,Z7432,(R u65 Z237 65)⟩,⟨(R u118 Z1134 118),Z5287,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨Z2671,Z6998,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z392 68),Z4763,Z7571,(R u68 Z392 68)⟩,⟨Z1327,Z5520,Z1327,Z1327⟩,⟨Z2084,Z6300,Z2084,Z2084⟩,⟨Z2840,Z7093,Z2840,Z2840⟩⟩,⟨⟨Z671,Z4927,Z7802,Z671⟩,⟨(R u89 Z1510 89),Z5720,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2280 112),Z6454,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3093,Z7202,Z3093,Z3093⟩⟩,⟨⟨Z941,Z5141,Z941,Z941⟩,⟨(R u96 Z1651 96),Z5865,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),Z6898,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7325 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z284,Z3764,Z7470,Z284⟩,⟨Z1173,Z5328,Z1173,Z1173⟩,⟨Z1959,Z6166,Z1959,Z1959⟩,⟨(R u113 Z2720 113),Z7026,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z504,Z4799,Z7610,Z504⟩,⟨Z1359,Z5562,Z1359,Z1359⟩,⟨Z2146,Z6338,Z2146,Z2146⟩,⟨Z2962,Z7116,Z2962,Z2962⟩⟩,⟨⟨Z718,Z5022,Z718,Z718⟩,⟨(R u96 Z1547 96),Z5750,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2316,Z6490,Z2316,Z2316⟩,⟨Z3141,Z7228,Z3141,Z3141⟩⟩,⟨⟨Z1016,Z5186,Z1016,Z1016⟩,⟨Z1751,Z6029,Z1751,Z1751⟩,⟨(R u48 Z2458 48),(R Z6918 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,(R Z7356 u75 75),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3531,(R Z7392 u75 75),(R u65 Z68 65)⟩,⟨Z1070,Z5228,Z1070,Z1070⟩,⟨(R u99 Z1846 99),Z6076,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2481 112),Z6945,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z310,Z3880,Z7502,Z310⟩,⟨Z1200,Z5399,Z1200,Z1200⟩,⟨(R u99 Z2015 99),(R Z6234 u75 75),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u118 Z2781 118),(R Z7054 u75 75),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z591 u4 4),Z4878,Z7665,(R Z591 u4 4)⟩,⟨(R u96 Z1444 96),Z5597,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2183,Z6388,Z2183,Z2183⟩,⟨Z3005,Z7159,Z3005,Z3005⟩⟩,⟨⟨Z774,Z5069,Z774,Z774⟩,⟨(R u96 Z1601 96),Z5813,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2345,Z6632,Z2345,Z2345⟩,⟨(R u118 Z3202 118),Z7277,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3617,Z7415,(R u68 (R Z188 u67 67) 68)⟩,⟨Z1116,Z5260,Z1116,Z1116⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6114,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2557 113),Z6968,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4744,Z7543,(R Z349 u67 67)⟩,⟨(R u96 Z1242 96),Z5453,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R Z6268 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2817,Z7076,Z2817,Z2817⟩⟩,⟨⟨Z652,Z4913,Z7750,Z652⟩,⟨(R Z1489 u25 25),Z5686,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2249 48),Z6423,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7182 u75 75),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z920,Z5111,Z920,Z920⟩,⟨(R u32 Z1637 32),Z5844,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2377 112),Z6710,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3259,(R Z7308 u75 75),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z247,Z3708,Z7447,Z247⟩,⟨(R u118 Z1140 118),Z5293,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1937,Z6143,Z1937,Z1937⟩,⟨(R Z2675 u115 115),Z7012,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z471,Z4770,Z7577,Z471⟩,⟨(R u89 Z1335 89),Z5534,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6310,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2864 u54 54),Z7099,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z679,Z4932,Z7812,Z679⟩,⟨Z1519,Z5728,Z1519,Z1519⟩,⟨(R u112 Z2287 112),Z6464,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3103,Z7208,Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5146,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1655 96),Z5869,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6903,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,(R Z7330 u75 75),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z288,Z3830,Z7475,Z288⟩,⟨Z1180,Z5335,Z1180,Z1180⟩,⟨Z1968,Z6174,Z1968,Z1968⟩,⟨(R u118 Z2762 118),Z7035,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R Z508 u73 73),Z4815,Z7615,(R Z508 u73 73)⟩,⟨(R Z1382 u25 25),Z5568,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2156,Z6345,Z2156,Z2156⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7131,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z723,Z5049,Z723,Z723⟩,⟨(R u96 Z1557 96),Z5760,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z6544,Z2327,Z2327⟩,⟨(R Z3154 u121 121),Z7235,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u68 Z1021 68),Z5197,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1759 u97 97),(R Z6037 u75 75),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2464 48),(R Z6924 u75 75),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3454,(R Z7361 u75 75),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3542,(R Z7397 u75 75),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1082,Z5233,Z1082,Z1082⟩,⟨(R u99 (R u68 Z1851 68) 99),Z6092,(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨(R u112 Z2485 112),Z6952,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z328,Z3884,Z7509,Z328⟩,⟨(R u32 Z1212 32),Z5410,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u99 Z2021 99),(R Z6242 u75 75),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u118 Z2785 118),(R Z7060 u75 75),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z621,Z4896,Z7670,Z621⟩,⟨(R u96 Z1451 96),Z5635,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2187,Z6398,Z2187,Z2187⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7167,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5077,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z5827,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z6648,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3223,(R Z7293 u75 75),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3653,Z7420,(R u68 (R Z192 u67 67) 68)⟩,⟨Z1122,Z5264,Z1122,Z1122⟩,⟨Z1906,Z6119,Z1906,Z1906⟩,⟨Z2646,Z6975,Z2646,Z2646⟩⟩,⟨⟨(R Z375 u4 4),Z4749,Z7549,(R Z375 u4 4)⟩,⟨(R u89 Z1281 89),Z5484,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2065 112),(R Z6282 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2827,Z7081,Z2827,Z2827⟩⟩,⟨⟨Z659,Z4918,Z7756,Z659⟩,⟨(R u89 Z1499 89),Z5704,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2259 48),Z6436,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3056,(R Z7187 u75 75),Z3056,Z3056⟩⟩,⟨⟨Z926,Z5122,Z926,Z926⟩,⟨(R u96 Z1643 96),Z5849,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z6887,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R Z7314 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z267,Z3733,Z7452,Z267⟩,⟨Z1149,Z5304,Z1149,Z1149⟩,⟨(R Z1950 u54 54),Z6154,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2679 u115 115),Z7016,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4775,Z7593,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u89 Z1339 89),Z5540,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6321,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u118 Z2869 118),Z7104,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z697,Z4936,Z7820,Z697⟩,⟨(R u32 Z1523 32),Z5733,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,Z6478,Z2308,Z2308⟩,⟨Z3109,Z7214,Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5164,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1712,Z5879,Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z6909,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3393,(R Z7336 u75 75),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z292,Z3860,Z7485,Z292⟩,⟨Z1186,Z5339,Z1186,Z1186⟩,⟨Z1977,Z6184,Z1977,Z1977⟩,⟨(R u118 Z2769 118),Z7039,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z518,Z4824,Z7629,Z518⟩,⟨(R u89 Z1399 89),Z5573,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2164,Z6349,Z2164,Z2164⟩,⟨Z2985,Z7136,Z2985,Z2985⟩⟩,⟨⟨Z738,Z5057,Z738,Z738⟩,⟨(R u96 Z1561 96),Z5780,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2331,Z6564,Z2331,Z2331⟩,⟨Z3158,Z7250,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z1027 68),Z5203,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z1763 u97 97),Z6048,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2468 48),(R Z6929 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3462,(R Z7374 u75 75),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3510,(R Z7380 u75 75),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1037,Z5215,Z1037,Z1037⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6053,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2474 112),Z6934,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z297,Z3873,Z7491,Z297⟩,⟨Z1192,Z5370,Z1192,Z1192⟩,⟨Z1997,Z6201,Z1997,Z1997⟩,⟨(R u118 Z2774 118),Z7046,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u3 Z529 3),Z4850,Z7648,(R u3 Z529 3)⟩,⟨(R u32 Z1420 32),Z5580,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2171,Z6362,Z2171,Z2171⟩,⟨Z2992,Z7150,Z2992,Z2992⟩⟩,⟨⟨Z747,Z5062,Z747,Z747⟩,⟨(R u32 Z1578 32),Z5788,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,Z6613,Z2338,Z2338⟩,⟨Z3181,Z7266,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3575,Z7404,(R u68 Z180 68)⟩,⟨(R Z1091 u81 81),Z5240,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u68 Z1857 68),Z6102,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2550 113),Z6958,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z336,Z4735,Z7527,Z336⟩,⟨(R u32 Z1221 32),Z5415,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),(R Z6253 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2797,(R Z7066 u75 75),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4905,Z7687,(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1466,Z5658,Z1466,Z1466⟩,⟨Z2208,Z6410,Z2208,Z2208⟩,⟨Z3032,(R Z7173 u75 75),Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5100,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z5833,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6672,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3229,(R Z7300 u75 75),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3672,Z7427,(R u65 Z231 65)⟩,⟨(R u118 Z1130 118),Z5277,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1920 u97 97),Z6129,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6993,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u68 Z385 68),Z4760,Z7566,(R u68 Z385 68)⟩,⟨Z1307,Z5508,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z6293,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2836 u115 115),Z7089,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z667 u73 73),Z4923,Z7799,(R Z667 u73 73)⟩,⟨(R u89 Z1505 89),Z5714,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2274 112),Z6446,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3077,Z7195,Z3077,Z3077⟩⟩,⟨⟨(R Z933 u81 81),Z5138,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1648 96),Z5862,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6894,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7320 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z281,Z3761,Z7466,Z281⟩,⟨Z1164,Z5311,Z1164,Z1164⟩,⟨(R u118 Z1956 118),Z6162,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7023,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z500,Z4783,Z7606,Z500⟩,⟨Z1348,Z5558,Z1348,Z1348⟩,⟨Z2143,Z6328,Z2143,Z2143⟩,⟨Z2946,Z7112,Z2946,Z2946⟩⟩,⟨⟨Z714,Z5007,Z714,Z714⟩,⟨(R u32 Z1534 32),Z5747,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6486,Z2313,Z2313⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7223,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1010 u4 4),Z5183,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5943,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2437 112),Z6915,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,(R Z7342 u75 75),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3527,(R Z7385 u75 75),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5225,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1843 u4 4) u35 35),Z6070,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R u112 Z2478 112),Z6942,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3877,Z7498,(R u3 Z305 3)⟩,⟨Z1197,Z5381,Z1197,Z1197⟩,⟨(R u99 Z2009 99),Z6224,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u118 Z2778 118),Z7051,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z586 u4 4),Z4868,Z7660,(R Z586 u4 4)⟩,⟨(R u32 Z1431 32),Z5584,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z6373,Z2179,Z2179⟩,⟨(R Z2996 u121 121),Z7155,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z771 u75 75),Z5066,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1582 32),Z5801,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,Z6624,Z2342,Z2342⟩,⟨(R u118 Z3192 118),Z7271,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3614,Z7410,(R u68 Z185 68)⟩,⟨Z1096,Z5253,Z1096,Z1096⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6110,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6964,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z346,Z4740,Z7539,Z346⟩,⟨(R u96 Z1236 96),Z5423,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),(R Z6264 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7072,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z646,Z4910,Z7745,Z646⟩,⟨Z1481,Z5679,Z1481,Z1481⟩,⟨(R u99 Z2229 99),Z6420,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7178 u75 75),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5107,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1633 32),Z5838,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),Z6704,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3248,(R Z7305 u75 75),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3683,Z7433,(R u65 Z238 65)⟩,⟨(R u118 Z1137 118),Z5288,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1925,Z6140,Z1925,Z1925⟩,⟨Z2672,Z6999,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z398 68),Z4767,Z7574,(R u68 Z398 68)⟩,⟨(R Z1328 u25 25),Z5526,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6301,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2846,Z7094,Z2846,Z2846⟩⟩,⟨⟨Z676,Z4928,Z7804,Z676⟩,⟨(R u89 Z1511 89),Z5723,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2281 112),Z6456,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3099,Z7203,Z3099,Z3099⟩⟩,⟨⟨(R u3 Z942 3),Z5143,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1652 96),Z5866,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6899,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,(R Z7326 u75 75),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z285,Z3827,Z7471,Z285⟩,⟨Z1175,Z5330,Z1175,Z1175⟩,⟨(R u118 Z1960 118),Z6168,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2724 113),Z7031,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z505,Z4805,Z7611,Z505⟩,⟨Z1360,Z5563,Z1360,Z1360⟩,⟨Z2151,Z6340,Z2151,Z2151⟩,⟨Z2965,Z7117,Z2965,Z2965⟩⟩,⟨⟨Z719,Z5024,Z719,Z719⟩,⟨(R u96 Z1548 96),Z5751,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2317,Z6492,Z2317,Z2317⟩,⟨Z3147,Z7230,Z3147,Z3147⟩⟩,⟨⟨Z1017,Z5188,Z1017,Z1017⟩,⟨Z1754,Z6030,Z1754,Z1754⟩,⟨(R u48 Z2460 48),(R Z6919 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3439,(R Z7358 u75 75),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3533,(R Z7393 u75 75),(R u65 Z69 65)⟩,⟨Z1071,Z5230,Z1071,Z1071⟩,⟨(R u99 Z1847 99),Z6080,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u112 Z2482 112),Z6946,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u3 Z317 3),Z3881,Z7504,(R u3 Z317 3)⟩,⟨(R u32 Z1203 32),Z5400,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u99 Z2016 99),(R Z6236 u75 75),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u118 Z2782 118),(R Z7055 u75 75),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u68 Z605 68),Z4879,Z7666,(R u68 Z605 68)⟩,⟨(R u96 Z1445 96),Z5603,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2184,Z6389,Z2184,Z2184⟩,⟨Z3006,Z7160,Z3006,Z3006⟩⟩,⟨⟨(R Z775 u75 75),Z5070,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1602 96),Z5815,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2346,Z6640,Z2346,Z2346⟩,⟨Z3207,Z7279,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3618,Z7416,(R u68 (R Z189 u67 67) 68)⟩,⟨(R Z1117 u54 54),Z5261,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1899,Z6116,Z1899,Z1899⟩,⟨(R u113 Z2558 113),Z6969,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4746,Z7544,(R Z351 u67 67)⟩,⟨(R u96 Z1244 96),Z5459,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),(R Z6270 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2821,Z7078,Z2821,Z2821⟩⟩,⟨⟨Z653,Z4914,Z7751,Z653⟩,⟨Z1490,Z5692,Z1490,Z1490⟩,⟨(R u48 Z2253 48),Z6424,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,(R Z7184 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z922,Z5114,Z922,Z922⟩,⟨(R u32 Z1638 32),Z5846,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),Z6712,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3260,(R Z7310 u75 75),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z261,Z3710,Z7449,Z261⟩,⟨(R u118 Z1141 118),Z5297,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1942,Z6144,Z1942,Z1942⟩,⟨(R Z2676 u115 115),Z7013,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z472,Z4771,Z7589,Z472⟩,⟨(R u89 Z1336 89),Z5537,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2110,Z6312,Z2110,Z2110⟩,⟨Z2865,Z7100,Z2865,Z2865⟩⟩,⟨⟨Z680,Z4933,Z7813,Z680⟩,⟨(R u32 Z1520 32),Z5730,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z6465,Z2295,Z2295⟩,⟨Z3104,Z7211,Z3104,Z3104⟩⟩,⟨⟨Z967,Z5147,Z967,Z967⟩,⟨(R u96 Z1656 96),Z5870,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z6904,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,(R Z7331 u75 75),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z289,Z3831,Z7478,Z289⟩,⟨Z1181,Z5336,Z1181,Z1181⟩,⟨(R u118 Z1969 118),Z6176,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2763 118),Z7036,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R Z509 u73 73),Z4817,Z7617,(R Z509 u73 73)⟩,⟨(R u89 Z1388 89),Z5569,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2158,Z6346,Z2158,Z2158⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7133,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z735,Z5050,Z735,Z735⟩,⟨(R u96 Z1558 96),Z5770,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,Z6548,Z2328,Z2328⟩,⟨Z3155,Z7236,Z3155,Z3155⟩⟩,⟨⟨Z1022,Z5198,Z1022,Z1022⟩,⟨(R Z1760 u97 97),(R Z6038 u75 75),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2465 48),(R Z6925 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3456,(R Z7370 u75 75),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3564,Z7398,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1083,Z5234,Z1083,Z1083⟩,⟨(R u99 Z1852 99),Z6096,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u112 Z2487 112),Z6953,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z329,Z3885,Z7510,Z329⟩,⟨(R u32 Z1215 32),Z5411,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u99 Z2022 99),(R Z6244 u75 75),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R u118 Z2786 118),(R Z7061 u75 75),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z622,Z4897,Z7671,Z622⟩,⟨(R u96 Z1452 96),Z5646,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2188,Z6400,Z2188,Z2188⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7168,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5083,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5828,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z6652,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3224,(R Z7294 u75 75),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3654,Z7421,(R u65 Z221 65)⟩,⟨(R u118 Z1125 118),Z5265,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1907,Z6120,Z1907,Z1907⟩,⟨Z2647,Z6978,Z2647,Z2647⟩⟩,⟨⟨Z377,Z4751,Z7550,Z377⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5487,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),(R Z6284 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2828,Z7082,Z2828,Z2828⟩⟩,⟨⟨Z660,Z4919,Z7757,Z660⟩,⟨Z1500,Z5706,Z1500,Z1500⟩,⟨(R u48 Z2260 48),Z6437,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3061,Z7188,Z3061,Z3061⟩⟩,⟨⟨Z927,Z5127,Z927,Z927⟩,⟨(R u96 Z1644 96),Z5850,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6888,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7316 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3735,Z7461,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1152,Z5305,Z1152,Z1152⟩,⟨Z1951,Z6156,Z1951,Z1951⟩,⟨Z2680,Z7018,Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4777,Z7594,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u89 Z1340 89),Z5541,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6322,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u118 Z2870 118),Z7105,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z702,Z4957,Z7827,Z702⟩,⟨(R u32 Z1530 32),Z5743,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2309,Z6480,Z2309,Z2309⟩,⟨Z3115,Z7215,Z3115,Z3115⟩⟩,⟨⟨Z989,Z5167,Z989,Z989⟩,⟨Z1723,Z5883,Z1723,Z1723⟩,⟨(R u112 Z2433 112),Z6910,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,(R Z7337 u75 75),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z293,Z3861,Z7486,Z293⟩,⟨Z1187,Z5362,Z1187,Z1187⟩,⟨Z1980,Z6185,Z1980,Z1980⟩,⟨(R u118 Z2770 118),Z7040,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z519,Z4825,Z7631,Z519⟩,⟨(R u89 Z1401 89),Z5574,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2167,Z6350,Z2167,Z2167⟩,⟨Z2988,Z7145,Z2988,Z2988⟩⟩,⟨⟨Z739,Z5058,Z739,Z739⟩,⟨(R u32 Z1573 32),Z5784,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2332,Z6568,Z2332,Z2332⟩,⟨Z3164,Z7251,Z3164,Z3164⟩⟩,⟨⟨Z1028,Z5205,Z1028,Z1028⟩,⟨(R u99 Z1796 99),Z6049,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2469 48),(R Z6930 u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3463,(R Z7375 u75 75),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3512,(R Z7381 u75 75),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1042,Z5217,Z1042,Z1042⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z6936,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z298,Z3874,Z7493,Z298⟩,⟨Z1193,Z5371,Z1193,Z1193⟩,⟨Z2001,Z6204,Z2001,Z2001⟩,⟨(R u118 Z2775 118),Z7047,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z4854,Z7649,(R (R Z535 u9 9) u139 139)⟩,⟨(R u32 Z1425 32),Z5581,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2172,Z6364,Z2172,Z2172⟩,⟨(R Z2993 u121 121),Z7151,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z748,Z5063,Z748,Z748⟩,⟨(R u32 Z1579 32),Z5791,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2339,Z6616,Z2339,Z2339⟩,⟨(R Z3182 u54 54),Z7268,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3589,Z7405,(R u68 Z181 68)⟩,⟨(R Z1093 u81 81),Z5242,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u68 Z1860 68),Z6104,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2551 113),Z6959,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z4736,Z7528,Z340⟩,⟨(R u96 Z1229 96),Z5416,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),(R Z6254 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2807,(R Z7067 u75 75),Z2807,Z2807⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4906,Z7741,(R (R Z642 u5 5) u141 141)⟩,⟨Z1475,Z5662,Z1475,Z1475⟩,⟨(R u99 Z2217 99),Z6411,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3035,(R Z7174 u75 75),Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5101,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z5834,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6692,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,(R Z7301 u75 75),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3675,Z7428,(R u65 Z232 65)⟩,⟨(R u118 Z1131 118),Z5280,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1922 u97 97),Z6130,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2666,Z6994,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z386 68),Z4761,Z7568,(R u68 Z386 68)⟩,⟨Z1324,Z5513,Z1324,Z1324⟩,⟨(R u112 Z2076 112),Z6294,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2838 u115 115),Z7091,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z669 u73 73),Z4924,Z7800,(R Z669 u73 73)⟩,⟨Z1507,Z5715,Z1507,Z1507⟩,⟨(R u112 Z2275 112),Z6448,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,Z7200,Z3078,Z3078⟩⟩,⟨⟨(R Z934 u81 81),Z5139,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1649 96),Z5863,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z6895,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7322 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z282,Z3762,Z7467,Z282⟩,⟨Z1167,Z5312,Z1167,Z1167⟩,⟨Z1957,Z6164,Z1957,Z1957⟩,⟨(R u113 Z2718 113),Z7024,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z501,Z4796,Z7608,Z501⟩,⟨Z1351,Z5559,Z1351,Z1351⟩,⟨Z2144,Z6334,Z2144,Z2144⟩,⟨Z2958,Z7114,Z2958,Z2958⟩⟩,⟨⟨Z715,Z5010,Z715,Z715⟩,⟨(R u32 Z1535 32),Z5748,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z6488,Z2314,Z2314⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7224,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1014 u4 4),Z5184,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1749,Z5946,Z1749,Z1749⟩,⟨(R u48 Z2456 48),Z6916,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,(R Z7354 u75 75),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3528,(R Z7386 u75 75),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5226,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1844 u4 4),Z6072,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2479 112),Z6943,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z308,Z3878,Z7499,Z308⟩,⟨Z1198,Z5389,Z1198,Z1198⟩,⟨(R u99 Z2010 99),Z6228,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u118 Z2779 118),Z7052,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z588,Z4869,Z7663,Z588⟩,⟨(R u32 Z1432 32),Z5585,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,Z6376,Z2180,Z2180⟩,⟨(R Z2997 u121 121),Z7156,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z772 u75 75),Z5067,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1599 96),Z5809,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,Z6625,Z2343,Z2343⟩,⟨(R u118 Z3193 118),Z7272,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3615,Z7411,(R u68 Z186 68)⟩,⟨Z1100,Z5258,Z1100,Z1100⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6112,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6965,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z347 u67 67),Z4742,Z7540,(R Z347 u67 67)⟩,⟨(R u96 Z1238 96),Z5427,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),(R Z6265 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7074,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z647,Z4911,Z7747,Z647⟩,⟨Z1482,Z5681,Z1482,Z1482⟩,⟨(R u99 Z2232 99),Z6421,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7180 u75 75),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5108,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1634 32),Z5840,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2375 112),Z6705,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3251,(R Z7306 u75 75),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3684,Z7445,(R u65 Z239 65)⟩,⟨Z1138,Z5291,Z1138,Z1138⟩,⟨Z1929,Z6141,Z1929,Z1929⟩,⟨Z2673,Z7000,Z2673,Z2673⟩⟩,⟨⟨Z403,Z4768,Z7575,Z403⟩,⟨(R Z1330 u25 25),Z5529,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6302,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2847,Z7095,Z2847,Z2847⟩⟩,⟨⟨Z677,Z4929,Z7805,Z677⟩,⟨Z1512,Z5724,Z1512,Z1512⟩,⟨(R u112 Z2285 112),Z6461,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3100,Z7205,Z3100,Z3100⟩⟩,⟨⟨(R u3 Z944 3),Z5144,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1653 96),Z5867,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z6900,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,(R Z7328 u75 75),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z286,Z3828,Z7472,Z286⟩,⟨Z1177,Z5332,Z1177,Z1177⟩,⟨Z1963,(R Z6170 u75 75),Z1963,Z1963⟩,⟨(R u113 Z2725 113),Z7032,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z506 u73 73),Z4808,Z7612,(R Z506 u73 73)⟩,⟨Z1380,Z5564,Z1380,Z1380⟩,⟨Z2153,Z6342,Z2153,Z2153⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7129,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z720,Z5028,Z720,Z720⟩,⟨(R u96 Z1549 96),Z5752,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2318,Z6538,Z2318,Z2318⟩,⟨(R Z3152 u121 121),Z7231,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u68 Z1018 68),Z5189,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1755,Z6032,Z1755,Z1755⟩,⟨(R u48 Z2461 48),(R Z6920 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3451,(R Z7359 u75 75),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3534,(R Z7395 u75 75),(R u65 Z70 65)⟩,⟨Z1076,Z5231,Z1076,Z1076⟩,⟨(R u99 (R u68 Z1848 68) 99),Z6088,(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨(R u112 Z2483 112),Z6947,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u3 Z319 3),Z3882,Z7505,(R u3 Z319 3)⟩,⟨(R u32 Z1209 32),Z5401,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2019,(R Z6237 u75 75),Z2019,Z2019⟩,⟨(R u118 Z2783 118),(R Z7056 u75 75),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R Z614 u75 75),Z4882,Z7667,(R Z614 u75 75)⟩,⟨(R u96 Z1446 96),Z5618,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2185,Z6392,Z2185,Z2185⟩,⟨Z3009,Z7161,Z3009,Z3009⟩⟩,⟨⟨Z777,Z5071,Z777,Z777⟩,⟨(R u96 Z1603 96),Z5816,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2347,Z6643,Z2347,Z2347⟩,⟨Z3211,Z7282,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3619,Z7417,(R u68 (R Z190 u67 67) 68)⟩,⟨(R Z1119 u54 54),Z5262,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1900,Z6117,Z1900,Z1900⟩,⟨Z2628,Z6970,Z2628,Z2628⟩⟩,⟨⟨Z353,Z4747,Z7545,Z353⟩,⟨(R u96 Z1245 96),Z5474,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),(R Z6272 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2822,Z7079,Z2822,Z2822⟩⟩,⟨⟨Z654,Z4916,Z7752,Z654⟩,⟨(R u89 Z1497 89),Z5700,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2254 48),Z6428,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3054,(R Z7185 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z923,Z5116,Z923,Z923⟩,⟨(R u32 Z1639 32),Z5847,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2385 112),(R Z6885 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3261,(R Z7312 u75 75),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z262,Z3712,Z7450,Z262⟩,⟨Z1142,Z5298,Z1142,Z1142⟩,⟨(R Z1945 u54 54),Z6146,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2677 u115 115),Z7014,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z475,Z4773,Z7590,Z475⟩,⟨(R u89 Z1337 89),Z5538,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6318,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z2866 u54 54),Z7101,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z694,Z4934,Z7816,Z694⟩,⟨(R u32 Z1521 32),Z5731,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2303,Z6468,Z2303,Z2303⟩,⟨Z3105,Z7212,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5158,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1657 96),Z5871,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z6905,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3341,(R Z7333 u75 75),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z290,Z3832,Z7483,Z290⟩,⟨Z1184,Z5337,Z1184,Z1184⟩,⟨(R u118 Z1970 118),Z6177,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2764 118),(R Z7037 u75 75),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R Z510 u73 73),Z4822,Z7627,(R Z510 u73 73)⟩,⟨(R u89 Z1390 89),Z5570,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2159,Z6347,Z2159,Z2159⟩,⟨Z2983,Z7134,Z2983,Z2983⟩⟩,⟨⟨Z736,Z5053,Z736,Z736⟩,⟨(R u96 Z1559 96),Z5771,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,Z6556,Z2329,Z2329⟩,⟨(R Z3156 u121 121),Z7237,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u68 Z1023 68),Z5199,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1761 u97 97),Z6042,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2466 48),(R Z6926 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3458,(R Z7371 u75 75),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3566,Z7399,(R u3 (R u1 Z102 1) 3)⟩,⟨Z1084,Z5236,Z1084,Z1084⟩,⟨(R u99 (R u68 Z1853 68) 99),Z6097,(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨(R u113 Z2507 113),Z6955,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z330,Z3886,Z7511,Z330⟩,⟨(R u32 Z1216 32),Z5412,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2027,(R Z6245 u75 75),Z2027,Z2027⟩,⟨Z2787,(R Z7062 u75 75),Z2787,Z2787⟩⟩,⟨⟨Z628,Z4900,Z7672,Z628⟩,⟨(R u96 Z1456 96),Z5649,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7170,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5091,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z5830,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z6660,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3225,(R Z7295 u75 75),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3656,Z7422,(R u65 Z225 65)⟩,⟨Z1126,Z5266,Z1126,Z1126⟩,⟨Z1911,Z6121,Z1911,Z1911⟩,⟨Z2648,Z6979,Z2648,Z2648⟩⟩,⟨⟨(R Z378 u4 4),Z4754,Z7551,(R Z378 u4 4)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5489,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),(R Z6288 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2833,Z7085,Z2833,Z2833⟩⟩,⟨⟨Z664,Z4920,Z7758,Z664⟩,⟨Z1501,Z5707,Z1501,Z1501⟩,⟨(R u48 Z2261 48),Z6440,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3066,Z7189,Z3066,Z3066⟩⟩,⟨⟨(R Z930 u81 81),Z5131,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1645 96),Z5851,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6889,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7317 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z275,Z3758,Z7462,Z275⟩,⟨Z1160,Z5306,Z1160,Z1160⟩,⟨(R u118 Z1953 118),Z6157,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7019,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4778,Z7595,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u89 Z1341 89),Z5547,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6323,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u118 Z2878 118),Z7106,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z705,Z4968,Z7829,Z705⟩,⟨(R u32 Z1531 32),Z5744,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2310,Z6481,Z2310,Z2310⟩,⟨Z3121,Z7217,Z3121,Z3121⟩⟩,⟨⟨Z993,Z5172,Z993,Z993⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5895,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2434 112),Z6911,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,(R Z7339 u75 75),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z294,Z3862,Z7487,Z294⟩,⟨Z1188,Z5363,Z1188,Z1188⟩,⟨Z1991,Z6186,Z1991,Z1991⟩,⟨(R u118 Z2771 118),Z7041,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u3 Z520 3),Z4831,Z7632,(R u3 Z520 3)⟩,⟨(R Z1411 u75 75),Z5576,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2168,Z6352,Z2168,Z2168⟩,⟨Z2989,Z7146,Z2989,Z2989⟩⟩,⟨⟨Z740,Z5059,Z740,Z740⟩,⟨(R u32 Z1574 32),Z5785,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,Z6602,Z2333,Z2333⟩,⟨Z3165,Z7255,Z3165,Z3165⟩⟩,⟨⟨(R u68 Z1029 68),Z5211,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6050,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u48 Z2471 48),(R Z6931 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3464,(R Z7376 u75 75),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3514,(R Z7382 u75 75),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1044,Z5221,Z1044,Z1044⟩,⟨Z1832,Z6061,Z1832,Z1832⟩,⟨(R u112 Z2476 112),Z6939,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z299,Z3875,Z7494,Z299⟩,⟨Z1195,Z5372,Z1195,Z1195⟩,⟨(R Z2002 u35 35),Z6208,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u118 Z2776 118),Z7049,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z565,Z4857,Z7650,Z565⟩,⟨(R u32 Z1426 32),Z5582,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,Z6370,Z2176,Z2176⟩,⟨(R Z2994 u121 121),Z7152,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z749,Z5064,Z749,Z749⟩,⟨(R u32 Z1580 32),Z5795,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2340,Z6617,Z2340,Z2340⟩,⟨(R Z3184 u54 54),Z7269,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3594,Z7407,(R u68 Z183 68)⟩,⟨(R Z1094 u81 81),Z5246,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1871,(R Z6106 u75 75),Z1871,Z1871⟩,⟨(R u113 Z2552 113),Z6961,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z341,Z4737,Z7529,Z341⟩,⟨(R u96 Z1232 96),Z5417,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),(R Z6256 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7068,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4907,Z7742,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1476,Z5671,Z1476,Z1476⟩,⟨(R u99 Z2223 99),Z6412,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3044,(R Z7175 u75 75),Z3044,Z3044⟩⟩,⟨⟨Z883,Z5104,Z883,Z883⟩,⟨(R u32 Z1630 32),Z5836,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2362 48),Z6696,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,(R Z7303 u75 75),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3677,Z7431,(R u65 Z233 65)⟩,⟨Z1133,Z5284,Z1133,Z1133⟩,⟨(R Z1923 u97 97),Z6132,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2667,Z6995,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z391 68),Z4762,Z7570,(R u68 Z391 68)⟩,⟨Z1325,Z5514,Z1325,Z1325⟩,⟨Z2083,Z6298,Z2083,Z2083⟩,⟨(R Z2839 u115 115),Z7092,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z670 u73 73),Z4926,Z7801,(R Z670 u73 73)⟩,⟨(R u89 Z1509 89),Z5716,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2279 112),Z6453,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3080,Z7201,Z3080,Z3080⟩⟩,⟨⟨Z936,Z5140,Z936,Z936⟩,⟨(R u96 Z1650 96),Z5864,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6897,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7324 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z283,Z3763,Z7468,Z283⟩,⟨Z1172,Z5322,Z1172,Z1172⟩,⟨(R u118 Z1958 118),Z6165,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2719 113),Z7025,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,Z4798,Z7609,Z502⟩,⟨Z1353,Z5561,Z1353,Z1353⟩,⟨Z2145,Z6336,Z2145,Z2145⟩,⟨Z2959,Z7115,Z2959,Z2959⟩⟩,⟨⟨Z716,Z5011,Z716,Z716⟩,⟨(R u96 Z1546 96),Z5749,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z6489,Z2315,Z2315⟩,⟨Z3134,Z7226,Z3134,Z3134⟩⟩,⟨⟨(R Z1015 u4 4),Z5185,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1750,Z5951,Z1750,Z1750⟩,⟨(R u48 Z2457 48),(R Z6917 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,(R Z7355 u75 75),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3530,(R Z7387 u75 75),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5227,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u99 Z1845 99),Z6074,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2480 112),Z6944,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z309,Z3879,Z7500,Z309⟩,⟨Z1199,Z5398,Z1199,Z1199⟩,⟨(R u99 Z2014 99),Z6230,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u118 Z2780 118),(R Z7053 u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z590 u4 4),Z4875,Z7664,(R Z590 u4 4)⟩,⟨(R u96 Z1440 96),Z5586,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2182,Z6380,Z2182,Z2182⟩,⟨Z2999,Z7157,Z2999,Z2999⟩⟩,⟨⟨(R Z773 u75 75),Z5068,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1600 96),Z5810,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2344,Z6628,Z2344,Z2344⟩,⟨(R u118 Z3201 118),Z7274,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3616,Z7413,(R u68 Z187 68)⟩,⟨Z1101,Z5259,Z1101,Z1101⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6113,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2556 113),Z6967,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4743,Z7542,(R Z348 u67 67)⟩,⟨(R u96 Z1241 96),Z5430,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),(R Z6266 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2816,Z7075,Z2816,Z2816⟩⟩,⟨⟨Z648,Z4912,Z7748,Z648⟩,⟨Z1486,Z5684,Z1486,Z1486⟩,⟨(R Z2238 u75 75),Z6422,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3050 u115 115),(R Z7181 u75 75),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5110,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1636 32),Z5843,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2376 112),Z6708,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3258,(R Z7307 u75 75),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z244,Z3686,Z7446,Z244⟩,⟨(R u118 Z1139 118),Z5292,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1931,Z6142,Z1931,Z1931⟩,⟨Z2674,Z7009,Z2674,Z2674⟩⟩,⟨⟨Z459,Z4769,Z7576,Z459⟩,⟨Z1333,Z5531,Z1333,Z1333⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6304,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2861 u54 54),Z7097,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z678,Z4930,Z7807,Z678⟩,⟨Z1516,Z5727,Z1516,Z1516⟩,⟨(R u112 Z2286 112),Z6462,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3101,Z7207,Z3101,Z3101⟩⟩,⟨⟨(R u3 Z953 3),Z5145,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1654 96),Z5868,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),(R Z6901 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,(R Z7329 u75 75),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z287,Z3829,Z7473,Z287⟩,⟨Z1178,Z5334,Z1178,Z1178⟩,⟨(R u118 Z1966 118),(R Z6172 u75 75),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2726 113),Z7034,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z507 u73 73),Z4812,Z7614,(R Z507 u73 73)⟩,⟨(R Z1381 u25 25),Z5565,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2154,Z6344,Z2154,Z2154⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7130,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z721,Z5036,Z721,Z721⟩,⟨(R u96 Z1556 96),Z5758,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z6540,Z2326,Z2326⟩,⟨(R Z3153 u121 121),Z7232,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1019,Z5192,Z1019,Z1019⟩,⟨Z1756,Z6034,Z1756,Z1756⟩,⟨(R u48 Z2462 48),(R Z6922 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3452,(R Z7360 u75 75),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3536,(R Z7396 u75 75),(R u65 Z71 65)⟩,⟨Z1077,Z5232,Z1077,Z1077⟩,⟨(R u99 Z1850 99),Z6090,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u112 Z2484 112),Z6949,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3883,Z7508,Z320⟩,⟨(R u32 Z1210 32),Z5408,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2020 99),(R Z6238 u75 75),(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R u118 Z2784 118),(R Z7058 u75 75),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z618,Z4884,Z7669,Z618⟩,⟨(R u96 Z1450 96),Z5624,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2186,Z6396,Z2186,Z2186⟩,⟨Z3018,Z7162,Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5072,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5825,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,Z6644,Z2348,Z2348⟩,⟨Z3222,Z7291,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3620,Z7419,(R u68 (R Z191 u67 67) 68)⟩,⟨(R Z1121 u54 54),Z5263,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1901,Z6118,Z1901,Z1901⟩,⟨Z2645,Z6974,Z2645,Z2645⟩⟩,⟨⟨(R Z374 u4 4),Z4748,Z7548,(R Z374 u4 4)⟩,⟨(R u96 Z1247 96),Z5483,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),(R Z6280 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2823,Z7080,Z2823,Z2823⟩⟩,⟨⟨Z658,Z4917,Z7753,Z658⟩,⟨(R u89 Z1498 89),Z5701,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2255 48),Z6434,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3055,(R Z7186 u75 75),Z3055,Z3055⟩⟩,⟨⟨Z924,Z5120,Z924,Z924⟩,⟨(R u32 Z1642 32),Z5848,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6886,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3262,(R Z7313 u75 75),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z263,Z3715,Z7451,Z263⟩,⟨Z1148,Z5303,Z1148,Z1148⟩,⟨(R Z1948 u54 54),Z6148,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2678 u115 115),Z7015,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z478,Z4774,Z7591,Z478⟩,⟨(R u89 Z1338 89),Z5539,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6320,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u118 Z2867 118),Z7103,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z695,Z4935,Z7817,Z695⟩,⟨(R u32 Z1522 32),Z5732,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,Z6472,Z2305,Z2305⟩,⟨Z3108,Z7213,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5160,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1658 96),Z5872,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z6907,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3392,(R Z7335 u75 75),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z291,Z3859,Z7484,Z291⟩,⟨Z1185,Z5338,Z1185,Z1185⟩,⟨Z1972,Z6182,Z1972,Z1972⟩,⟨(R u118 Z2768 118),Z7038,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u3 Z517 3),Z4823,Z7628,(R u3 Z517 3)⟩,⟨(R u89 Z1397 89),Z5571,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2162,Z6348,Z2162,Z2162⟩,⟨Z2984,Z7135,Z2984,Z2984⟩⟩,⟨⟨Z737,Z5056,Z737,Z737⟩,⟨(R u96 Z1560 96),Z5779,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2330,Z6560,Z2330,Z2330⟩,⟨(R Z3157 u121 121),Z7249,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u68 Z1025 68),Z5201,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1762 u97 97),Z6046,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2467 48),(R Z6928 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3460,(R Z7373 u75 75),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z3568,Z7401,(R u68 Z178 68)⟩,⟨(R Z1089 u81 81),Z5237,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u99 (R u68 Z1854 68) 99),Z6098,(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z6956,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩⟩,⟨⟨Z334,Z4733,Z7523,Z334⟩,⟨(R u32 Z1218 32),Z5413,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),(R Z6246 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2795,(R Z7064 u75 75),Z2795,Z2795⟩⟩,⟨⟨Z634,Z4903,Z7677,Z634⟩,⟨(R u96 Z1457 96),Z5651,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2199,Z6404,Z2199,Z2199⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7171,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5095,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z5831,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6664,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3226,(R Z7297 u75 75),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3658,Z7424,(R u65 Z226 65)⟩,⟨Z1127,Z5267,Z1127,Z1127⟩,⟨(R Z1918 u97 97),Z6122,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6980,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z379 u4 4),Z4757,Z7562,(R Z379 u4 4)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5502,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),(R Z6290 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2834 u115 115),Z7087,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z665 u73 73),Z4921,Z7767,(R Z665 u73 73)⟩,⟨(R u89 Z1503 89),Z5712,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2269 112),Z6444,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3067,Z7190,Z3067,Z3067⟩⟩,⟨⟨(R Z931 u81 81),Z5133,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1646 96),Z5852,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z6891,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7318 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z276,Z3759,Z7464,Z276⟩,⟨Z1161,Z5308,Z1161,Z1161⟩,⟨Z1954,Z6158,Z1954,Z1954⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7020,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z497,Z4779,Z7596,Z497⟩,⟨(R u89 Z1342 89),Z5548,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2136,Z6324,Z2136,Z2136⟩,⟨(R u118 Z2882 118),Z7110,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z706,Z4971,Z7831,Z706⟩,⟨(R u32 Z1532 32),Z5745,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,Z6482,Z2311,Z2311⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7219,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1002,Z5173,Z1002,Z1002⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5930,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2435 112),Z6913,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,(R Z7340 u75 75),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z295,Z3863,Z7488,Z295⟩,⟨Z1189,Z5368,Z1189,Z1189⟩,⟨Z1992,Z6188,Z1992,Z1992⟩,⟨(R u118 Z2772 118),Z7043,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u3 Z521 3),Z4837,Z7644,(R u3 Z521 3)⟩,⟨(R u32 Z1414 32),Z5577,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2169,Z6356,Z2169,Z2169⟩,⟨Z2990,Z7148,Z2990,Z2990⟩⟩,⟨⟨Z741,Z5060,Z741,Z741⟩,⟨(R u32 Z1575 32),Z5786,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2335,Z6604,Z2335,Z2335⟩,⟨(R Z3179 u54 54),Z7256,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u68 Z1031 68),Z5212,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6051,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2472 112),Z6932,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3465,(R Z7377 u75 75),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37322 ok37322)
