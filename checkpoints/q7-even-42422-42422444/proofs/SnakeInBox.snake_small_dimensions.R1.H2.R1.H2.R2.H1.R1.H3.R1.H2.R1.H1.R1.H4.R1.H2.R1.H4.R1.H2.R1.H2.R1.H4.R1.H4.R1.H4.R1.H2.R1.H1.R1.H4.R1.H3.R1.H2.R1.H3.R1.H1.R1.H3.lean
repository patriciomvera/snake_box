import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s12597 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1728595) (lf 1080943083862753296) (lf 90162503909398)) (node (lf 1736856) (lf 1810641) (lf 8855337970971087274030) (lf 1125993373518823466)) (node (lf 95119232770189) (lf 1080995317913796814) (lf 1157562552583929868) (lf 95119232770189)) (node (lf 40136939708425) (lf 3522845) (lf 1157552660871446598) (lf 40136939708425))) (node (node (lf 84122371432583) (lf 14430134471) (lf 927828393113272350) (lf 9224110711864247484442)) (node (lf 10478164982626875817996) (lf 16040927463) (lf 9150512912042392404040) (lf 10478164982626875817996)) (node (lf 15973343374) (lf 1892567) (lf 141302814277654) (lf 15973343374)) (node (lf 120410416455883) (lf 3547567) (lf 1157562559026380908) (lf 120410416455883))) (node (node (lf 11476885643) (lf 121510733439179) (lf 8043681228427855724584) (lf 945846087204519972)) (node (lf 1319071) (lf 9150666052579048063144) (lf 8855419053356566134862) (lf 1319071)) (node (lf 2056347) (lf 16980484317) (lf 1157540563961659428) (lf 2056347)) (node (lf 1062970472298815628) (lf 3359055) (lf 6051171644292049518604) (lf 1062970472298815628))) (node (node (lf 1216014783430770703) (lf 16980353243) (lf 7600842279266732589100) (lf 7453376408669798318116)) (node (lf 11342741640) (lf 68727060930605) (lf 141302814277665) (lf 11342741640)) (node (lf 1663171) (lf 3514795) (lf 141298653233194) (lf 1663171)) (node (lf 131406606491847) (lf 3408249) (lf 6051225688587089690638) (lf 131406606491847)))) (node (node (node (lf 565257) (lf 119860996235458) (lf 1134990677437808664) (lf 1125990074983677974)) (node (lf 152837887819799) (lf 9445732885817342951584) (lf 9298086850338686091310) (lf 1044950569250865220)) (node (lf 846771849111306380) (lf 62129856946281) (lf 1157518572252381198) (lf 846771849111306380)) (node (lf 99135754527527676485877768) (lf 3326247) (lf 1157540566511796298) (lf 99135754527527676485877768))) (node (node (lf 92919001391241) (lf 8120901705) (lf 1134993975972691998) (lf 8707628899397204787226)) (node (lf 8117414157133615939724) (lf 16040911047) (lf 1080973870188331080) (lf 8117414157133615939724)) (node (lf 7583703085) (lf 13872528070709319761976) (lf 141297579491354) (lf 7583703085)) (node (lf 8634004080183119200394) (lf 3227975) (lf 6051225685288554807304) (lf 8634004080183119200394))) (node (node (lf 24740957921293) (lf 138003407855819) (lf 9298077839840896450600) (lf 1125990074983694372)) (node (lf 125905692598437) (lf 9150666052578913616040) (lf 1080977168723214414) (lf 125905692598437)) (node (lf 8389107765) (lf 1056893) (lf 1125990077601628196) (lf 8389107765)) (node (lf 61028197556239) (lf 3514795) (lf 693631312992616460) (lf 61028197556239))) (node (node (lf 113811198697607) (lf 6376087639) (lf 8855337969871575646252) (lf 7748542328248197529636)) (node (lf 1400875) (lf 1639378441600868396) (lf 141296371531784) (lf 1400875)) (node (lf 179225630408775) (lf 3408145) (lf 1157552658992398378) (lf 179225630408775)) (node (lf 8781650092566125297806) (lf 3506553) (lf 7305649321597894688782) (lf 8781650092566125297806)))) (node (node (node (lf 9597689991) (lf 14564368595) (lf 1134992876461064220) (lf 6272631660065350516762)) (node (lf 10330573028833030774792) (lf 1925351) (lf 1080959576537169966) (lf 1126027458379579460)) (node (lf 1433647) (lf 1153054011597586640) (lf 1157536164438687758) (lf 1433647)) (node (lf 1044953874766045382) (lf 3260715) (lf 1157562556744679498) (lf 1044953874766045382))) (node (node (lf 900812294652502150) (lf 14564384921) (lf 774711503340535848) (lf 1044919782925172762)) (node (lf 34636696838159) (lf 66528037642281) (lf 8855365009061525962828) (lf 34636696838159)) (node (lf 8120639541) (lf 69827377979483) (lf 1157554856941944858) (lf 8120639541)) (node (lf 59928551710789) (lf 3457353) (lf 738665110243147784) (lf 59928551710789))) (node (node (lf 112711552868493) (lf 8191345281055680184474) (lf 8855419032465845207080) (lf 7748398213060121411620)) (node (lf 161631296618535) (lf 15906726059) (lf 1080981566769725526) (lf 161631296618535)) (node (lf 1548445) (lf 2105585) (lf 17247535142) (lf 1548445)) (node (lf 131405666967755) (lf 3195245) (lf 738667309266403340) (lf 131405666967755))) (node (node (lf 7600842271574514024582) (lf 14967070927) (lf 9298077842039919706156) (lf 8781596025174830497828)) (node (lf 19998818347) (lf 9298226494919463764140) (lf 1157562552315494408) (lf 19998818347)) (node (lf 118210990497927) (lf 3326231) (lf 141300532297796) (lf 118210990497927)) (node (lf 5436416017) (lf 3416479) (lf 891790796243107854) (lf 5436416017)))) (node (node (node (lf 22541666230281) (lf 47834326425623) (lf 8855220868584682405918) (lf 7748371185964799000602)) (node (lf 155037179559963) (lf 15638241445) (lf 9298077857433082495048) (lf 155037179559963)) (node (lf 61026049777679) (lf 16913465556) (lf 141297579147286) (lf 61026049777679)) (node (lf 1663051) (lf 3424565) (lf 1157554862176436328) (lf 1663051))) (node (node (lf 13624254603) (lf 1794139) (lf 9297942731852075089960) (lf 765702099425345572)) (node (lf 270367) (lf 132506789388489) (lf 1080976069211586636) (lf 270367)) (node (lf 1548443) (lf 138555311341786) (lf 90170758561828) (lf 1548443)) (node (lf 121509793849485) (lf 3244363) (lf 9224110701968642834440) (lf 121509793849485))) (node (node (lf 918828891648401546) (lf 8389369933) (lf 9298275998224501112872) (lf 945846087204765732)) (node (lf 22542605918217) (lf 16846250155) (lf 9298276037806919712880) (lf 22542605918217)) (node (lf 2105533) (lf 3318163) (lf 141302814277670) (lf 2105533)) (node (lf 131405532717255) (lf 3309935) (lf 76970377658380) (lf 131405532717255))) (node (node (lf 936836693155233928) (lf 761937) (lf 927836089694666796) (lf 115454224400422)) (node (lf 24741897609229) (lf 62129856700463) (lf 88520081833996) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 3195163) (lf 141303082745924) (lf 8486466154191170060422)) (node (lf 16174948559) (lf 131954482593904) (lf 1062927584633323534) (lf 16174948559))))) (node (node (node (node (lf 13020250246) (lf 6107619411) (lf 9298275985030361579536) (lf 90164517175318)) (node (lf 1736860) (lf 2105565) (lf 9150485876150976970798) (lf 945864778902454340)) (node (lf 130303739125925) (lf 1080995317913796782) (lf 141296773808142) (lf 130303739125925)) (node (lf 57729259986953) (lf 3211559) (lf 1157554859894734918) (lf 57729259986953))) (node (node (lf 92919001325703) (lf 14967038151) (lf 8855419026968287068190) (lf 84666959052826)) (node (lf 10478164998020239958028) (lf 1908967) (lf 8855419050058031251528) (lf 10478164998020239958028)) (node (lf 3288719377) (lf 16644882646) (lf 141304022384662) (lf 3288719377)) (node (lf 113813212455051) (lf 3178821) (lf 1157562559160598638) (lf 113813212455051))) (node (node (lf 13624369291) (lf 121510733373595) (lf 8855337967672552390696) (lf 1044925280483065892)) (node (lf 1319069) (lf 8855486620552901755048) (lf 9150566958536455831630) (lf 1319069)) (node (lf 16845725851) (lf 16980484285) (lf 1157552658589745188) (lf 16845725851)) (node (lf 1695823) (lf 3391829) (lf 639588117464072204) (lf 1695823))) (node (node (lf 113811198713999) (lf 14832804045) (lf 8855220876281263800364) (lf 7748524313849688014884)) (node (lf 15570641060) (lf 62129722466349) (lf 141303082745889) (lf 15570641060)) (node (lf 1728707) (lf 3211535) (lf 1157533967294447658) (lf 1728707)) (node (lf 131405532684431) (lf 3424633) (lf 693632412504244238) (lf 131405532684431)))) (node (node (node (lf 303117) (lf 119861130453186) (lf 918820094346887196) (lf 115454224400406)) (node (lf 152837887868951) (lf 1892581) (lf 927837189206294574) (lf 1062964968028782660)) (node (lf 1062952877763674276) (lf 62129856946257) (lf 88520216051726) (lf 1062952877763674276)) (node (lf 114912455614601) (lf 3162411) (lf 1157552661139882058) (lf 114912455614601))) (node (node (lf 110512261177481) (lf 8120901657) (lf 6420241649148895789096) (lf 891797393312874522)) (node (lf 1302559) (lf 1892551) (lf 9298276015816687157320) (lf 1302559)) (node (lf 3288670225) (lf 2040041) (lf 1157533966220705818) (lf 3288670225)) (node (lf 8634058123378647646346) (lf 3260743) (lf 693629113969360904) (lf 8634058123378647646346))) (node (node (lf 95117487743115) (lf 120410684874907) (lf 918826691416653864) (lf 765702101170208804)) (node (lf 125355869667493) (lf 16040960235) (lf 9298276019115222040654) (lf 125355869667493)) (node (lf 8389107757) (lf 1056889) (lf 1157562554194542628) (lf 8389107757)) (node (lf 61028197523471) (lf 3539297) (lf 8707556834106585333772) (lf 61028197523471))) (node (node (lf 6420178585566483398790) (lf 6376087583) (lf 7600977387255553949740) (lf 8781559996377811468324)) (node (lf 163830319906859) (lf 1639371844329504812) (lf 1157533965012746248) (lf 163830319906859)) (node (lf 179226167279687) (lf 3440913) (lf 1157554858015686698) (lf 179226167279687)) (node (lf 8781650092566125265038) (lf 3187075) (lf 7748371179367729233934) (lf 8781650092566125265038)))) (node (node (node (lf 13355786375) (lf 1745107) (lf 6420241643651337650206) (lf 738675005847797786)) (node (lf 118757994471560) (lf 128658297356482) (lf 9298276001523035996206) (lf 118757994471560)) (node (lf 25841409253391) (lf 1007699) (lf 1157552657113350158) (lf 25841409253391)) (node (lf 972891882211819656) (lf 3309867) (lf 1157552661676752978) (lf 972891882211819656))) (node (node (lf 9597722763) (lf 14564368585) (lf 7379481348182792060968) (lf 1062934181703090202)) (node (lf 122056529404058) (lf 62129453998121) (lf 9298086866831360507980) (lf 122056529404058)) (node (lf 8120639529) (lf 8389615707) (lf 1157555956453589018) (lf 8120639529)) (node (lf 42336231399437) (lf 3490121) (lf 7305649318299359805448) (lf 42336231399437))) (node (node (lf 112711552966797) (lf 9224371956933029675162) (lf 9150566937645734903848) (lf 8781415881189735350308)) (node (lf 19730333735) (lf 16846282987) (lf 1135024762298269782) (lf 19730333735)) (node (lf 2072765) (lf 3187075) (lf 141300532297766) (lf 2072765)) (node (lf 131405666967751) (lf 3211631) (lf 7748371178268217606156) (lf 131405666967751))) (node (node (lf 82209907429036952849072140) (lf 14967038159) (lf 918828890439909420) (lf 9224317882944665042980)) (node (lf 11745468587) (lf 1957999) (lf 738678858970333196) (lf 11745468587)) (node (lf 118211393151111) (lf 3408153) (lf 141300800766020) (lf 118211393151111)) (node (lf 7583965201) (lf 3441021) (lf 909805195021025294) (lf 7583965201)))) (node (node (node (lf 40133852274697) (lf 119311441748167) (lf 9297942726354516951070) (lf 8560027925209495666714)) (node (lf 10537361547) (lf 1941733) (lf 918844283602698312) (lf 10537361547)) (node (lf 131403384971407) (lf 16644866260) (lf 17247289366) (lf 131403384971407)) (node (lf 181424653697099) (lf 3350935) (lf 1157555961688080488) (lf 181424653697099))) (node (node (lf 10403045515) (lf 50033349713947) (lf 783718702595293224) (lf 90164517191716)) (node (lf 270365) (lf 136905372803273) (lf 9298276018015710412876) (lf 270365)) (node (lf 2056381) (lf 14020102025499227553852) (lf 141298250580004) (lf 2056381)) (node (lf 130305886871693) (lf 3260747) (lf 74771354402824) (lf 130305886871693))) (node (node (lf 918828892453732493) (lf 8389369885) (lf 1116985075021316136) (lf 1062939679261229092)) (node (lf 57727112241189) (lf 15772246187) (lf 1117024657439916144) (lf 57727112241189)) (node (lf 2105505) (lf 3350935) (lf 141303082745894) (lf 2105505)) (node (lf 113813078204559) (lf 3342703) (lf 765688907030675468) (lf 113813078204559))) (node (node (lf 14295474329) (lf 106390194915959185433296928) (lf 9298239971626505338924) (lf 137447141310502)) (node (lf 59926403964965) (lf 69826438094895) (lf 141296639967244) (lf 59926403964965)) (node (lf 8486466157489704943750) (lf 3277083) (lf 141303216980036) (lf 8486466157489704943750)) (node (lf 14027432137) (lf 138551552360572) (lf 1071934784022282254) (lf 14027432137))))) (node (node (node (node (lf 106505) (lf 120410953392339) (lf 1134986279391297552) (lf 891802890870751254)) (node (lf 47830836387863) (lf 2105561) (lf 8855355985369596788782) (lf 1126008766681628740)) (node (lf 130303739076749) (lf 1076488969238724782) (lf 1157515273717448718) (lf 130303739076749)) (node (lf 57729259970569) (lf 3227943) (lf 1157555959406379078) (lf 57729259970569))) (node (node (lf 110511187370119) (lf 999917878962176198) (lf 9298239963929923944478) (lf 765696603612069914)) (node (lf 10537361549) (lf 15638257863) (lf 9150566955237920948296) (lf 10537361549)) (node (lf 3288703017) (lf 1693423836756377656) (lf 141297579245594) (lf 3288703017)) (node (lf 120410282221707) (lf 3162439) (lf 6051162634893771505672) (lf 120410282221707))) (node (node (lf 13624500363) (lf 122610245066955) (lf 900812292907139112) (lf 1062939679260983332)) (node (lf 1319065) (lf 9150634525732254580904) (lf 9150666037728258162766) (lf 1319065)) (node (lf 137451571331226) (lf 9445872513899808129212) (lf 1157554857613033508) (lf 137451571331226)) (node (lf 61028197556295) (lf 3359067) (lf 6051225687487578062860) (lf 61028197556295))) (node (node (lf 113811198697611) (lf 16980353237) (lf 9297942734051098345516) (lf 8781541981979301953572)) (node (lf 15570641032) (lf 68726792233005) (lf 1157503178686709768) (lf 15570641032)) (node (lf 1459212463857270853) (lf 3244303) (lf 1157536166317735978) (lf 1459212463857270853)) (node (lf 8781650092566125297862) (lf 3449251) (lf 738668406764765198) (lf 8781650092566125297862)))) (node (node (node (lf 565261) (lf 1744981) (lf 9298239962830412316700) (lf 137447141310486)) (node (lf 1253401) (lf 1925349) (lf 9150666020136072118318) (lf 1071972167417741380)) (node (lf 1062952877763674252) (lf 132507192107241) (lf 141296774184974) (lf 1062952877763674252)) (node (lf 119310502125705) (lf 3195179) (lf 1157554860163170378) (lf 119310502125705))) (node (node (lf 110512261243017) (lf 14564384981) (lf 7527046293573482151976) (lf 909811792090791962)) (node (lf 17044242358287) (lf 1908841) (lf 1117002667207360584) (lf 17044242358287)) (node (lf 7583703057) (lf 2056315) (lf 1157536165243994138) (lf 7583703057)) (node (lf 8634058124478159274122) (lf 3293511) (lf 738665108229881864) (lf 8634058124478159274122))) (node (node (lf 112711552835723) (lf 138003407790235) (lf 8855364989270316662824) (lf 7305676355290286866468)) (node (lf 15302230181) (lf 16846266603) (lf 1135020364251758670) (lf 15302230181)) (node (lf 8389107741) (lf 2105597) (lf 93469293232166) (lf 8389107741)) (node (lf 100949364644900102929465358) (lf 3309929) (lf 738667307253137420) (lf 100949364644900102929465358))) (node (node (lf 7600770206283894702214) (lf 6375989279) (lf 8855355984270085161004) (lf 9224281854147646013476)) (node (lf 163830319906859) (lf 9298240007368016167116) (lf 1157552656710696968) (lf 163830319906859)) (node (lf 179226167328839) (lf 3211543) (lf 1157555957527330858) (lf 179226167328839)) (node (lf 5436448841) (lf 3219847) (lf 8781388847497343172622) (lf 5436448841)))) (node (node (node (lf 13355835527) (lf 1777877) (lf 774706005782396958) (lf 7305649328194964455450)) (node (lf 1269787) (lf 15906709733) (lf 1135002772065714222) (lf 1269787)) (node (lf 61026049810471) (lf 138555109966036) (lf 1157555955648282638) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 3326251) (lf 1157554860700041298) (lf 8560262142083443769480))) (node (node (lf 10403029131) (lf 14564270233) (lf 8855220874082240544808) (lf 1071941381092048922)) (node (lf 999887088878043278) (lf 66527500509225) (lf 8855419052257054507084) (lf 999887088878043278)) (node (lf 8120639513) (lf 8523833435) (lf 141298250334244) (lf 8120639513)) (node (lf 59928551710733) (lf 3162443) (lf 7748371176069194350600) (lf 59928551710733))) (node (node (lf 774704907479523466) (lf 9224371956933029609626) (lf 9298239969427482083368) (lf 9224137738959569895460)) (node (lf 19730382887) (lf 16040943819) (lf 9150666044325327929434) (lf 19730382887)) (node (lf 4228243487) (lf 3219847) (lf 141300800765990) (lf 4228243487)) (node (lf 131405666967695) (lf 3244399) (lf 8781388846397831544844) (lf 131405666967695))) (node (node (lf 82209907429036952849055752) (lf 14967038111) (lf 8855364991469339918380) (lf 9224416962136467374116)) (node (lf 1053937981860438154) (lf 69826572574799) (lf 1157515273583230988) (lf 1053937981860438154)) (node (lf 8486466157489772093634) (lf 3424537) (lf 141301337702468) (lf 8486466157489772093634)) (node (lf 14027448525) (lf 3383707) (lf 945833992576860174) (lf 14027448525)))) (node (node (node (lf 40134926016521) (lf 14564384979) (lf 918821193858514974) (lf 8707601877799440515098)) (node (lf 981871590655615114) (lf 15906676901) (lf 8043708267617806041160) (lf 981871590655615114)) (node (lf 11745443982) (lf 16913301716) (lf 141298653020182) (lf 11745443982)) (node (lf 181425459003467) (lf 3408193) (lf 1157562558757945448) (lf 181425459003467))) (node (node (lf 11476787339) (lf 67626072629275) (lf 92367432876072) (lf 891802890870767652)) (node (lf 270361) (lf 132506789159081) (lf 1117004866230616140) (lf 270361)) (node (lf 1400987) (lf 14020102025498287898684) (lf 1157533966891794468) (lf 1400987)) (node (lf 1062970472298815690) (lf 3293515) (lf 945830694041976840) (lf 1062970472298815690))) (node (node (lf 1171471) (lf 14832853205) (lf 1134999473530830888) (lf 1071946878650187812)) (node (lf 57727112241161) (lf 1941613) (lf 1135039055949430896) (lf 57727112241161)) (node (lf 17181409440) (lf 3416479) (lf 141303216980006) (lf 17181409440)) (node (lf 131406606491851) (lf 3482023) (lf 945832893065232396) (lf 131406606491851))) (node (node (lf 1278104) (lf 1827025) (lf 1080958477025542188) (lf 909820588183814186)) (node (lf 59926403964941) (lf 1648379043718479918) (lf 1157552656979132428) (lf 59926403964941)) (node (lf 1646665) (lf 3375389) (lf 141304022384708) (lf 1646665)) (node (lf 16174948557) (lf 9298077826646756917264) (lf 1125977980356034574) (lf 16174948557))))) (node (node (node (node (lf 303113) (lf 117661972979906) (lf 1080947481909264408) (lf 945846087204503574)) (node (lf 1252047977422454807) (lf 2105553) (lf 9298077843139431333934) (lf 945866977925742660)) (node (lf 130304812884109) (lf 1974385) (lf 141296773939214) (lf 130304812884109)) (node (lf 99135754527527676485877828) (lf 3309863) (lf 1157562556476244038) (lf 99135754527527676485877828))) (node (node (lf 110512261111943) (lf 8120901719) (lf 1080950780444147742) (lf 8560054946807259938842)) (node (lf 12684861581) (lf 1958119) (lf 9298239987019668127816) (lf 12684861581)) (node (lf 3288702993) (lf 13872528070709319761976) (lf 1157518573057687578) (lf 3288702993)) (node (lf 8634058124478226456770) (lf 3211591) (lf 630578719186059272) (lf 8634058124478226456770))) (node (node (lf 1155085) (lf 122610245001371) (lf 8855355982071061905448) (lf 1071946878649942052)) (node (lf 1351717) (lf 9150666052579047833768) (lf 9298239990318203011150) (lf 1351717)) (node (lf 4094074925) (lf 2105473) (lf 1157555957124677668) (lf 4094074925)) (node (lf 43435743043599) (lf 3318163) (lf 6272586616372495335436) (lf 43435743043599))) (node (node (lf 113810124955783) (lf 14832738461) (lf 783720901618548780) (lf 9224263839749136498724)) (node (lf 127554691563656) (lf 1639378441600868428) (lf 141296371286024) (lf 127554691563656)) (node (lf 1630279) (lf 3375377) (lf 1157540564364312618) (lf 1630279)) (node (lf 8191291231262545068174) (lf 3473785) (lf 738668408778031118) (lf 8191291231262545068174)))) (node (node (node (lf 565285) (lf 1531274456747122770) (lf 1080949680932519964) (lf 738675003834531866)) (node (lf 10330573028833030774806) (lf 1876163) (lf 9298239972726016966702) (lf 1126015363751493700)) (node (lf 1062952877763625100) (lf 1153054011731804368) (lf 1157533965415399438) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 3244331) (lf 1157555959674814538) (lf 128106595147913))) (node (node (lf 900812294115631238) (lf 14564384969) (lf 8855211866882985787432) (lf 945840589646626842)) (node (lf 34636696870927) (lf 66528037642313) (lf 1135017065716875336) (lf 34636696870927)) (node (lf 169328817668149) (lf 8523849851) (lf 1157552657918656538) (lf 169328817668149)) (node (lf 1679437) (lf 3342663) (lf 6272631650169745866760) (lf 1679437))) (node (node (lf 112710479126669) (lf 9224371956933029675210) (lf 9150512894450206359592) (lf 7453250307880231714852)) (node (lf 161631296618535) (lf 15906726091) (lf 1080980467258097748) (lf 161631296618535)) (node (lf 1548461) (lf 2105593) (lf 141298653020198) (lf 1548461)) (node (lf 114912858300615) (lf 3178861) (lf 6272631652368769122316) (lf 114912858300615))) (node (node (lf 7600842263877932630150) (lf 14967070935) (lf 9150503889449974857772) (lf 8560235096289913225252)) (node (lf 19998801963) (lf 9298240007368016167084) (lf 1157554855733985288) (lf 19998801963)) (node (lf 118211393167559) (lf 3277079) (lf 1157562554597195818) (lf 118211393167559)) (node (lf 5436448785) (lf 3391869) (lf 9224110705267177717774) (lf 5436448785)))) (node (node (node (lf 1122313) (lf 1761367) (lf 7600842271570151194654) (lf 7453223280784909303834)) (node (lf 50029859676187) (lf 1908965) (lf 131949851967540) (lf 50029859676187)) (node (lf 61026049810447) (lf 16913465572) (lf 1157562552718147598) (lf 61026049810447)) (node (lf 1044953874766045320) (lf 3391797) (lf 1157555960211685458) (lf 1044953874766045320))) (node (node (lf 11476770955) (lf 16711884953) (lf 9150368779262130241576) (lf 1125984577425801242)) (node (lf 122056529404046) (lf 1621357445551554600) (lf 9298239989218691383372) (lf 122056529404046)) (node (lf 1548459) (lf 16980599003) (lf 1157518573728776228) (lf 1548459)) (node (lf 114912724082829) (lf 3195211) (lf 8781388844198808289288) (lf 114912724082829))) (node (node (lf 918820095555379338) (lf 6241869853) (lf 1080956278002286632) (lf 891802890871013412)) (node (lf 1384489) (lf 16040943787) (lf 1135026961321525338) (lf 1384489)) (node (lf 96718788214909369626001440) (lf 3285391) (lf 141301337702438) (lf 96718788214909369626001440)) (node (lf 122609439695047) (lf 3285391) (lf 9224110704167666089996) (lf 122609439695047))) (node (node (lf 79724190736521) (lf 14966972575) (lf 9298086849239174463532) (lf 9224443983734231646244)) (node (lf 1417261) (lf 69826572574767) (lf 1157518572118163468) (lf 1417261)) (node (lf 8486430125394151096454) (lf 3490073) (lf 141302814277700) (lf 8486430125394151096454)) (node (lf 14027448521) (lf 112163273293900) (lf 1044913185855406094) (lf 14027448521)))) (node (node (node (lf 40134926082057) (lf 14564384967) (lf 8855364983772758523934) (lf 8781388854094412939290)) (node (lf 1286173) (lf 1876133) (lf 8855365006862502707272) (lf 1286173)) (node (lf 15973343402) (lf 2040023) (lf 141300532297750) (lf 15973343402)) (node (lf 181425459019851) (lf 3440961) (lf 1157555961956515948) (lf 181425459019851))) (node (node (lf 13624270987) (lf 104575551798932480008470554) (lf 7600959370658021179432) (lf 909817289648685092)) (node (lf 270353) (lf 9150666052579048063176) (lf 1135019264740130892) (lf 270353)) (node (lf 2056363) (lf 16980599021) (lf 1157536165915082788) (lf 2056363)) (node (lf 8707854109071898132620) (lf 3342667) (lf 1125974681821151240) (lf 8707854109071898132620))) (node (node (lf 43432789811215) (lf 14832853197) (lf 7527055302971760164908) (lf 1125990074983940132)) (node (lf 57727112224777) (lf 68727060930637) (lf 1135043453995942008) (lf 57727112224777)) (node (lf 1630403) (lf 3449251) (lf 141304022384678) (lf 1630403)) (node (lf 131405532717199) (lf 3252619) (lf 1125976880844406796) (lf 131405532717199))) (node (node (lf 14228357272) (lf 2105567) (lf 1135001672554086444) (lf 945849385739649066)) (node (lf 59926403915789) (lf 1648386740299874350) (lf 1157554856002420748) (lf 59926403915789)) (node (lf 57729259987013) (lf 3391773) (lf 1157536168196784198) (lf 57729259987013)) (node (lf 16174948553) (lf 918813497277120528) (lf 738675003700232214) (lf 16174948553))))))
set_option maxRecDepth 524288 in
private def p12597 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcc01b801700960134200802b03de01d409181f1823a124205dc35103e202ec1b4828500ea005c00d86c7080d0bbe1a3828705060dfc1f780a3067a011c16e81c0830b0acc1fb41818b02162c0e2859a81470534051414b83020f742b881830aed051e1a88147055e0cea0a3c35107fe12a2024c2b1009104c61a8834d05360bba097c28504fe056c3638011016d016e02d828f0d4d016e164802b069e0d341a386cf0d4e0fcc02d82970296038c2cc855b0a8a036c22d845d087a10c412c814702620cf41cc812e83030f740c2818082970d441a6814b072e137202dc05b00050cee15a8456859300ac143828506760fc416480a9032e01ec1f980e5003e0b7c2cc857909de156c06e818508890ffe158844480f70d3c1a6807b06310fde00e84ec85930d34143828502b60b2400a80790d8e101420480a9069a0d3c26f835109ba0a1c1428197095e0abc00d84ec85930d341a784df06a213741438285032602a416484ae87e3004c1f0c6a705160d3c1a6828504fe0c64109822506450e5e171847e8677020c1a7828504fe084c03e833b0026089434a414b86a2052a19dc1590a990b2615783dd0aee06060c08580803f0d441a782c709b6101c22b84a9056a007c276414b85be0b9423e4129829204bc194839707e20f82015c02b01530d3c1a68297062d016601e86b080571b3c1a784bd06a212e4020844b0562150c1f9802b00b60fdc13f815b000602a404a855901b213b4008805881531b3c1f9802b02b20d3c25e83510972010422582b1021604f429740598a4202cc28980ad0839012600c84ec80831b3c071402b8d9e0fcc1fb834f097a0d3425f835109720a0c0ad815908e60b842cc82af0562126c225802701ce005c01583ff0092102c02c86d5008202a202cc35109720ffc0f983f3069a12fc23982e109c6052c0948347008e016403a8037006a0da4164835d07de0cea013c02701c913a60a1806487e70d3c1a6829b062d0b26196809f82b2051202dc159021e00dc0854049813e03dc170804900b613fa163c2c905160b1a1eec4eb09d205fc27643b187ba0ec21e1c6b101c9083e10783c307c10e661cc83e507e51b562b584ff01f21512020c04100051b4e2b5859f022a156a368c587038a168a367c29f0d4d10be1538300885b0aa40bd4389856210b20b5c389085e05aa13dc015023909a601d8002844f0d2c113826904f505ee0af817a8a9f09fc2a740b584fe02d204dc09b00051b36061815102b913ee08980d10d3e1a5a188c35103fe0c4227cc4f909f60572365c35106211b2618482fc8a9f079c0f582d5060514ee01a80548a73030c133805301510f0e1f883c286f30de41b6c3ed06d913d629d853902b913ce27a84f302b915262a4854b02b9153606286c7050a05721c8c54d0a9e05721bdc09901de0dec1eb83908d8f0314049436386c60fb41db436580c20d941d44349829a0d22362c2d70d870a9c14946ad80c20e141b2c3df06c90eee0b082db03590d5e1dd835706f602621f5c21304110d560b483a706aa0edc0cd417582be05d21a4c34904b6055c051839d07e20dfa1e7c29f05250e561f583ce819f044c067838d01d90d4e1a8834d099a0bdc263406586a20d34141827f06a60b4c19c813f072a0c04181811d00ca01a40ef825102c6000a1dcc3b902d11aa61e383ac8d2f044c0784395854e0d4a1adc35b072915860cf842b885603c222fc19f0d7605a221dc35b071110e61c4816d085f0d6c1d743b9875a0f1c1c3435987be0ee21a9c34d0d520ce41ac86c5027e0d4c1d1c57b053e003c2a34353850609fc128829705360a7c0ac810b01c6047c1a883a306a614ec21c85610d8615da1d1c56b0d5a16642a2838b822a0e3406d80ce86a70d441a985430ad203ec08a84670876118c17a845f034211821a9c0e306a20d3c1a68309085e1a5c08a80f1087612341c582b506a60e8c18c820d02c910be1a8834d086a115422b842f05f60b9422681a1088d1b16247828304fe0d6412881610d520a4a361c0fb061210ba081c351069a040c17746b9822a03b2357c11901a90d663548249027e0d622b6c17f02d1142603b8011006601ba247c28b0d4d0d66247835889ef00cc1c1448f85161ae2232c3bd033d10ee1a8834d091e11921acc163052615b414b835888570e4c1dec3c707790d6614d823908560a7c34b869907260d641de84f7087610e227bc53f01b6162a21dc19d033e06c436144398a76036c2bb442b8536058c14f811f06a20d340ac810b01c613dc08a8699086a10e421d842b07260bd417083590b1a0ef40cf44f781c60564085811f06a20a1c13f856b0a6e15a41848457085e10d407f811905f613dc284844d006607941c1c0150005033e1aa8383019d15b60b182930536163c11c859f0ada1abc0ce81b10af51abe1de835907260a7c35746c3838a1ad42c146c1838a1afe0cf86bd82da1aee35283b68d730d3c1a6821306291ade1f583a28d6b0d3c1108322891f0d441a682e305ca123a232c46505be118a359c0330d63004400146af8d3203bc07d85468d5b15ac34c859e8d57035434f80f08d530a34353c34d069e0c5a352c3ed074d0e3e1ef838e8d471a64350c0d50d3f0e3434ec3ed07051a6e0e2816c8d33045407846978ad2036c29b4695869a0c8c14583168d270a1c142816f0321) (ReplayFast.packedGroup 6 0x11c0208045051e0a3408d805101c60f0c064812101e901462c08287050a0a6c0b581910252005a023c2850d4e0d3c247832304fe0894020834d008e0244022828f051a0eec0d581c3016a15dc08880f500a202160078542808f0d3c247813d050a0c8c13f8225069a021402380910d4e09fc0ad80b300820114147828d02360a1c0ac83bb0356070c0f580b50786044404b853901e902161a786a7091e0a14191827f044a085c020811b069a0214048c20506310216022828f051a0eec0d58209038606bc106816d02ca15ea020c09102361604196813d008e01040424091827a1a9c1a7848f064609fc10b811b050e0794196828f008e02f4073818101220714288803d078602ec17a812881230a0c13f8255069e163c0488515007a0f0c0a380f3056204c205ec16d074e0eb41f683c7076e0e1c08280bd01ae034a03ac16100e906ce1898588832b1b4405a81190a2e00f41e18191017905261a68148823704f408d4171852e0a4a05ac48f069e0c8c10b80b48237123c1a882d706020c0c08d811103860d3c191821702e2141c2a9851b0a4a05b4056836482e302d4287852b0a3e02b435680d482cb05fc1d286b702c905ae2c283090b0502f61a880bd02d60ad4158849e82d70d441a784c5056612820abc24b03590146143828300a204040e04155869a092419c414d849a0192072c34f01c902f61a8834f017905261268338828f0d3c0a441358626168a073c147026a1612072c0e501ce10dc1578432829303cc22982af0881051e0e481cb0afd04d60e3858e82630acc252412f86a20d3400b8331098d021605d852b0b0e16141a78287050609fc12a81e50afe08f407982f5010a1272096c16d05fa04ae09283a882530cbc058409781760bdc0798351069a0bdc19880b1084a103404b852e824f0ee406a412587be0f52091c2df00550416297858b020708f40cf40f386a20d3c25184d5056a1142072c351069e0392058c351069e0d3405840bb869e005c0a380bb056612b2073c2b10566120a072c48d086a0ad424040bf869a122c24483310ac102f6226844f055e10fa05dc34f028e116a05cc3ed07a502d621c80d48163136422a82b5094d02be14382850d620652054c59f038a160a051c1b10a51028623182f508c1024e17d82f9002d0246299823d0b45023e1a88421083e0bdc20b4085855e130a03dc02b06a20d3425882f508d60b84259407985fa066c1de83d880e707ec12f828880bf058c1f5405b82d6034a01bc0370005014614e8102809b0aac35a404b869e0a8c1914047850e0a140c84025869a0fec143828300b6009402386a7051a0a6c02581bd009300e40014047804a0d340ad8287010a0f8400a801301c201e42028049052e01ea012c02500b60d341fd804d008e000a00dc2970035011e02d808f069a014420280530822011c03e8199002e07cc05f834d069e137c142827f025e10a402f84cd0342135c12b826b012e02841be838107ea0e841e283cb047e089c10084d302e6089202fc01703e604b405f834d00be09b4039836707ea0f040e682f305f21254079811e811f0d3402d8051080a01341fd8091000602a41a6834f09be005c0ad828704fe0124047801101c6079c05b845d099a10a4158805f0a2502461438283020a06f2047c017069a0a1c14280e7032a11740c284ae80930d341a784df002e056c142801301c6024c22e80490811021614f80cc80f70d441a782a5058101d616d829280970a1c1418131038100961a7834d004a0c5a014c3090ab5009e29983090a5d00960ac829f0536043a010c4ff036615e200fc2a90601005e00b828300b60a1c1f981c080370a8c1494019806a000a00bc3510032007c00b801a803f056401b8033006a141c03281448033006400b835107f209fc0ad805d016e109c0568003006e00d4293852506a2017408981f08033146c1a880210a06007c08e80190a39007e01b801e80470e3407840218066007e00b835100370fe400140198226124200bc351069a137400b8149092d005e1a7835109b6005c20381350456011c1a684dd068e056c010827904b60964207802b014a014c027847d0802049c00f80b5084e008c19482ad004a006c00c84a9004e115a012c0bd012201d41ba83e506d5008e05e83e307d20d7c1b0836b073e0ddc03981570162023a00fc015002202a400f4021802e008400a8011003e0ab41a7835109b6005c203813504560d3426e83470252125a00fc287050a03940ca801e80430d4413f815b016e109c1a784db002e101c09a822b017a0d3426e83470592008426880850a06023c1b9837506ba0d7c177839f081e0294029804f0a3211f420080af024e055a010c35104fe056c05b8427069e136c00b8407026a08ac1a38285004208941008213064a083c267402186a20a1c0ad8173002605c426480790952100400d805f09c9005e0ac854d008e0d441a684dd07f20d3c26d80170006008c012812f0042004422b82c7028e109c200813309c21484289812b016202b41a4852f014a103a00bc15b06a209fc01980b7084e005c03d840e802f02e40198037008e0d341a884dd069e136c1a3825b029a028c1bf835d073a005c23e802908ae04cc092815702aa07c2014c351005a00a42548401024e02ea00bc34d06a2137412d80b9008e028c1bf835d06d2)) (q (ReplayFast.packedGroup 6 0xfcc014810b00ce0e8c1a8834d00e20714368804b0a7a03ec04a802505ea11ea04ac02700ce0e8c14b8147030101c614f815907e600a40858027050e09fc0f2806707460a0c0388249020a0216172807b837a01ea038c29f02b20fcc014810b004e0a1c13f81e500ce0d441a6807105b215bc23b847505be06a2038c02902b209342b0804b016a0e42033c3f3004e0a34143827f0b1a019c01481e5015215ac03882510b42047c05f407187e61b4a033c3f3004e0a34026859506260b0c2d0405d851a009c02682c2808f0d441a7834d096e112415884ba804f0a342478351004e0abc18180290569009e0138047026a0a341a680670671009e013829f0aea003c2a0404780ba011c042807105c20b42038c34f091e009c0388323012a021402e828d052e0a7c04c8541061203ec1738567035e011406080e30d2602c2042c04700ba009c042801706120c4c04cc2970b250216013805d008e01c404a8084810702940414085865e0ba414b8084812b009c1e8869d0aae0a5c14f8593053a1502042c3090b2501c61898047869a0a340238339053e0962023c027050609fc03382530086009c023855f00e2145c3578119027a0e142b7838f01da1b3c16c4071851e0e0a033c34f091e0c8c10b8239004e0a34142827f029a019c11280b3027e0ad4292851b010a141c0ed803f002a01c2042c0ad01320de40454067851a052202ec3f3004e1654146834d0626168419c814d0ab5009e02683f3004e01741798131050e09fc0f5803f0af20a3c1f980090006004427740538022082a013c05d004e0c2414f8297009f02142bb4027804e02ac17d828d02aa05640a282fb00ba0bcc098828d07e60d4414382850506010c125830f013a026c0ed81c1056a013c0358011052e0a7c0c980e10296039406f8442804f04c413f80b7004e019c17d805d051a05541a8834d084a027c1258423066215bc2af81150649009e04a805d05e6014c14b802680a702dc02e82f7021a0bec14683f3069a0a1c141804304960c3c04e81c1056a014c20d82e108250436098827f00cd02de04a82fb00ba0bcc098827f002e009416f802b0342068c0868067816e02cc033820a821b005c01282df00560b841f98159082a042c086805305320274013409585f60a340aa8159012a0512192c351056a106212cc2590af90be614b859c81370a3404d830e828f0c24168405d82620a3402e8325051a123c1a8814706060e8a0a3c28d05690176098828d04020c9c15a805d051a123c1a8828706060be40a34327851a080401482af05f10c9601482af03b61452187c0430496023a04dc2870262068405781a3051e0a341a8827f016e027404d817300520ad40a34131851a055414781590262051417dc04d00510be6026859685df071c1aa42d787e60a1c14181bc85870d34141827f058504061f982d70b41032e08080ca85b30fcc0ac85a10a9203ec2b742d78b2206c42be40a3814614b2168c32f002d09461a682508593036c0684251867208e42b0414380520134141827f049e050c12842c38672050412841a98352066a15bc2d105250ad62478351023e04740ef830085670564007800d09e50abe247835103b20c02090c01502410a7606d80d284f30464068426d85a209a2135c2cd04d30a6c149425b82de0c8a12cc00f0a9506ce0d9859081430d4405042578b1615fc0bf8572849b0ccc19a80248143092405084668493024c1a8847505ee11e20ddc2cf007206ec06040e58a6a150c2a38537022a039206fc0df09da036c27340df81b2037c2ac423f84ba095211bc03f000508ae119822d02e9089e285850d051105f60be82c2841f07140cd420d85420a4a105c16304d1082615480bc83fb07f436541a983520efa103c0090b5907ce1ad83da83e3044407841ef8472085c05741cd8cf2044c2fa41ad8d5205b20d5c309056d06a61ad80ec834f08e40cf4195822603520bcc6a101d905de00780070b7505ae0e386bd0335059611b808082b706d40cd4157838e05b20a3c48f0a9d04c60218156825f0d2c193412987920eca08dc39b06e104160498352818305840d440b7818202da059c0c1016503d61a8830e81cf058c10340c982be05e205ec15f02ed02ee0b18208815f058c105409782c2069a048c1610359023e0b081aa81130d341a2405b808a0eea025c0290ac500c615481e3002a05ea014c0290d9e15c4007853c80530d3c24780290096085c1a88031051a0afc160817d01ae016c3678551001e14d2018c04702c600c2028c161003500c6014848f02e100a601480310aa500a6018811b050e09fc01482d905a20b6c0f28351050609fc2ae85590abe156c2aa8309038a04bc09e8255098100a609f80310236056c143827f0aba157c28d802903d6048428380b70396023c056813d0a4900a6023848f0062046c2ae855902c60a4c01e83c3015e02ec19780b1053600a2020c6bb033d00c6020803109d2161a018c051008a1a9c146834f091e0c8c023828f069a00c405a81c3012206b2018c051008a010435384e9069e123c19182170236168c291859d051e0a1c1428093023205b428b83ab075a0f0c1eb83c706de0e1c04480d3011a03742788011032200c2028c6a7008213a408d85a30b3a0a3c143828504fe07940ca8590808f0d3c2478323050a09fc11240418d4e) (ReplayFast.packedGroup 6 0x13da018c01300ee00cc01881e300da09d405941a1867e0ce20cec1d90859061e00485b882fb061c0be412b8d9204ac0b4417d8d4a1a740b4817d01a104ce05681190265064616a86c2808308ec0e28040831b0c7c18d41898476067a0bec0d702f9061e18382fc829b0aac0a64185862618820c0c32b063505ce189867682df0c4c336416d86560c8a080c2d50201057608a869903e60bf20acc00d0ba505561ab819c829b088c0f0817a820f072403c405780ee015a048c091020e023a064c21f031a032208fc11701e1037606e80d08083010408f414b838e1afa0a4c3110185051e14f82970c35050e14f8612826f09dc05941358b9e0034325413386ca05a2098c1c300c504be08b81cb0259015603b80548253036c0d54123800e003c2de41218d96030a08fc21902d9046e138823e821f029403f40df8072037c01281cf0181043604880c104de042e12f8252820f075c06fc1b701bd01a6145821b0126039a027c09100d2013a082c107004104060ec8091002e0302079c115059103b612e8263011d03ae146828b05720c02072c03903a206dc060402f805e0242071c25d00490386009818f0191037e0dc8024819b08c40ba40c5822a1a8a02ec29f00b902ae15180aa81530a8c05440c385a610ba04dc2a5013502261328088817f04dc01040b7859609a2050c2cb014102661658098816b077c05140b185961b0a055c29706560afa054c29706560b02039c2db00e5005e2168017041101860e4811900c1029e06481f702f501a604781f50121017603480cc803b071400e869a805f07d401780af00ba02ea051c2d50121028614d86c2813f08840ba409d86560c5a04dc18f002602f204cc295041902560e5856c812708cc11680c881170b540ef80c0810b0984044407b8d960c0200bc26f002d01ce02280c0802f08bc00b4061833e0d8c0304069829e0082033c0c3018a01f2032c1690d520f32031c08b02da046c1d7405d845a013e1398024809b0b4c025c2a102e1011e053807c805f097c13180ba80530b5401c81b90181005e00b8072804f005c3664025802e0a22010c01702b9007611e8040802f1a9c03d828d06a2123c00b802100520c041a7801d02e60c8a00ec021051e00dc00e402180420a342478351002e0c040e1830302220094215819a804b0084146848f06a2005c18081c306060444128802702020084012801d051a0d4424780170606044418081c3004e00ac023802f0145011e146848f06a2005c18081c306060444010802b004a00741f98531005f0a3c00c402b847a1582010c01d004200d4012828f000500961468351091e005c1818301004e0a1c13f827b00d2079a010c1590042051200ec28d091e0d4400b830103860c0c088801d04a20504010c15900ca0e441a6828d0672009c0a1401d803a009c1f98287050606fc0158159053e043c1a6802105f20a5c2cc854309fa03fc197847080430fcc0ac829f021e009c1438283037e0d441a782ad004a00842d085490a0203fc236846f01c60e22012c2ad01c6011a010c02707e60a1c14181bf065e00aa00ec159003a06d427c81b1003b0fcc0104017852e005c14f80e2802f019c026801707460c2404981b1052e15da00bc017009e012c247834f069a0074012825b0965009601382d6803b005c01283a3009a0bdc027804b004e0d441a7834d050e09fc163801d0996116424984ab03d20484031802f030a100a00ec017004e0fcc1a68287050600740de8498803b0e8c033804d0612005c01282f70616013c0258167004e08a400e812907d2009c1f9834d050e0a0c0de8449026604ba00ec3f3069a0a1c141827f031206f42598487089207a4031801d07f9013600b804f0096059c033802707e6123c1a8834f069a0a1c14184d9098e1154099832302de0b1c25380b10452162c09783e7076201340de84b6809b07b40d88186802f0e8c033801706120a5c027809305c20b7c143802705060fcc0de802b05ee06a42b4828d069a050c19c832f0b39005e025805d0126013c0258067053e005c14b8287004e0a0c1f981bd06a209fc026824f010a15dc2ce81b1066212d2042c283004e09fc026824f091e0d3c1918017010a0cc412c408586a2021426040938096009c026805d036502160b780f2809f0e8c01383f306a20d341438283037a0214015804f05ea12da042c28705060e8c03d81c90096019c147828504fe05640d881b5044e13dc27c40718066000a027c3a300ce0a1c013828307e606f4038829f052e01ec0e480930386012c2478351050a05642238485024202f40cb804f010a141427a828f04fe0acc019801900ee02cc036408581b6003c2a8407b853e009c29f800f0ae501c617a81228097019c14f83f3004e0e8c1468351069a0a1c14281590052042c0388339047201ec0498085009603ec0758393077a02540e2819d036215c2025c0290aca071402540858a7e071429e407b853e05641f980290216009c143827f03ca019c1a8834d050601ec23b84c705c606f4259407b853e05641f980290216009c143827f03ca019c1d18283010a0a7c0ac83f30052042c013828704fe079403383a306a20a0c23a82df00f501c614f815907e600a40858027050e09fc0f28067074601c429f856501f6047c0504095852e06440c08257061211a2038c29f02b2))) (q (q (ReplayFast.packedGroup 6 0x88405780e701a208fc049809f045609f40098196819f013c0b186210132187c05380970c2902e608a81c50171033609d80208197036c08a81c501e6019c1c38217077a069c05740c983ea03ca059c221016600242d440c18c5e02ee0078618817302e40be40a7844205b2051c1630345025e0e28115036a07cc078409182c609b2046c217008901a60c0806f0139013e027805d0c2d013e007862c804b013c30b80a30c2a02242d480690c3e009430c83130c4204fc04b860f0c2200440b285e080d3050c0068147011216a40a1804f0c2e028c30a817f0536187414785c50d6617843078119014d013e0348615011a02242d44025809e09041228143001a171406f80250422074a027c143051a02bc05d804f001a024204bc143011a025c30b408d828e050c14d861d051e02f42f080798d660232034c0790c3e0a6c14b80890b52004c0348619029a0324060828101960c4c2f081210c41032e034861906261884307813f02ca1842034c08900d216a2060c013004a03fc0c58208817b05fc0e84079853618740a181b1028e0a3c18480c1017a18440cd807901120ed408b85a9072a178417586b301f102f60a3829b0c3a050c14780bd0c2a05fc00481d10b5201642f040bd853618740a38309028606c405e85e1020e183a05ec0bd028503060a181c9038a178430a80bd80da0232051c0890b52004c0a180978092023600685c48113002430940878872034a039c21100e501ee0a9814480e7074c12280ba80df054c044405181f6033a022c20f0d761a6a01ac219029500be1ad86968053010c125802e802f0c4c340400183b20aa416a8017000200d411580cd021d00060ec82d5002e00e405180290376000410081ff05520434129817503ba03ac037401780020aa40ff801705aa05841e783130bbe002c32f401f862618da00bc1ff00020c4c006800f00ba175a000c16105520b54149829f002e007c0ec8001014600e403f400180020aa416a8161079d00060ff80730086007c000819d04de094c130825d0502076415480bd034a011401c82d502c2014414d82ed05e2042407a81d680a3014400f807303fe010c000819d04de094c14081d905520b5403d407f801e0562028c2d500a101ce16a82a9002e007c080801302c20f3c1184017803e005a02dc2450429005e305801702c2028200bc017003f076416a801f018200040d5401f83b20aa4110819d02ea00040fd80a3048a06dc0e9401783b20aa4102868b00e6005c02d80a3000200e402180bd033a07ec10b862f0bea19fc0e085dd015a099c13180fd01de0e341b68087011a01fa00bc1d900e6005c00982d5040a05842fa86790b7a007c33f8697071a1a7406e801b0d11007e039801f048e097c114401f83b201cc00b801304be06940ff82a905aa0814086825302ea09f4182801f03ba03ac15e81c10b7a047406580070cb101ce34581d905aa081403980c1012e00e402182390c5e17d433f85dd015a03f41bd41ff83b208bc0ec82a902c202f402681ff02910016119800b000a16c2119c5d1000e169a118c00f001216d2117c2d502c20004060804d03fe030a089c0fd01f6174206ec11301b908b618985de845304f409f825280d3004c034422781f6089614e869f01dd01a6110806883c30a6c02f81950426078418f8318809305840244223862619d2090c1e30241087e00585c2842b090401241ff8552057c05b41078232041a07ac2bb01e9064e1958297054602a416281ff0325038610a80e083af0a6c0eb41b3801e06ca0c8c161032107f60f181fc83c3054c0f041b7846606da064c0130191060614b818084370c4c2fe420d86261922105c3070155027e155809e8103084c0404205807e005408041fd802a08220eec27d05aa0772035c011006601dc03541f7814a14ea0fac69f0d7104960e5827902320e1409282fc83e70e3405c833505fd02c60b180b083db0c4c32f41dd83ba01ea0f5c6cb068600820f4c63b0c8605fc31e41e58bae0c4c2e941e1866e02120edc1630141075e1a1831483430b340d0411b866e046a07fc1e101fd05ee169811d060904ae1378254814f072c095409382f6029c138825d01260092037c15f00dd05b6151816c83730a9c0dc41d38176039c120821d0049030e0fe80c283a306c417741bf849606fc057406980d202ba0dfc28d0496010c0df41cf815e06fe02780ba83730b4c18140f981f2171430880fd0c3906de13181fb004906d60e281150ac106ce004800d0b49046e102831c81ff074c01240f9823603fc07c86288237172c07d85c681a3039c08d80ae80cf10e4068404f80ce013a017c067005d00d603380348203019c080410580ce041200bc067002d02fe03380be80bb019c02e402580ce0092010c0670041038e0bf845e80d3019c145817b04e2029c073806901c502d601f80b48207071408141ab844206720d4c2130639022e01f808a83470a5415b41958426039a0b2c697071a1a740ca413782c2004411b40f581ea028436540ed852e084c0c0406f854a0a4a027c0ed009d01ae035813700dd023e0568600805f0a44017808e809f08b402740e585a60ce2070c1650635024601c80430b8900d601a8090813b0a5c04e40c98556032206fc2d501c902ce15280e0812302cc1238090819b08d406640b38122090c06f406d82be) (ReplayFast.packedGroup 6 0x7600e864c802302fc008401d80220074338813f02e50076020801100ea19a40e2802f027e19cc09e801f003a040c10b83b70d4a05a40bf816d0cdd0106008813f00ea01e400f83130c1201043364079827a004203ac01105b606640b08167003500be32c8011027e07b200dc01b0005004603c8653002202042f680750cd6071c3238025805e024c1d7802480eb059c0cc80ed00e9020600880790cba058c04486b301010226078807980f2023400840798022059c0768002808b04dc0144011802219c418980cd0ced004605380110ca201143208097019a19ca022c6690c8204dc0b285ea8023029c05780790332022410c8313008a01040d7801f028203d401d80108113180404485ff06260504304407980f2086405a80c50c7d02d61898137019a0046008864880f3033403c40a7812a08c400480dc812b196406681ec8117085c0b640798626182201ac23b0069004605d85ee8007000c0088661019a199c04a83130cc50046001801100e619a418980cd0cd901ce0b180a100b7032c042401180b600440b083130c9202840a0813f00f2183c30080d7014e179202dc011019a0584189865f00b617bc01f86b1030d016e18980cd02ca02fc32a403985aa00e2008c0110c8218ec16a80f9007300e406f81cf00e6016a008c043019a00440b080a1054e03cc2f580b50116077408540f382ca039605f8650812b07840c8401185aa039432c82d501ca058409e8651046205942f586b300fd000e001801100ea19ac062864f027e05ba03ac011019a088c066801102e6033400881010006025400880ff062603340b0865f00ea1acc079407582fe01d204ac003002202540668222812b03340b980cd012a04061898666812b025409b80ff819a0c4c07ec1870cbd025609e80cd00c6033405c80bb005e08641d780950c05037606680b281730c4c2f740b3862616e2057c0cd00c70c4c32a401180c6000c021801080bf033402f40ad82c61ac2008c6630cd219bc33880110bd6072c08c865902fe049a008c659046219640b0801100320562031c0630cd20246065809080c7000c0318663015a17a407e81650c9902b60b08657016602e2031c003008619bc33886190cb205fc05685eb00c6181a056c1370461020600685d480eb17bc310860900c7072c0994043832a084c0f0818c8053078404080e10d8d000e31f864700c60504324800306261902001c04302c2190c31e8029049606fc03a80af039e18e410b82cf0c8a0c2409785e50006004406e406380c602b400880a2815b018c0b0823680c7183c323863d0bca072c07f86410c7a180410c80ad00c503fe2f2863d039607a40b483a9071e047c31c80fd83c20654190807481f3003c00685cc81eb197c079c00d0bad0126024863a81cb092c02181ce8093003407280490b990186056823d00c103c632e80090b6d03ae31d800b0bb1039e32f8007800e16fa015c1c30055028e0bb80dc80f701ec05140e580260376103863a810b024402fc05f01ba04e404240e38426020a048c1e10121019e0338134800b06cc00240dd83c206a206bc2a702f502960af807f006e08c202bc00f0cfd00ee01d80a500ad035600780d380161772068c141009d033e007867c8197017c0ca81e10235030e11081948113071406180888127119404940c3877a0622060c0d5022206e418281f903d6079c13880e4817b057c155826a8177072c0d680928147028c2f340b9826e06ca059c6b3001216ca053c219015a04c2051c00d0b81027e06285d48133003c00385bd02c21aca049c3930d2d02261c9869880f7003c10f40798116077c0614067801e002c2ed401f80ce013c03c800f003d01e6027809f0111019e04f80c080cb0aac011404f8046013c03282a7001e18d2032c2a70c3d013e03d804f0126028c04f80c100f204fc0e28099001e036c312811501e6019c0328386813303143134079809e024c04f80a30182186c1798167038a04fc03c80990c25028e01180a30556185204fc09f00460a2c0484037802600da04fc13f013e024c011804f014e0a9c05986310c4a188c06586348167003c04f40a7813e008c051c2ab001e18aa04fc023009e0aac30a82a7011a187a04cc1a10472038a049c2a3004502460d4805f0122054c04240918352017c0ca83410255023602f808d032902260448620811b085c11c86c081130c4c30c4023804601ee307800f0c4501e630d86150c3a184430f8309022a071417e812d07b201961018464804b07bc0ab4023819a008c00f80cd0046003c0c24023804a0334309802300f218ac318804f0c6e18bc0b1807b0c66022431280650c6a0784362406581b60c240e2800b024a17242f186b30b56060c03281288113089c309407b84da02dc31280970c6901e6049862e804718bc011863302c6013c053862b00f60a5c362863502da071410b821d0d360ea41d783590876034c06a86af02b6035c08885e30b9201ac0c94023814618940b180990c6a0a540278023014e18aa012c0bb011a0334012800f009e186c049861d0c2a02f42f08163011201e42d4408d81760094066807b001e18740598615009e06c40b182ad028e1b1430f808d02d90096012809101750096066800f0049008e08a80b9004501ee03d809c804b013c31086190c22033c0498615004a025c058861e8127)) (q (ReplayFast.packedGroup 5 0x46002800f00ba00a40014009800a003c02e80090332058400f8010804b038c0484009800a003c0028009019a03a402e86ab022200440ed829b00060384012800d03c90096019806b028a1b1c0234009800a016c35581110012017400880cd0006008c01280b30461009603585090076020c0ea80748047008c03f4005800a00b40b280cd0bfa022401a829b004a03142fd40358bf200d407685f6806b017400180fb00f6032401c85fa805b001401681650be500b60b2802d0bea033410d402d8be2024401685f9053603342fe8097016217ea016c2dd00bd00160148035019a0204016803702c200143598007819a0c4c0034005807e05843588004806f026406a402d805a00dc18980cd0c1a08640228077019a03a40248691030202740378153020a0102024c0db053a021c1c281c3071e07c42844045819a01740734037819a0174011c313004500b634380d5019a1a3c01680970d1900b60918037008a0c3405480ab005a009c03e404580ee03340748689044a03dc0178151008307dc0a24037819a1a2c07d80ef071a1a7414e80690d1100d602e80950053011401480530121001602e8004806704e4010402f8066015200bc0170cfd009616a81630d85008e02080f4803703e407540038006006c02185ea803f0b54012401b819a02e4001c01f0036196400186630c8205940528650803f00bc00180230c7a007c024863e803f18ec0cc863d017a19140a081b1003e08ec0478154805f0834011c003004604040b2813f0c99008e066802f0626057c07e803701e9000e00d800301e61902001c0230096000c0cc8141009e00d430040038096004401181670c7e058402680028097008c10640258096000a011c02500460044030819904760342030c2a705a6071c0cc8167033e052c1db82170d3a05b40604023804600be18981650ca9008e00882a703320c4c09e8023006a1822012c0cd0022059c0018297032205ba00dc0c3005e0184012864d05b6066400d4061818600bc012864d027e00bc06186670cc218f4012864d0402023404280c302c604f430a80610142199200dc163003500be008802f05aa058c0cc80c3003500be0398010804b030c0128011005d00960618025005f059431e4025805e058c15382d30186022c01280928117058c15382d30186022c049c1710005022e0ed86450c760a9c1698163018607440b881e8805f022c0ed80c300060a9c01780848117076c06180250c7619140e881b103d2022c0b5402f85aa00ba012c1c70049023630380c30c09022618985f481031a14189868280f30024325407584c606f2020c00f0016177a017c16302e1) (q (ReplayFast.packedGroup 4 0x140008011001600140008009019e00e402b400b817e0014000800b00230804006c0cd001e005a005c001000a002402b8199004900260008006800b001400080bf019a0174031400780ba019a002c001000a02fc02e8078800b001402e80e50006058c35980bf0b5d001602e8005000e003432c400780ba000c0b1800d0b62016432540058006173c2e985a5007a02b2000c009001e002400280010016001c0668313002205942fe401182be1aca005c0090002002c066822c80030014004800101860044009868d0d12026c0c781c304160572009c00101861a341c586988023001400480c30245000600a801100020334061815f00ba004c00c8065003e008c34786870d120734015809a8047004400f80c301b613ec2fa401f8026057c00c8030802b0aa4061815f003e16f42fa80d900a2005200fc06d0021005605b868a8023030c0694009800a0024008805d000601b400a805d001a027a00ac05d000600540af807105560c4c011815f04d6007a011c05d0cbd007e02e865d0cb6045408981788023001400f805d000601b402e82a90006030c0af80b70022008a00fc00500120174189865f0552057c05b80030023078c0fe804d02910026002805d0006030c32c806d00ba01fa002c009000a0044007805d0cc6017418980cd0ccd) (ReplayFast.packedGroup 2 0x4005805d0002002431d4001800202fc0218003001a0174002863880070174006800300da001a006c0430019002e0058043001e19e2005c0c700130024051800b0035003e18980cd0cf50016002801c8017009c010814f005d00260078002800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12597 : (runProg 5 (evenMask 217) (s12597,get4 s12597 0) p12597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h74 h88 h89 h98 h122 h123 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u90 := (R u122 (R u89 (R u74 Z1343 74) 89) 122)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u91 := (R (R (R u89 (R (R Z1304 u73 73) u81 81) 89) u90 90) u121 121)
  have u93 := (R (R (R u89 (R (R Z1305 u73 73) u81 81) 89) u90 90) u121 121)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u123 (R u91 (R u89 Z1390 89) 91) 123)
  have u95 := (R u123 (R u91 (R u89 Z1399 89) 91) 123)
  have u83 := (R u123 (R u91 (R u89 Z1401 89) 91) 123)
  have u75 := (R u123 (R u91 (R u89 Z1402 89) 91) 123)
  have u29 := (R u93 Z1466 93)
  have good : Claims4 f s12597 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2083,(R Z4900 u127 127),(R (R Z7307 u75 75) u83 83)⟩,⟨(R (R u74 (R (R Z509 u66 66) u73 73) 74) u90 90),(R u112 Z2478 112),Z5547,(R Z7651 u98 98)⟩,⟨Z1127,(R Z2834 u127 127),Z6100,Z1127⟩,⟨Z1822,Z3458,Z6580,Z1822⟩⟩,⟨⟨Z172,(R u123 Z2229 123),(R Z5291 u127 127),Z7410⟩,⟨(R Z693 u10 10),(R u113 Z2602 113),Z5765,(R Z693 u10 10)⟩,⟨(R (R (R Z1199 u83 83) u88 88) u95 95),(R u123 (R u91 Z3045 91) 123),(R Z6272 u75 75),(R (R (R Z1199 u83 83) u88 88) u95 95)⟩,⟨Z1899,Z3620,Z6688,Z1899⟩⟩,⟨⟨(R u65 Z237 65),Z2326,Z5377,(R Z7494 u83 83)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2676,Z5828,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u93 (R u89 Z1511 89) 93),(R u122 Z3201 122),Z6376,(R u93 (R u89 Z1511 89) 93)⟩,⟨(R Z1976 u98 98),Z3680,Z6887,(R Z1976 u98 98)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u112 Z2377 112),Z5423,Z7531⟩,⟨(R (R (R Z1036 u83 83) u88 88) u92 92),Z2749,Z5930,(R (R (R Z1036 u83 83) u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3337,(R Z6456 u98 98),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2020,Z3859,Z7068,Z2020⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R (R Z2134 u73 73) u121 121),(R Z5056 u127 127),(R Z7319 u75 75)⟩,⟨(R (R (R Z536 u3 3) u9 9) u27 27),(R u112 Z2487 112),Z5564,(R Z7748 u98 98)⟩,⟨(R Z1142 u88 88),Z2841,Z6124,(R Z1142 u88 88)⟩,⟨Z1843,Z3506,Z6604,Z1843⟩⟩,⟨⟨Z184,(R u48 Z2259 48),(R Z5312 u127 127),Z7429⟩,⟨Z721,(R u113 Z2613 113),(R Z5785 u127 127),Z721⟩,⟨(R u32 Z1216 32),(R Z3078 u58 58),(R Z6312 u98 98),(R u32 Z1216 32)⟩,⟨Z1920,Z3645,Z6779,Z1920⟩⟩,⟨⟨Z261,Z2338,Z5388,(R Z7500 u83 83)⟩,⟨Z922,Z2680,(R Z5834 u127 127),Z922⟩,⟨(R u32 Z1532 32),(R u48 (R u32 Z3280 32) 48),Z6398,(R u32 Z1532 32)⟩,⟨Z1993,Z3763,(R Z6936 u98 98),Z1993⟩⟩,⟨⟨Z345,(R u48 Z2402 48),Z5469,Z7539⟩,⟨Z1042,(R (R Z2756 u50 50) u53 53),(R Z5992 u98 98),Z1042⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3393,Z6472,(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2027,Z3863,Z7086,Z2027⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u122 Z2165 122),(R Z5192 u127 127),Z7399⟩,⟨(R Z591 u10 10),(R u113 Z2511 113),(R Z5583 u127 127),(R Z7758 u98 98)⟩,⟨Z1148,(R Z2892 u88 88),Z6140,Z1148⟩,⟨(R Z1865 u98 98),Z3522,Z6628,(R Z1865 u98 98)⟩⟩,⟨⟨(R Z191 u66 66),(R u112 Z2275 112),(R Z5326 u127 127),(R Z7447 u98 98)⟩,⟨Z741,Z2646,Z5792,Z741⟩,⟨(R u32 Z1426 32),Z3108,Z6332,(R u32 Z1426 32)⟩,⟨Z1930,Z3656,(R Z6796 u98 98),Z1930⟩⟩,⟨⟨Z289,Z2343,Z5408,Z7505⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u113 Z2714 113),(R Z5859 u127 127),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 (R u93 Z1548 93) 96),(R u112 (R u96 Z3310 96) 112),(R (R Z6412 u83 83) u98 98),(R u96 (R u93 Z1548 93) 96)⟩,⟨Z2006,Z3811,(R Z6949 u98 98),Z2006⟩⟩,⟨⟨Z352,(R u112 Z2429 112),Z5479,Z7548⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u29 29) u53 53),Z2785,Z6028,(R (R (R (R Z1068 u5 5) u17 17) u29 29) u53 53)⟩,⟨Z1800,Z3430,(R Z6536 u98 98),Z1800⟩,⟨(R u48 Z2048 48),Z3875,(R Z7128 u98 98),(R u48 Z2048 48)⟩⟩⟩,⟨⟨⟨Z158,Z2204,Z5231,Z7404⟩,⟨(R (R (R Z644 u5 5) u9 9) u29 29),(R u113 Z2552 113),Z5759,(R (R (R Z644 u5 5) u9 9) u29 29)⟩,⟨Z1167,(R u122 (R (R Z2995 u90 90) u121 121) 122),(R Z6236 u75 75),Z1167⟩,⟨Z1871,Z3566,Z6656,Z1871⟩⟩,⟨⟨(R u65 Z227 65),Z2295,Z5338,(R Z7489 u83 83)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2666,(R Z5813 u127 127),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u93 (R u89 Z1498 89) 93),(R (R Z3152 u121 121) u127 127),(R Z6362 u98 98),(R u93 (R u89 Z1498 89) 93)⟩,⟨Z1959,Z3665,Z6805,Z1959⟩⟩,⟨⟨(R Z296 u66 66),(R u48 Z2362 48),Z5415,(R Z7524 u98 98)⟩,⟨Z992,(R u113 Z2725 113),Z5869,Z992⟩,⟨(R u96 Z1651 96),Z3326,(R Z6428 u83 83),(R u96 Z1651 96)⟩,⟨Z2015,Z3824,(R (R Z6961 u83 83) u98 98),Z2015⟩⟩,⟨⟨(R Z404 u88 88),(R u48 Z2462 48),(R Z5487 u127 127),(R (R Z7590 u83 83) u98 98)⟩,⟨Z1101,Z2797,(R Z6062 u98 98),Z1101⟩,⟨Z1815,Z3443,(R Z6552 u98 98),Z1815⟩,⟨(R u112 Z2064 112),(R Z4720 u127 127),(R Z7132 u98 98),(R u112 Z2064 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R u57 Z2095 57),Z4901,(R (R Z7310 u75 75) u98 98)⟩,⟨(R (R u74 (R (R Z510 u66 66) u73 73) 74) u90 90),(R u112 Z2479 112),Z5548,(R Z7734 u98 98)⟩,⟨Z1128,(R Z2835 u127 127),(R Z6108 u75 75),Z1128⟩,⟨Z1828,Z3500,Z6584,Z1828⟩⟩,⟨⟨Z175,(R u123 Z2232 123),Z5303,(R (R Z7413 u83 83) u98 98)⟩,⟨(R Z697 u10 10),(R u123 (R u113 Z2603 113) 123),Z5779,(R Z697 u10 10)⟩,⟨(R u32 Z1209 32),(R (R u123 (R Z3046 u121 121) 123) u127 127),(R Z6292 u75 75),(R u32 Z1209 32)⟩,⟨Z1901,Z3632,Z6700,Z1901⟩⟩,⟨⟨(R u65 Z238 65),Z2330,Z5378,(R Z7495 u83 83)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2677,Z5829,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u93 Z1512 93),(R u122 Z3202 122),Z6380,(R u93 Z1512 93)⟩,⟨Z1977,Z3708,(R Z6891 u98 98),Z1977⟩⟩,⟨⟨Z336,(R u112 Z2385 112),Z5427,Z7532⟩,⟨(R (R (R Z1037 u83 83) u88 88) u92 92),Z2750,Z5934,(R (R (R Z1037 u83 83) u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3384,Z6460,(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2022,Z3860,(R Z7072 u98 98),Z2022⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R (R Z2135 u73 73) u121 121),(R Z5164 u127 127),(R (R Z7355 u75 75) u98 98)⟩,⟨(R (R (R Z538 u3 3) u9 9) u27 27),(R u113 Z2506 113),(R Z5565 u127 127),(R Z7749 u98 98)⟩,⟨(R Z1143 u88 88),Z2843,(R Z6130 u98 98),(R Z1143 u88 88)⟩,⟨Z1851,Z3517,Z6608,Z1851⟩⟩,⟨⟨Z186,(R u48 Z2261 48),Z5313,(R Z7444 u98 98)⟩,⟨Z724,(R u123 (R u113 Z2615 113) 123),Z5786,Z724⟩,⟨(R u32 Z1218 32),(R u123 (R u122 Z3080 122) 123),Z6316,(R u32 Z1218 32)⟩,⟨Z1922,Z3647,(R Z6783 u98 98),Z1922⟩⟩,⟨⟨Z276,Z2339,(R Z5389 u127 127),(R Z7502 u98 98)⟩,⟨(R (R Z932 u66 66) u81 81),(R u113 Z2708 113),Z5835,(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1534 32),(R u48 (R u32 Z3283 32) 48),Z6400,(R u32 Z1534 32)⟩,⟨Z1996,Z3764,Z6941,Z1996⟩⟩,⟨⟨Z347,(R u48 Z2405 48),Z5473,Z7542⟩,⟨(R (R (R Z1064 u17 17) u29 29) u53 53),(R (R Z2757 u50 50) u53 53),Z5996,(R (R (R Z1064 u17 17) u29 29) u53 53)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3394,Z6476,(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2028,Z3866,Z7088,Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u122 (R u74 Z2172 74) 122),Z5208,(R Z7401 u98 98)⟩,⟨(R (R Z616 u75 75) u92 92),(R (R u113 (R Z2521 u81 81) 113) u121 121),Z5584,(R (R Z616 u75 75) u92 92)⟩,⟨Z1160,(R u57 (R u49 Z2910 49) 57),Z6148,Z1160⟩,⟨(R Z1866 u98 98),Z3524,Z6632,(R Z1866 u98 98)⟩⟩,⟨⟨(R u65 Z221 65),(R u112 Z2279 112),Z5330,(R Z7448 u98 98)⟩,⟨(R (R Z773 u75 75) u95 95),Z2647,Z5794,(R (R Z773 u75 75) u95 95)⟩,⟨(R u32 Z1431 32),(R u57 Z3111 57),Z6336,(R u32 Z1431 32)⟩,⟨Z1931,Z3658,Z6797,Z1931⟩⟩,⟨⟨Z293,Z2344,Z5409,Z7508⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51),(R u113 Z2718 113),(R Z5862 u127 127),(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51)⟩,⟨(R u96 (R u93 Z1549 93) 96),Z3318,(R Z6416 u83 83),(R u96 (R u93 Z1549 93) 96)⟩,⟨Z2009,Z3820,Z6952,Z2009⟩⟩,⟨⟨Z377,(R u112 Z2432 112),(R Z5480 u127 127),Z7551⟩,⟨(R u93 Z1070 93),Z2787,Z6046,(R u93 Z1070 93)⟩,⟨Z1809,Z3433,(R Z6540 u98 98),Z1809⟩,⟨(R u48 Z2050 48),Z3876,(R Z7129 u98 98),(R u48 Z2050 48)⟩⟩⟩,⟨⟨⟨Z159,Z2217,Z5233,Z7405⟩,⟨(R u93 Z652 93),(R u122 (R u113 Z2553 113) 122),(R Z5760 u127 127),(R u93 Z652 93)⟩,⟨Z1190,(R u122 (R (R Z2996 u90 90) u121 121) 122),(R (R Z6244 u75 75) u83 83),Z1190⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z3613,Z6660,(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R u65 Z231 65),Z2313,(R Z5339 u127 127),(R (R Z7491 u83 83) u98 98)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2671,Z5814,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u93 (R u89 Z1499 89) 93),(R Z3180 u58 58),(R Z6364 u98 98),(R u93 (R u89 Z1499 89) 93)⟩,⟨Z1960,Z3666,(R (R Z6808 u83 83) u98 98),Z1960⟩⟩,⟨⟨(R Z299 u66 66),(R u48 Z2364 48),(R Z5416 u127 127),(R Z7526 u98 98)⟩,⟨Z993,(R u113 Z2726 113),(R Z5870 u127 127),Z993⟩,⟨(R u96 Z1657 96),Z3328,(R Z6432 u83 83),(R u96 Z1657 96)⟩,⟨Z2016,Z3825,(R Z6972 u98 98),Z2016⟩⟩,⟨⟨(R u74 Z498 74),(R u48 Z2471 48),Z5504,(R (R Z7596 u83 83) u98 98)⟩,⟨Z1102,Z2807,(R Z6064 u98 98),Z1102⟩,⟨Z1817,Z3446,(R Z6556 u98 98),Z1817⟩,⟨(R u112 Z2067 112),(R Z4732 u127 127),(R Z7133 u98 98),(R u112 Z2067 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z2110,(R Z4903 u127 127),(R Z7311 u75 75)⟩,⟨Z519,(R u112 Z2482 112),Z5555,(R Z7740 u98 98)⟩,⟨Z1140,(R Z2839 u127 127),Z6116,Z1140⟩,⟨Z1834,Z3501,Z6588,Z1834⟩⟩,⟨⟨Z176,(R Z2237 u75 75),Z5308,(R Z7424 u98 98)⟩,⟨(R u74 Z702 74),(R u113 Z2604 113),Z5780,(R u74 Z702 74)⟩,⟨(R u32 Z1212 32),(R (R Z3075 u58 58) u59 59),(R Z6300 u83 83),(R u32 Z1212 32)⟩,⟨Z1906,Z3642,Z6717,Z1906⟩⟩,⟨⟨(R u65 Z239 65),Z2332,(R Z5381 u127 127),(R Z7496 u83 83)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2678,Z5832,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u93 Z1516 93) u95 95),Z3208,Z6384,(R (R u93 Z1516 93) u95 95)⟩,⟨Z1989,Z3733,Z6932,Z1989⟩⟩,⟨⟨Z342,(R u112 Z2386 112),Z5429,Z7535⟩,⟨(R (R (R Z1040 u83 83) u88 88) u92 92),Z2754,Z5960,(R (R (R Z1040 u83 83) u88 88) u92 92)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3385,Z6464,(R (R Z1733 u33 33) u50 50)⟩,⟨Z2024,Z3861,(R Z7082 u83 83),Z2024⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z2136,Z5188,(R (R Z7361 u75 75) u98 98)⟩,⟨Z565,(R u113 Z2507 113),Z5581,(R Z7750 u98 98)⟩,⟨(R Z1145 u88 88),Z2867,(R Z6132 u98 98),(R Z1145 u88 88)⟩,⟨Z1853,Z3519,Z6612,Z1853⟩⟩,⟨⟨Z187,(R u112 Z2269 112),Z5318,(R Z7445 u98 98)⟩,⟨Z735,Z2628,(R Z5787 u127 127),Z735⟩,⟨(R u32 Z1221 32),Z3105,Z6320,(R u32 Z1221 32)⟩,⟨Z1923,Z3649,(R Z6793 u83 83),Z1923⟩⟩,⟨⟨Z283,Z2341,Z5393,Z7503⟩,⟨(R (R (R Z934 u66 66) u81 81) u90 90),(R u113 Z2712 113),(R Z5837 u127 127),(R (R (R Z934 u66 66) u81 81) u90 90)⟩,⟨(R u32 Z1535 32),(R u112 (R u96 Z3306 96) 112),(R Z6402 u83 83),(R u32 Z1535 32)⟩,⟨Z2001,Z3799,(R Z6946 u83 83),Z2001⟩⟩,⟨⟨Z348,(R u48 Z2410 48),Z5477,Z7545⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z2781,Z6008,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3424,Z6480,(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2041 48),Z3868,Z7091,(R u48 Z2041 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u122 (R u74 Z2178 74) 122),(R Z5221 u127 127),Z7402⟩,⟨Z618,(R u113 Z2549 113),(R Z5586 u127 127),Z618⟩,⟨Z1161,(R u122 (R Z2993 u121 121) 122),Z6156,Z1161⟩,⟨Z1869,Z3525,Z6636,Z1869⟩⟩,⟨⟨(R u65 Z225 65),(R u112 Z2286 112),Z5336,(R Z7449 u98 98)⟩,⟨(R Z774 u95 95),Z2648,Z5807,(R Z774 u95 95)⟩,⟨(R u32 Z1432 32),(R u57 Z3117 57),(R Z6352 u83 83),(R u32 Z1432 32)⟩,⟨Z1934,Z3661,Z6799,Z1934⟩⟩,⟨⟨(R Z294 u66 66),Z2345,Z5413,Z7511⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51),(R u113 Z2719 113),Z5863,(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51)⟩,⟨(R u32 Z1580 32),Z3320,(R Z6420 u83 83),(R u32 Z1580 32)⟩,⟨Z2013,Z3821,Z6955,Z2013⟩⟩,⟨⟨Z379,(R u112 Z2434 112),Z5484,Z7556⟩,⟨(R Z1091 u81 81),Z2795,Z6048,(R Z1091 u81 81)⟩,⟨Z1812,Z3434,(R Z6544 u98 98),Z1812⟩,⟨(R u112 Z2058 112),Z3881,(R Z7130 u98 98),(R u112 Z2058 112)⟩⟩⟩,⟨⟨⟨Z160,(R u123 Z2218 123),(R Z5284 u127 127),Z7406⟩,⟨(R Z666 u73 73),(R u113 Z2555 113),Z5763,(R Z666 u73 73)⟩,⟨(R (R (R Z1195 u83 83) u88 88) u95 95),(R u122 (R (R Z2997 u90 90) u121 121) 122),(R Z6248 u75 75),(R (R (R Z1195 u83 83) u88 88) u95 95)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z3615,Z6672,(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R u65 Z232 65),Z2315,(R (R Z5351 u90 90) u127 127),(R Z7492 u83 83)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2673,(R Z5815 u127 127),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u93 (R u89 Z1509 89) 93),(R Z3184 u58 58),Z6368,(R u93 (R u89 Z1509 89) 93)⟩,⟨(R Z1971 u98 98),Z3668,(R Z6841 u98 98),(R Z1971 u98 98)⟩⟩,⟨⟨Z300,(R u112 Z2375 112),(R Z5417 u127 127),(R Z7527 u98 98)⟩,⟨Z999,Z2734,(R Z5871 u127 127),Z999⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u95 95) 96),Z3331,(R Z6436 u83 83),(R u96 (R (R (R Z1658 u88 88) u92 92) u95 95) 96)⟩,⟨Z2017,Z3830,(R Z6994 u98 98),Z2017⟩⟩,⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u90 90),(R u112 Z2474 112),(R Z5505 u127 127),(R Z7644 u98 98)⟩,⟨Z1105,(R (R Z2810 u51 51) u53 53),Z6080,Z1105⟩,⟨Z1818,Z3451,(R Z6568 u98 98),Z1818⟩,⟨(R u112 Z2070 112),Z4874,(R Z7136 u98 98),(R u112 Z2070 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R (R Z2133 u73 73) u121 121),(R Z5053 u127 127),(R Z7313 u75 75)⟩,⟨(R (R Z534 u3 3) u9 9),(R u112 Z2484 112),Z5557,(R Z7741 u98 98)⟩,⟨Z1141,Z2840,(R Z6120 u83 83),Z1141⟩,⟨Z1839,Z3505,Z6600,Z1839⟩⟩,⟨⟨Z177,(R u48 Z2248 48),(R Z5309 u127 127),Z7428⟩,⟨(R u74 Z714 74),(R u123 (R u113 Z2612 113) 123),Z5784,(R u74 Z714 74)⟩,⟨(R u32 Z1215 32),(R Z3077 u59 59),Z6304,(R u32 Z1215 32)⟩,⟨Z1918,Z3644,(R Z6721 u98 98),Z1918⟩⟩,⟨⟨Z247,Z2336,Z5386,(R Z7497 u83 83)⟩,⟨Z883,Z2679,Z5833,Z883⟩,⟨(R u32 Z1530 32),Z3264,Z6388,(R u32 Z1530 32)⟩,⟨Z1990,Z3756,Z6934,Z1990⟩⟩,⟨⟨Z344,(R u112 Z2389 112),(R Z5430 u127 127),Z7538⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z2755 u50 50) u53 53),(R Z5980 u83 83),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1765,Z3392,Z6468,Z1765⟩,⟨Z2025,Z3862,(R Z7085 u98 98),Z2025⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R (R Z2159 u10 10) u58 58),(R Z5189 u127 127),(R Z7398 u83 83)⟩,⟨(R Z588 u10 10),(R u113 Z2509 113),Z5582,(R Z7753 u98 98)⟩,⟨(R Z1147 u88 88),(R Z2891 u88 88),Z6136,(R Z1147 u88 88)⟩,⟨Z1854,Z3521,Z6616,Z1854⟩⟩,⟨⟨(R Z190 u66 66),(R u112 Z2273 112),Z5323,(R Z7446 u98 98)⟩,⟨Z738,Z2645,(R Z5788 u127 127),Z738⟩,⟨(R (R (R Z1330 u10 10) u25 25) u58 58),(R u57 Z3106 57),Z6328,(R (R (R Z1330 u10 10) u25 25) u58 58)⟩,⟨Z1924,Z3651,Z6794,Z1924⟩⟩,⟨⟨Z288,Z2342,Z5394,Z7504⟩,⟨(R (R (R Z958 u17 17) u27 27) u51 51),(R u113 Z2713 113),(R Z5849 u127 127),(R (R (R Z958 u17 17) u27 27) u51 51)⟩,⟨(R u96 (R u93 Z1547 93) 96),(R u112 (R u96 Z3309 96) 112),(R Z6404 u83 83),(R u96 (R u93 Z1547 93) 96)⟩,⟨Z2004,Z3810,Z6947,Z2004⟩⟩,⟨⟨Z349,(R u112 Z2428 112),Z5478,Z7546⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u29 29) u53 53),Z2782,Z6012,(R (R (R (R Z1067 u5 5) u17 17) u29 29) u53 53)⟩,⟨Z1796,Z3427,Z6492,Z1796⟩,⟨(R u48 Z2045 48),Z3874,Z7094,(R u48 Z2045 48)⟩⟩⟩,⟨⟨⟨Z141,Z2189,Z5227,Z7403⟩,⟨Z622,(R u122 (R u113 Z2550 113) 122),(R (R Z5649 u90 90) u127 127),Z622⟩,⟨Z1164,(R u122 (R (R Z2994 u90 90) u121 121) 122),Z6168,Z1164⟩,⟨(R Z1870 u98 98),Z3564,Z6640,(R Z1870 u98 98)⟩⟩,⟨⟨(R u65 Z226 65),(R u112 Z2287 112),Z5337,(R Z7452 u98 98)⟩,⟨(R (R Z775 u75 75) u95 95),(R (R Z2651 u50 50) u51 51),Z5812,(R (R Z775 u75 75) u95 95)⟩,⟨(R u93 (R u89 Z1497 89) 93),(R u93 Z3141 93),Z6356,(R u93 (R u89 Z1497 89) 93)⟩,⟨Z1954,Z3663,Z6802,Z1954⟩⟩,⟨⟨(R Z295 u66 66),(R u48 Z2352 48),(R Z5414 u127 127),(R Z7522 u98 98)⟩,⟨Z989,(R u113 Z2720 113),(R Z5868 u127 127),Z989⟩,⟨(R u32 Z1642 32),Z3324,(R Z6424 u83 83),(R u32 Z1642 32)⟩,⟨Z2014,Z3823,Z6958,Z2014⟩⟩,⟨⟨Z380,(R u112 Z2436 112),Z5486,Z7563⟩,⟨Z1095,Z2796,Z6056,Z1095⟩,⟨Z1814,Z3437,(R Z6548 u98 98),Z1814⟩,⟨(R u112 Z2061 112),(R Z4620 u127 127),(R Z7131 u98 98),(R u112 Z2061 112)⟩⟩⟩,⟨⟨⟨Z161,(R u123 Z2223 123),Z5288,Z7407⟩,⟨Z671,(R u122 (R u113 Z2557 113) 122),Z5764,Z671⟩,⟨(R (R (R Z1196 u83 83) u88 88) u95 95),(R u123 (R u91 Z3035 91) 123),(R Z6260 u75 75),(R (R (R Z1196 u83 83) u88 88) u95 95)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z3616,Z6676,(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R u65 Z233 65),Z2317,Z5374,(R Z7493 u83 83)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2675,(R Z5816 u127 127),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u93 (R u89 Z1510 89) 93),(R u122 Z3189 122),Z6372,(R u93 (R u89 Z1510 89) 93)⟩,⟨Z1974,Z3670,(R Z6847 u98 98),Z1974⟩⟩,⟨⟨Z309,(R u112 Z2376 112),Z5422,(R Z7530 u98 98)⟩,⟨Z1005,Z2748,(R Z5872 u127 127),Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3333,(R Z6448 u83 83),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2019,Z3854,(R Z7000 u98 98),Z2019⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u112 Z2475 112),(R Z5508 u127 127),(R Z7645 u98 98)⟩,⟨Z1114,(R (R Z2813 u51 51) u53 53),Z6084,Z1114⟩,⟨Z1821,Z3452,Z6572,Z1821⟩,⟨(R u112 Z2073 112),(R Z4875 u127 127),(R Z7293 u75 75),(R u112 Z2073 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12597 ok12597)
