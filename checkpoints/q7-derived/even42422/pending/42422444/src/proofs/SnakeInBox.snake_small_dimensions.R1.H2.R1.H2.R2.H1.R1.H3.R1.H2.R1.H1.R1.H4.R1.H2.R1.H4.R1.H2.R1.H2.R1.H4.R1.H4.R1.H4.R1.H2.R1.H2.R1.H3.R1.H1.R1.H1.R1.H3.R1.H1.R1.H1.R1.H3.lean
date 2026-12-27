import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s18981 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 981901280086278228) (lf 1138821) (lf 1138821)) (node (lf 1515703) (lf 882782497342234636) (lf 1515703) (lf 1515703)) (node (lf 14967038151) (lf 7453367395972985421850) (lf 14967038151) (lf 14967038151)) (lf 114852675792889672658288700)) (node (node (lf 25840603766799) (lf 9371657641756916432920) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325103) (lf 141303753916452) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 1098989367538040882) (lf 6376054815) (lf 6376054815)) (lf 3195173)) (node (node (lf 50031738724379) (lf 7379508364282998194206) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964805) (lf 1157560359734657128) (lf 48933166964805) (lf 48933166964805)) (lf 8255266891) (lf 3539297)) (node (node (lf 15637815465) (lf 9372026952319524274228) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929432590) (lf 882783596853886990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727597867061) (lf 878300893853155356))) (node (node (node (lf 92918464454789) (lf 7822104113566684741648) (lf 92918464454789) (lf 92918464454789)) (node (lf 16711622839) (lf 1157555955648282638) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 1044942872669356068) (lf 14564368585) (lf 14564368585)) (lf 140204578889967)) (node (node (lf 113811198828687) (lf 9371864807339775852568) (lf 113811198828687) (lf 113811198828687)) (node (lf 96718788214909369626001440) (lf 108856349179937) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056863) (lf 909834882371895364) (lf 1056863) (lf 1056863)) (lf 3506477)) (node (node (lf 981886983952629915) (lf 8043735266125826129950) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 128107132035269) (lf 882780298319118344) (lf 128107132035269) (lf 128107132035269)) (lf 138554573144268) (lf 3441009)) (node (node (lf 1433647) (lf 9298239979323086733370) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 5503221780) (lf 5436465225) (lf 5436465225)) (lf 13798705064518622036022) (lf 927848736225869854))) (node (node (node (lf 13624254603) (lf 8043492064049366286352) (lf 13624254603) (lf 13624254603)) (node (lf 104466222637210) (lf 5503197204) (lf 104466222637210) (lf 104466222637210)) (node (lf 138003542139035) (lf 134148203626538) (lf 138003542139035) (lf 138003542139035)) (lf 2105585)) (node (node (lf 114908697043081) (lf 8043618171436002656284) (lf 114908697043081) (lf 114908697043081)) (node (lf 9445588753034933305504) (lf 1157552660737228868) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 1071967769371230282) (lf 2105565) (lf 2105565)) (lf 3342661)) (node (node (lf 8117414157133615939724) (lf 9371927866530652176424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8634004080183119200394) (lf 639588118403596300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407411798191) (lf 3244411)) (node (node (lf 3288702993) (lf 9371927887421373104206) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 134148203626516) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445145505848) (lf 927848737299611694))) (node (node (node (lf 112711552835723) (lf 8043483061248158040088) (lf 112711552835723) (lf 112711552835723)) (node (lf 16980091067) (lf 1157552657918656538) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 137447141425194) (lf 6241755165) (lf 6241755165)) (lf 3326223)) (node (node (lf 14429905049) (lf 9297915704756752678942) (lf 14429905049) (lf 14429905049)) (node (lf 954873085387358340) (lf 1157555959674814538) (lf 954873085387358340) (lf 954873085387358340)) (lf 66527500509225) (lf 3490125)) (node (node (lf 1319057) (lf 7600959373956556062766) (lf 1319057) (lf 1319057)) (node (lf 121509793849485) (lf 1071933684510507020) (lf 121509793849485) (lf 121509793849485)) (lf 16175145137) (lf 900827137522073616)) (node (node (lf 63225610018867) (lf 141296371138568) (lf 63225610018867) (lf 63225610018867)) (node (lf 102762974726248130400518164) (lf 127550328815636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 68727732068411) (lf 918841538850160698)))) (node (node (node (node (lf 9463472261) (lf 1135026965952036954) (lf 9463472261) (lf 9463472261)) (node (lf 16577454263) (lf 1157533965281181708) (lf 16577454263) (lf 16577454263)) (node (lf 1777753) (lf 891797394118197274) (lf 1777753) (lf 1777753)) (lf 139105067245789)) (node (node (lf 1215997190170869775) (lf 7600833261072361553944) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12819292319) (lf 3355787297) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 130849266352178) (lf 14967070935) (lf 14967070935)) (lf 3375401)) (node (node (lf 6107389979) (lf 8043600158137004769310) (lf 6107389979) (lf 6107389979)) (node (lf 57729796874309) (lf 1157562559563251828) (lf 57729796874309) (lf 57729796874309)) (lf 2056427) (lf 3260771)) (node (node (lf 1044936280432255112) (lf 9298059835337991585850) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 122609439695047) (lf 891790796242960398) (lf 122609439695047) (lf 122609439695047)) (lf 139104933028053) (lf 927848736091652124))) (node (node (node (lf 110512261111941) (lf 9297843639466133225488) (lf 110512261111941) (lf 110512261111941)) (node (lf 16711622809) (lf 2416189460) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 1126010965704917028) (lf 14564270233) (lf 14564270233)) (lf 140204310388927)) (node (node (lf 927837191354318991) (lf 6346391615862070296604) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564833) (lf 17247649842) (lf 1564833) (lf 1564833)) (node (lf 761889) (lf 1098986069003223108) (lf 761889) (lf 761889)) (lf 3350935)) (node (node (lf 51129237069845) (lf 9298140884738121613342) (lf 51129237069845) (lf 51129237069845)) (node (lf 7969930299079227113608) (lf 1044909887320375304) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 138554572898476) (lf 3539313)) (node (node (lf 61026049810447) (lf 9150512912042392404040) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965261) (lf 108856349114388) (lf 7583965261) (lf 7583965261)) (lf 136905775308983) (lf 878300894658461736))) (node (node (node (lf 909811796654784651) (lf 9371864802941729341456) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1548349) (lf 134148203487252) (lf 1548349) (lf 1548349)) (node (lf 1126021967399051466) (lf 1044942872669356074) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3449251)) (node (node (lf 221205) (lf 9371873816738053865500) (lf 221205) (lf 221205)) (node (lf 1613893) (lf 1157562556342026308) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 9224444004624952574026) (lf 1777825) (lf 1777825)) (lf 3293511)) (node (node (lf 10551960982613844549646) (lf 9371729710346070769708) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 44535388921925) (lf 76971317035020) (lf 44535388921925) (lf 44535388921925)) (lf 1080995317913600174) (lf 3441021)) (node (node (lf 7583703057) (lf 9372062995410194464846) (lf 7583703057) (lf 7583703057)) (node (lf 7718215763) (lf 909834881834975252) (lf 7718215763) (lf 7718215763)) (lf 136905775325369) (lf 900827139937992756))) (node (node (node (lf 95118293082253) (lf 6420178589958019465240) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992669) (lf 3355738145) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 1044942872669356082) (lf 16980353243) (lf 16980353243)) (lf 3490065)) (node (node (lf 14362787992) (lf 7600833264370896437278) (lf 14362787992) (lf 14362787992)) (node (lf 1468220762757857351) (lf 1157562556744679498) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136905372803273) (lf 3539285)) (node (node (lf 160532187676709) (lf 9371864819434403758126) (lf 160532187676709) (lf 160532187676709)) (node (lf 13758931085) (lf 891789697536802828) (lf 13758931085) (lf 13758931085)) (lf 7852679251) (lf 1135014318145765392)) (node (node (lf 1482805) (lf 1157536164036034568) (lf 1482805) (lf 1482805)) (node (lf 120960776315076) (lf 137447141425172) (lf 120960776315076) (lf 120960776315076)) (lf 69827243499579) (lf 918844288233209928)))) (node (node (node (node (lf 1122313) (lf 5829855753602429288464) (lf 1122313) (lf 1122313)) (node (lf 3825639465) (lf 1157555955514064908) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 5503270948) (lf 5973385289) (lf 5973385289)) (lf 16980549821)) (node (node (lf 87420906365067) (lf 7379481339386699038744) (lf 87420906365067) (lf 87420906365067)) (node (lf 17114325151) (lf 141300532297770) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 1071984262045827122) (lf 14967038159) (lf 14967038159)) (lf 3522857)) (node (node (lf 102814874558603) (lf 8043618172535514284062) (lf 102814874558603) (lf 102814874558603)) (node (lf 114912455614661) (lf 630578720125583368) (lf 114912455614661) (lf 114912455614661)) (lf 16846250187) (lf 3211625)) (node (node (lf 1342130966965370923) (lf 8043708259921224646714) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 122609439662223) (lf 1125977980355887118) (lf 122609439662223) (lf 122609439662223)) (lf 138555110105268) (lf 1135014318951071772))) (node (node (node (lf 110512261243017) (lf 6420178585559972954128) (lf 110512261243017) (lf 110512261243017)) (node (lf 67624193450027) (lf 10804936724) (lf 67624193450027) (lf 67624193450027)) (node (lf 67626341195851) (lf 135247849734180) (lf 67626341195851) (lf 67626341195851)) (lf 2105473)) (node (node (lf 82209907429036952849072140) (lf 7600770212876601507868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548449) (lf 141303753916466) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 909835981883523142) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473729)) (node (node (lf 85837127663781805736230924) (lf 8043618178033072422952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 50033081294923) (lf 882780299258789896) (lf 50033081294923) (lf 50033081294923)) (lf 62129856700463) (lf 3277175)) (node (node (lf 131403519221903) (lf 9371927884122838220872) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965201) (lf 135247849406484) (lf 7583965201) (lf 7583965201)) (lf 136356019486902) (lf 954870334661230632))) (node (node (node (lf 42334217805837) (lf 6198808653873847435288) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107771) (lf 88521021210650) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967331803290) (lf 1126008766681628714) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178761)) (node (node (lf 679963) (lf 9371927859933582409756) (lf 679963) (lf 679963)) (node (lf 178126521466949) (lf 1157555959406379078) (lf 178126521466949) (lf 178126521466949)) (node (lf 942187) (lf 1126027458379579474) (lf 942187) (lf 942187)) (lf 3539273)) (node (node (lf 1318945) (lf 9371873825534146887724) (lf 1318945) (lf 1318945)) (node (lf 12249052440094493458444) (lf 9224065668171392303116) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 62129856913489) (lf 3359103)) (node (node (lf 16174686383) (lf 9298276025712291807322) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 108857154650132) (lf 1744981) (lf 1744981)) (lf 9445854497302812360888) (lf 1135014320561684532))) (node (node (node (lf 112710479093893) (lf 7526983234382605828120) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564735) (lf 108856349065249) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 108857154650162) (lf 14832803997) (lf 14832803997)) (lf 3490073)) (node (node (lf 10330573028833030774792) (lf 9297933719155262193694) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 179226167328839) (lf 141303619682386) (lf 179226167328839) (lf 179226167328839)) (lf 136355549880520) (lf 3490139)) (node (node (lf 1491112) (lf 9298086850338686091310) (lf 1491112) (lf 1491112)) (node (lf 44535523139599) (lf 1098955282677645324) (lf 44535523139599) (lf 44535523139599)) (lf 7986896947) (lf 878296495538143256)) (node (node (lf 64324987297813) (lf 1071945231127920648) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716100) (lf 909811792090529818) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1144052860663447770) (lf 1135017070347386952)))) (node (node (node (node (lf 40134926082057) (lf 6641512492847125954576) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639513) (lf 1157532865903755278) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 137447141163044) (lf 8120901657) (lf 8120901657)) (lf 69826975227999)) (node (node (lf 113810124972175) (lf 6862999526919656341528) (lf 113810124972175) (lf 113810124972175)) (node (lf 499745) (lf 141303216980010) (lf 499745) (lf 499745)) (node (lf 14966972575) (lf 1108019656671526962) (lf 14966972575) (lf 14966972575)) (lf 3309867)) (node (node (lf 120409073901723) (lf 8043699237328807100446) (lf 120409073901723) (lf 120409073901723)) (node (lf 128107132035271) (lf 891787497707962376) (lf 128107132035271) (lf 128107132035271)) (lf 16980517069) (lf 3244399)) (node (node (lf 11068316686594672459788) (lf 8855419042361449857082) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8781587041621250719886) (lf 84665750994964) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023543) (lf 878297595452440606))) (node (node (node (lf 900812294652502148) (lf 7526983229984559317008) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 67623924949019) (lf 108860308766740) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072629275) (lf 111055640870954) (lf 67626072629275) (lf 67626072629275)) (lf 1056881)) (node (node (lf 97316511015053) (lf 9150296715071022415900) (lf 97316511015053) (lf 97316511015053)) (node (lf 2105529) (lf 1157533969039278148) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 1098987168514850886) (lf 2105567) (lf 2105567)) (lf 3178821)) (node (node (lf 121508719730829) (lf 9371864816135868874792) (lf 121508719730829) (lf 121508719730829)) (node (lf 1486246157188972619) (lf 1071931485487513608) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 132507192090831) (lf 3473785)) (node (node (lf 1071961176731410574) (lf 9372026965513663807564) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448465) (lf 111055640870932) (lf 14027448465) (lf 14027448465)) (lf 66528440393817) (lf 918841537910636588))) (node (node (node (lf 95117487743115) (lf 7379400274593406222360) (lf 95117487743115) (lf 95117487743115)) (node (lf 8389107741) (lf 1157533966220705818) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 127550328815658) (lf 6241820749) (lf 6241820749)) (lf 3293453)) (node (node (lf 29139004497941) (lf 7379454321087469649950) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111747289221) (lf 111056177938465) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1108019656671526994) (lf 1908841) (lf 1908841)) (lf 3293515)) (node (node (lf 270353) (lf 7600896323561772761134) (lf 270353) (lf 270353)) (node (lf 114912724082829) (lf 882782497342373900) (lf 114912724082829) (lf 114912724082829)) (lf 13577380161131920359472) (lf 3539327)) (node (node (lf 11879653521) (lf 9372081032898448162936) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158293) (lf 1107994367903711252) (lf 64327135158293) (lf 64327135158293)) (lf 2056315) (lf 981891933365026870))) (node (node (node (lf 7527046286980976582794) (lf 8043492068447412797464) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8523341879) (lf 141302814277668) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 1107994367903711282) (lf 6376087639) (lf 6376087639)) (lf 3359007)) (node (node (lf 2080612379) (lf 7600842271570151194654) (lf 2080612379) (lf 2080612379)) (node (lf 117661167575234) (lf 137447141425185) (lf 117661167575234) (lf 117661167575234)) (lf 1925227) (lf 3408225)) (node (node (lf 10920724719606218129416) (lf 9298239972726016966702) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 52232104534031) (lf 882783596853755918) (lf 52232104534031) (lf 52232104534031)) (lf 2007157) (lf 918841536568459288)) (node (node (lf 134153036562613) (lf 1157562552315494408) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804250415303) (lf 909811792090644506) (lf 135804250415303) (lf 135804250415303)) (lf 1144052309766652090) (lf 1135019269370642508))))) (node (node (node (node (node (lf 1597573) (lf 1135023667417153620) (lf 1597573) (lf 1597573)) (node (lf 16577405111) (lf 882794047046451212) (lf 16577405111) (lf 16577405111)) (node (lf 16577716439) (lf 882790194863439898) (lf 16577716439) (lf 16577716439)) (lf 14020102025499227422780)) (node (node (lf 43432789811215) (lf 6862945483724127797272) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325087) (lf 137447141048353) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 1107996566926999602) (lf 8523604047) (lf 8523604047)) (lf 3227941)) (node (node (lf 3959676955) (lf 7600869293167915466782) (lf 3959676955) (lf 3959676955)) (node (lf 57729259987013) (lf 1157562558757945448) (lf 57729259987013) (lf 57729259987013)) (lf 8255266859) (lf 3162467)) (node (node (lf 12416524425) (lf 9372080995515052818484) (lf 12416524425) (lf 12416524425)) (node (lf 114912858300615) (lf 78070828793870) (lf 114912858300615) (lf 114912858300615)) (lf 66528305913909) (lf 878304192388087836))) (node (node (node (lf 110510650499205) (lf 7895891089861657165840) (lf 110510650499205) (lf 110510650499205)) (node (lf 16711622837) (lf 1157562552718147598) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 1098986069003108388) (lf 16711885013) (lf 16711885013)) (lf 140204578889951)) (node (node (lf 783713206245908618) (lf 9371873814539030609944) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564861) (lf 111055640870945) (lf 1564861) (lf 1564861)) (node (lf 778273) (lf 9224281871739832057924) (lf 778273) (lf 778273)) (lf 3359023)) (node (node (lf 981886983818403978) (lf 8043744273325080887326) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 128107668906181) (lf 891787497708077064) (lf 128107668906181) (lf 128107668906181)) (lf 138554573144236) (lf 3457393)) (node (node (lf 61026184060971) (lf 9298276008120105762874) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965263) (lf 134148203511828) (lf 7583965263) (lf 7583965263)) (lf 13798732086116386258998) (lf 954870333990141982))) (node (node (node (lf 10403045515) (lf 9297870661063897497616) (lf 10403045515) (lf 10403045515)) (node (lf 137451705696443) (lf 10805198868) (lf 137451705696443) (lf 137451705696443)) (node (lf 122610245001371) (lf 135247849472042) (lf 122610245001371) (lf 122610245001371)) (lf 3252619)) (node (node (lf 7674638256168252850316) (lf 9371783744745506291740) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1614019) (lf 1157555959272161348) (lf 1614019) (lf 1614019)) (node (lf 1810593) (lf 1098989367538106442) (lf 1810593) (lf 1810593)) (lf 3162439)) (node (node (lf 990895282853224588) (lf 9372080988917983051816) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8634058123378647646346) (lf 693631310173995020) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140203773255855) (lf 3375485)) (node (node (lf 7583703085) (lf 9150666037728258162766) (lf 7583703085) (lf 7583703085)) (node (lf 14027399313) (lf 135247849472020) (lf 14027399313) (lf 14027399313)) (lf 113643749955257345633878072) (lf 981891932828155950))) (node (node (node (lf 86321394720901) (lf 8855139800492854706200) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685058221) (lf 1157555956453589018) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 891820483057057842) (lf 8389369885) (lf 8389369885)) (lf 3408145)) (node (node (lf 14429905055) (lf 6862963501421172195358) (lf 14429905055) (lf 14429905055)) (node (lf 954875284410613892) (lf 1098989367538040865) (lf 954875284410613892) (lf 954875284410613892)) (lf 1621361844068098088) (lf 3440975)) (node (node (lf 29140078370853) (lf 8855337970971087274030) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980237) (lf 1107962482066341900) (lf 13758980237) (lf 13758980237)) (lf 9445818464106941382832) (lf 927848735286345744)) (node (node (lf 7717953587) (lf 141296371318792) (lf 7717953587) (lf 7717953587)) (node (lf 134704738771141) (lf 130849266352148) (lf 134704738771141) (lf 134704738771141)) (lf 68727731871803) (lf 954870335869190202)))) (node (node (node (node (lf 13221568645) (lf 1144034165206794330) (lf 13221568645) (lf 13221568645)) (node (lf 2023607) (lf 1157536164304470028) (lf 2023607) (lf 2023607)) (node (lf 5973401685) (lf 9224263834251578359834) (lf 5973401685) (lf 5973401685)) (lf 139105067245757)) (node (node (lf 1216014782356914191) (lf 7895981166252251250712) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 17114325175) (lf 10804936746) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 134148203888690) (lf 14967070927) (lf 14967070927)) (lf 3408169)) (node (node (lf 87421711769739) (lf 7379535385880762466334) (lf 87421711769739) (lf 87421711769739)) (node (lf 57729259970569) (lf 1126035157578367094) (lf 57729259970569) (lf 57729259970569)) (lf 1925323) (lf 3309923)) (node (node (lf 32438747504683) (lf 9371846811632964010042) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717255) (lf 909805195020877838) (lf 131405532717255) (lf 131405532717255)) (lf 139104933028021) (lf 954870333855924252))) (node (node (node (lf 92919001391241) (lf 5829873768000938803216) (lf 92919001391241) (lf 92919001391241)) (node (lf 1531963) (lf 17247272980) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 127550328815652) (lf 16711884953) (lf 16711884953)) (lf 9445881521099733975230)) (node (node (lf 927837191354310794) (lf 6420178592157042720796) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 2105535) (lf 141302814277682) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 1107993268392181828) (lf 729169) (lf 729169)) (lf 3375425)) (node (node (lf 51129237069837) (lf 9371927861033094037534) (lf 51129237069837) (lf 51129237069837)) (node (lf 8560262142083443769480) (lf 1071931485487251464) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1957999) (lf 3178869)) (node (node (lf 11142328850567662002190) (lf 9298086864632337252424) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436448785) (lf 5503270932) (lf 5436448785) (lf 5436448785)) (lf 140204310192311) (lf 878304193193394216))) (node (node (node (lf 1155085) (lf 9371873810140984098832) (lf 1155085) (lf 1155085)) (node (lf 4094124085) (lf 141303619682324) (lf 4094124085) (lf 4094124085)) (node (lf 999920078253801626) (lf 1098986069003108394) (lf 999920078253801626) (lf 999920078253801626)) (lf 3482023)) (node (node (lf 417813) (lf 8855419025868775440412) (lf 417813) (lf 417813)) (node (lf 46734412161093) (lf 909835981346619425) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 1071984262045827154) (lf 2105553) (lf 2105553)) (lf 3342663)) (node (node (lf 10671579279) (lf 8043618180232095678508) (lf 10671579279) (lf 10671579279)) (node (lf 51132458688581) (lf 1125976880844013580) (lf 51132458688581) (lf 51132458688581)) (lf 1144046262788145326) (lf 3473789)) (node (node (lf 11879702701) (lf 9372081009808703979598) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 107757643005972) (lf 6107619411) (lf 6107619411)) (lf 136905641238745) (lf 918841538447507508))) (node (node (node (lf 112710479126669) (lf 6641539518842936737816) (lf 112710479126669) (lf 112710479126669)) (node (lf 16980091053) (lf 8657453092) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 1071964470836232242) (lf 14832853149) (lf 14832853149)) (lf 3408153)) (node (node (lf 14362787998) (lf 7822194193255813709854) (lf 14362787998) (lf 14362787998)) (node (lf 1468220762757857351) (lf 141302814277714) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136905372803241) (lf 3359063)) (node (node (lf 12282355881) (lf 8043708253324154880046) (lf 12282355881) (lf 12282355881)) (node (lf 14832738445) (lf 909804096046317580) (lf 14832738445) (lf 14832738445)) (lf 7852679219) (lf 1144021517400522768)) (node (node (lf 29140480991253) (lf 74772293885960) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155184308437) (lf 1099005860212703252) (lf 134155184308437) (lf 134155184308437)) (lf 67627683373115) (lf 954873085252239432)))) (node (node (node (node (lf 22541666230281) (lf 6198790635077291409424) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825639449) (lf 1157562552583929868) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 107756703334436) (lf 5973385241) (lf 5973385241)) (lf 9445872513900345000124)) (node (node (lf 96216999387275) (lf 7527055291976643887128) (lf 96216999387275) (lf 96216999387275)) (node (lf 516153) (lf 141300800765994) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 1099009158747635762) (lf 17114587351) (lf 17114587351)) (lf 3162411)) (node (node (lf 120407060603019) (lf 9297996769550045495326) (lf 120407060603019) (lf 120407060603019)) (node (lf 119310502125765) (lf 74770146295816) (lf 119310502125765) (lf 119310502125765)) (lf 16980517099) (lf 3309929)) (node (node (lf 1417261) (lf 8855364999165921312826) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 1071934784022396942) (lf 131405532684431) (lf 131405532684431)) (lf 1135043461982617780) (lf 1144021518205829148))) (node (node (node (lf 756688309946753156) (lf 6641539514444890226704) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 67624193450011) (lf 17247387668) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072694859) (lf 137447141425188) (lf 67626072694859) (lf 67626072694859)) (lf 1056895)) (node (node (lf 82209907429036952849072136) (lf 7895918118056491204636) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105533) (lf 141304022384690) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 9224281872839343685702) (lf 1827037) (lf 1827037)) (lf 3506497)) (node (node (lf 103914386186381) (lf 9297996775047603634216) (lf 103914386186381) (lf 103914386186381)) (node (lf 58829174317131) (lf 891787498513547272) (lf 58829174317131) (lf 58829174317131)) (lf 69826438094895) (lf 3408249)) (node (node (lf 12819226767) (lf 9372081006510169096264) (lf 12819226767) (lf 12819226767)) (node (lf 14027448525) (lf 137447141097492) (lf 14027448525) (lf 14027448525)) (lf 139654554370230) (lf 981891932425502760))) (node (node (node (lf 1206988891270283277) (lf 6346382606463792283672) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4094074925) (lf 141297579343898) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 111056177938474) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 679987) (lf 9372080982320913285148) (lf 679987) (lf 679987)) (node (lf 117111747322053) (lf 1157559257941311558) (lf 117111747322053) (lf 117111747322053)) (node (lf 23757471850) (lf 1099009158747635794) (lf 23757471850) (lf 23757471850)) (lf 3162443)) (node (node (lf 270367) (lf 9372080991117006307372) (lf 270367) (lf 270367)) (node (lf 12249052440094493409292) (lf 76971317166092) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 62129856913457) (lf 3383707)) (node (node (lf 11879686313) (lf 9372063002007264231514) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369477) (lf 1044943972181000212) (lf 48933972369477) (lf 48933972369477)) (lf 9445854497302812229816) (lf 1144021519816441908))) (node (node (node (lf 6346382602072256233604) (lf 7600770210677578252312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228341815) (lf 141300532297764) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1044943972181000242) (lf 14832738461) (lf 14832738461)) (lf 3522841)) (node (node (lf 84628054252200188107194376) (lf 6641611579735509680158) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 118211393167559) (lf 135247849734177) (lf 118211393167559) (lf 118211393167559)) (lf 136355549880488) (lf 3539291)) (node (node (lf 1491118) (lf 9371873826633658515502) (lf 1491118) (lf 1491118)) (node (lf 61028197556295) (lf 1107962482066604044) (lf 61028197556295) (lf 61028197556295)) (lf 8255332435) (lf 878297595049787416)) (node (node (lf 93091568025198314593337380) (lf 1157559253780561928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 84667898560538) (lf 1761367) (lf 1761367)) (lf 1144052860663447738) (lf 1144024269602144328)))) (node (node (node (node (lf 1188989886728896521) (lf 6862873421732043227152) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12416639157) (lf 1157533965415399438) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 891820483057057828) (lf 14564384981) (lf 14564384981)) (lf 115457138711704186634616894)) (node (node (lf 113811198713999) (lf 7379535382582227583000) (lf 113811198713999) (lf 113811198713999)) (node (lf 466977) (lf 141303619682346) (lf 466977) (lf 466977)) (node (lf 17114587295) (lf 1126034055449444402) (lf 17114587295) (lf 17114587295)) (lf 3326251)) (node (node (lf 120409073868939) (lf 8043708244528061857822) (lf 120409073868939) (lf 120409073868939)) (node (lf 128107668906183) (lf 1044909887320260616) (lf 128107668906183) (lf 128107668906183)) (lf 16980517037) (lf 3285391)) (node (node (lf 11879686285) (lf 9150566947541339553850) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125297806) (lf 84667898478612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826975260759) (lf 878304192522305566))) (node (node (node (lf 900812294652559497) (lf 7600770206279531741200) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 67623924883483) (lf 141300532297748) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825608357357961290) (lf 5503336490) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105599)) (node (node (lf 97316511015049) (lf 9371657643955939688476) (lf 97316511015049) (lf 97316511015049)) (node (lf 1450145) (lf 1157536168062566468) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 1126008766681727046) (lf 1826977) (lf 1826977)) (lf 3195205)) (node (node (lf 846764701413228684) (lf 8855364989270316662824) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 120410416455883) (lf 1098953083654389768) (lf 120410416455883) (lf 120410416455883)) (lf 140203907735759) (lf 3506553)) (node (node (lf 3288719405) (lf 9372062994310682837068) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 5503336468) (lf 14027432137) (lf 14027432137)) (lf 66528440393785) (lf 954870334929666092))) (node (node (node (lf 112709673787531) (lf 7526974227183351070744) (lf 112709673787531) (lf 112709673787531)) (node (lf 12685107381) (lf 909811792090505242) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 130849266352170) (lf 8389369941) (lf 8389369941)) (lf 3211535)) (node (node (lf 46731190542357) (lf 7600815249972386922526) (lf 46731190542357) (lf 46731190542357)) (node (lf 954875284611965122) (lf 141300800831562) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66528037642313) (lf 1126034055449444434) (lf 66528037642313) (lf 66528037642313)) (lf 3342667)) (node (node (lf 1319071) (lf 8043618181331607306286) (lf 1319071) (lf 1319071)) (node (lf 13758980293) (lf 891789696731332620) (lf 13758980293) (lf 13758980293)) (lf 16175194345) (lf 878285499884830736)) (node (node (lf 16174686377) (lf 88520082333708) (lf 16174686377) (lf 16174686377)) (node (lf 64327403610181) (lf 1126008766681628692) (lf 64327403610181) (lf 64327403610181)) (lf 69827377979507) (lf 1135014320695902262))) (node (node (node (lf 7527046286980775231620) (lf 8855148807692109463576) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8523341871) (lf 141303216980004) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 111056177938482) (lf 6376087583) (lf 6376087583)) (lf 3408159)) (node (node (lf 32437673631771) (lf 7822203200455068467230) (lf 32437673631771) (lf 32437673631771)) (node (lf 117661570228418) (lf 141304022384722) (lf 117661570228418) (lf 117661570228418)) (lf 8255299691) (lf 3440993)) (node (node (lf 10920940896786848227336) (lf 9372062977818008420398) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 61028197556239) (lf 78070828662798) (lf 61028197556239) (lf 61028197556239)) (lf 66528306159669) (lf 954870333587488792)) (node (node (lf 134153036562613) (lf 141296639574028) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384967) (lf 84667898675226) (lf 14564384967) (lf 14564384967)) (lf 68727732084829) (lf 954876383787122766))))) (node (node (node (node (node (lf 1597579) (lf 981902379597906006) (lf 1597579) (lf 1597579)) (node (lf 1564855) (lf 1157532865769537548) (lf 1564855) (lf 1564855)) (node (lf 16577650887) (lf 9224254827052323602458) (lf 16577650887) (lf 16577650887)) (lf 14020102025498824769596)) (node (node (lf 43433863553039) (lf 7379472332187444281368) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325179) (lf 137449758998564) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 1126010965704917042) (lf 6375989279) (lf 6375989279)) (lf 3309861)) (node (node (lf 6107160603) (lf 7896017198347805163550) (lf 6107160603) (lf 6107160603)) (node (lf 40136939708425) (lf 1157559260625666158) (lf 40136939708425) (lf 40136939708425)) (lf 7181262891) (lf 3195235)) (node (node (lf 15637881001) (lf 7600959378354602573878) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967751) (lf 78068681359374) (lf 131405666967751) (lf 131405666967751)) (lf 68727329169461) (lf 900827138327379996))) (node (node (node (lf 92919001325701) (lf 8043465042451602014224) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416524441) (lf 88521021014036) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 108857154650148) (lf 14564368537) (lf 14564368537)) (lf 140204578824383)) (node (node (lf 927828394321764490) (lf 9372080980121890029592) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1564857) (lf 141300800766002) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 1044942872669470788) (lf 761945) (lf 761945)) (lf 3424565)) (node (node (lf 981886983952621706) (lf 8855419026968287068190) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 128106595131529) (lf 909801896485994504) (lf 128106595131529) (lf 128106595131529)) (lf 131957100478636) (lf 3482023)) (node (node (lf 34637770743823) (lf 9372062984415078187066) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465169) (lf 3355787284) (lf 5436465169) (lf 5436465169)) (lf 140204444672215) (lf 981891931754414110))) (node (node (node (lf 13624270987) (lf 7600842263873569800208) (lf 13624270987) (lf 13624270987)) (node (lf 1126004373065261210) (lf 141302814277652) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003676356763) (lf 137447141163050) (lf 138003676356763) (lf 138003676356763)) (lf 3318163)) (node (node (lf 7674638256168252850312) (lf 8043699236229295472668) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1630403) (lf 1098986069003108385) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 1107996566927065162) (lf 1777873) (lf 1777873)) (lf 3211591)) (node (node (lf 1302559) (lf 7600842279266732589100) (lf 1302559) (lf 1302559)) (node (lf 8634058124478159274122) (lf 76969169551372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1144046262788374734) (lf 3391869)) (node (node (lf 3288670225) (lf 9298239990318203011150) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 137447141163028) (lf 16174948497) (lf 16174948497)) (lf 136905775554793) (lf 1135014320159031342))) (node (node (node (lf 95117487743109) (lf 6198817661073102192664) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685058205) (lf 1157562553523453978) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 909834881834975282) (lf 14832853205) (lf 14832853205)) (lf 3440913)) (node (node (lf 12215107736) (lf 7379472335485979164702) (lf 12215107736) (lf 12215107736)) (node (lf 1630279) (lf 1157559258209747018) (lf 1630279) (lf 1630279)) (lf 1621357445551554600) (lf 3457359)) (node (node (lf 160531650773029) (lf 9371846805035894243374) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027432077) (lf 1125976880844259340) (lf 14027432077) (lf 14027432077)) (lf 7986913395) (lf 963877532305375248)) (node (node (lf 63225878470707) (lf 1157532865501102088) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206597) (lf 134148203888660) (lf 134705007206597) (lf 134705007206597)) (lf 69827243696219) (lf 981891933633462330)))) (node (node (node (node (lf 13221601413) (lf 1144052856904466556) (lf 13221601413) (lf 13221601413)) (node (lf 3825655861) (lf 1044912086343491596) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 8560199061995336056858) (lf 5973401673) (lf 5973401673)) (lf 16980598973)) (node (node (lf 1216014783430656015) (lf 8043555118842196099096) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12819226783) (lf 17247387690) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 135247849734194) (lf 17114587355) (lf 17114587355)) (lf 3424553)) (node (node (lf 102815008792731) (lf 7527109338470707314718) (lf 102815008792731) (lf 102815008792731)) (node (lf 99135754527527676485877768) (lf 1157562559697469558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846282987) (lf 3342691)) (node (node (lf 1342130966160048171) (lf 8043699252721969889338) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 113813078204559) (lf 78070828908558) (lf 113813078204559) (lf 113813078204559)) (lf 136905641074869) (lf 963877533110681628))) (node (node (node (lf 110511187435657) (lf 6198817656675055681552) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638576115755) (lf 2818842644) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 130849266352164) (lf 1794139) (lf 1794139)) (lf 9445881521099197104318)) (node (node (lf 1187857) (lf 6862900449926877265948) (lf 1187857) (lf 1187857)) (node (lf 1548473) (lf 141303216980018) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 1126007667170099268) (lf 729121) (lf 729121)) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 9372080983420424912926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8560262142083443753096) (lf 1098953083654127624) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826572574799) (lf 3211639)) (node (node (lf 11879702671) (lf 9371873840927309676616) (lf 11879702671) (lf 11879702671)) (node (lf 7583965257) (lf 130849266024468) (lf 7583965257) (lf 7583965257)) (lf 139654621749462) (lf 900827139132686376))) (node (node (node (lf 24740957921293) (lf 9372080975723843518480) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124077) (lf 84664811528218) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 909835981346619434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3514795)) (node (node (lf 679957) (lf 9150566931048665137180) (lf 679957) (lf 679957)) (node (lf 178125984563269) (lf 1157536168196784198) (lf 178125984563269) (lf 178125984563269)) (node (lf 1712289) (lf 1099005860212703314) (lf 1712289) (lf 1712289)) (lf 3424585)) (node (node (lf 122606218076303) (lf 8855364991469339918380) (lf 122606218076303) (lf 122606218076303)) (node (lf 42336231399437) (lf 693631311247785996) (lf 42336231399437) (lf 42336231399437)) (lf 1144045712696787118) (lf 3506557)) (node (node (lf 11879702697) (lf 9372081013107238862932) (lf 11879702697) (lf 11879702697)) (node (lf 7718232147) (lf 1098986069003108372) (lf 7718232147) (lf 7718232147)) (lf 136905641238713) (lf 954870335466537012))) (node (node (node (lf 112711552868493) (lf 6862900447727854010392) (lf 112711552868493) (lf 112711552868493)) (node (lf 16980091037) (lf 107756703219745) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1107993268392067122) (lf 14832804045) (lf 14832804045)) (lf 3424537)) (node (node (lf 1253401) (lf 7895981169550786134046) (lf 1253401) (lf 1253401)) (node (lf 179225630408775) (lf 141303216980050) (lf 179225630408775) (lf 179225630408775)) (lf 132506789159081) (lf 3359067)) (node (node (lf 12215238824) (lf 8855364992568851546158) (lf 12215238824) (lf 12215238824)) (node (lf 8117504253868195217548) (lf 1044912086343893004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8255365235) (lf 878287699444989976)) (node (node (lf 64324987412517) (lf 74775448403976) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154915848388) (lf 84665214205978) (lf 134154915848388) (lf 134154915848388)) (lf 114248139087094465260372026) (lf 963880284506996808)))) (node (node (node (node (lf 40133852274697) (lf 6346364587667236257808) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825541145) (lf 141296773791758) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 111055640870948) (lf 8120901705) (lf 8120901705)) (lf 2089087)) (node (node (lf 113809185431691) (lf 7600842268271616311320) (lf 113809185431691) (lf 113809185431691)) (node (lf 516129) (lf 17247649834) (lf 516129) (lf 516129)) (node (lf 14967038111) (lf 1108016358136594482) (lf 14967038111) (lf 14967038111)) (lf 3195179)) (node (node (lf 102815008776331) (lf 9371783745845017919518) (lf 102815008776331) (lf 102815008776331)) (node (lf 128106595147973) (lf 74772293779464) (lf 128106595147973) (lf 128106595147973)) (lf 16175161517) (lf 3342697)) (node (node (lf 24741897609229) (lf 9298086856935755857978) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 1098956382189273102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136355885252788) (lf 878294296917508126))) (node (node (node (lf 900803498022609028) (lf 6862900443329807499280) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32439015923739) (lf 107756703195156) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 107756703334442) (lf 50033349713947) (lf 50033349713947)) (lf 1056893)) (node (node (lf 82209907429036952849055752) (lf 8043492070646436053020) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515697) (lf 891820483057057825) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 1044943972181098566) (lf 1827033) (lf 1827033)) (lf 3522881)) (node (node (lf 121506572230797) (lf 9371783751342576058408) (lf 121506572230797) (lf 121506572230797)) (node (lf 1486246156383649867) (lf 909801897023062024) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 13503521126143666798638) (lf 3424633)) (node (node (lf 16040583343) (lf 9371873843126332932172) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 107756703334420) (lf 14027448521) (lf 14027448521)) (lf 2039929) (lf 878304193461829676))) (node (node (node (lf 1207006484530069517) (lf 6420169582758764707864) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8389107765) (lf 882790193923629082) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 1071967769371164714) (lf 6241869901) (lf 6241869901)) (lf 3293449)) (node (node (lf 5704458261) (lf 6420223629252828135454) (lf 5704458261) (lf 5704458261)) (node (lf 112713432342661) (lf 1157560357452955718) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1108016358136594514) (lf 1925315) (lf 1925315)) (lf 3195211)) (node (node (lf 270365) (lf 7822230230848925761582) (lf 270365) (lf 270365)) (node (lf 114912724082885) (lf 76969169731596) (lf 114912724082885) (lf 114912724082885)) (lf 13577380161132323012656) (lf 3441023)) (node (node (lf 11879686289) (lf 9372063014101892137072) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 1071965570347876372) (lf 64327135158341) (lf 64327135158341)) (lf 9445854497302006923448) (lf 900827140072210486))) (node (node (node (lf 7526974222789667537028) (lf 7822131139562495524888) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228341807) (lf 141300800765988) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 1071965570347876402) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 972878685320454280) (lf 7379481342685233922078) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 963883583378350274) (lf 135248588226642) (lf 963883583378350274) (lf 963883583378350274)) (lf 131957033337000) (lf 3318163)) (node (node (lf 1384489) (lf 9150539919346505515054) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 1125976880844521484) (lf 43435743043599) (lf 43435743043599)) (lf 8255332403) (lf 878304192119652376)) (node (node (lf 93091568025198314593337364) (lf 1107974028146950152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 1125984577425539098) (lf 65426781003847) (lf 65426781003847)) (lf 1144052860663316666) (lf 954875284275494988)))) (node (node (node (node (lf 1188989886728962057) (lf 7526956208386795044880) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416639145) (lf 1157536164438687758) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 909834881834975268) (lf 14564384969) (lf 14564384969)) (lf 115457138711704186097745982)) (node (node (lf 96217938911371) (lf 7600896311467144855576) (lf 96217938911371) (lf 96217938911371)) (node (lf 1056825) (lf 141303753916458) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 1126035154961088562) (lf 778333) (lf 778333)) (lf 3391789)) (node (node (lf 837756402579759242) (lf 8855364983772758523934) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 119310502125705) (lf 74770146476040) (lf 119310502125705) (lf 119310502125705)) (lf 16174915757) (lf 3309935)) (node (node (lf 12684992653) (lf 9298140900131284402234) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125265038) (lf 3355738132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13798732086666477846614) (lf 900827138461597726))) (node (node (node (lf 9597722763) (lf 7822131135164449013776) (lf 9597722763) (lf 9597722763)) (node (lf 138001394393243) (lf 111055640731668) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357961242) (lf 127550328553514) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105597)) (node (node (lf 114908697059465) (lf 8043537106642709839900) (lf 114908697059465) (lf 114908697059465)) (node (lf 2105521) (lf 107757643005985) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 9224480031222948347974) (lf 1810649) (lf 1810649)) (lf 3227973)) (node (node (lf 990879889489084556) (lf 9150512894450206359592) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8634058124478226456770) (lf 1125974681821265928) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 140203907735727) (lf 3187075)) (node (node (lf 3288719401) (lf 9372081008709192351820) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 127550328553492) (lf 16174948557) (lf 16174948557)) (lf 66528306077785) (lf 981891932693938220))) (node (node (node (lf 95118293049483) (lf 7600761203478323494936) (lf 95118293049483) (lf 95118293049483)) (node (lf 12685107373) (lf 1157536165243994138) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 134148203888682) (lf 6241820701) (lf 6241820701)) (lf 3244303)) (node (node (lf 46732801155093) (lf 7895963155152276619294) (lf 46732801155093) (lf 46732801155093)) (node (lf 7822338331541218279556) (lf 1157552661139882058) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642281) (lf 1126035154961088594) (lf 66528037642281) (lf 66528037642281)) (lf 3391821)) (node (node (lf 1319069) (lf 8855274920576303972398) (lf 1319069) (lf 1319069)) (node (lf 112713566560397) (lf 909804095509250060) (lf 112713566560397) (lf 112713566560397)) (lf 16175194321) (lf 878288798419763216)) (node (node (lf 16174686353) (lf 141302814277665) (lf 16174686353) (lf 16174686353)) (node (lf 64327135043605) (lf 111056177938452) (lf 64327135043605) (lf 64327135043605)) (lf 69827377979483) (lf 1144021519950659638))) (node (node (node (lf 7527046286980976582788) (lf 9150296712871999160344) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8523341855) (lf 134148203511841) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 1044946171204288562) (lf 6376054863) (lf 6376054863)) (lf 3522847)) (node (node (lf 50029859676187) (lf 8043564129339985739806) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646665) (lf 1157555961688080488) (lf 1646665) (lf 1646665)) (lf 7449960523) (lf 3490145)) (node (node (lf 89464347826477860678565896) (lf 9372080992216517935150) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61028197523471) (lf 1044913185855012878) (lf 61028197523471) (lf 61028197523471)) (lf 64329148440629) (lf 1135014318682636312)) (node (node (lf 1499191) (lf 693631310643806220) (lf 1499191) (lf 1499191)) (node (lf 16577667287) (lf 1071941381091901466) (lf 16577667287) (lf 16577667287)) (lf 68727732084797) (lf 981897981551394894))))) (node (node (node (node (node (lf 13020250244) (lf 1135024766928781398) (lf 13020250244) (lf 13020250244)) (node (lf 16577454263) (lf 891789696731193356) (lf 16577454263) (lf 16577454263)) (node (lf 1108007568621101254) (lf 7453376403172240179226) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 16980599029)) (node (node (lf 43433863667727) (lf 7527046284777389129752) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292335) (lf 141304022384676) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 127550328815666) (lf 8523603999) (lf 8523603999)) (lf 3326245)) (node (node (lf 50031738740763) (lf 8043591150937750011934) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259986953) (lf 1157562559160598638) (lf 57729259986953) (lf 57729259986953)) (lf 1958123) (lf 3228003)) (node (node (lf 15637749897) (lf 8043681238323460374586) (lf 15637749897) (lf 15637749897)) (node (lf 114912858267791) (lf 78070828843022) (lf 114912858267791) (lf 114912858267791)) (lf 13724918087124272185396) (lf 918841536836894748))) (node (node (node (lf 110511187370117) (lf 8855121781696298680336) (lf 110511187370117) (lf 110511187370117)) (node (lf 16711622825) (lf 141297579147284) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 111056177938468) (lf 16711885001) (lf 16711885001)) (lf 140204310388959)) (node (node (lf 927837190414786698) (lf 6198817663272125448220) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1564849) (lf 10805198898) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 1071964470836346948) (lf 761937) (lf 761937)) (lf 3522871)) (node (node (lf 15944730714125) (lf 9150566932148176764958) (lf 15944730714125) (lf 15944730714125)) (node (lf 8560262142083443769540) (lf 74772294025224) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 138554170245292) (lf 3506545)) (node (node (lf 61027123585067) (lf 8855365006862502707272) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436448841) (lf 107756703268884) (lf 5436448841) (lf 5436448841)) (lf 140204444672183) (lf 1135014319085289502))) (node (node (node (lf 13624369291) (lf 8043681215233716191248) (lf 13624369291) (lf 13624369291)) (node (lf 1126004373065261210) (lf 141303216979988) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407790235) (lf 107757643005994) (lf 138003407790235) (lf 138003407790235)) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 9371864809538799108124) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1663171) (lf 1157559257807093828) (lf 1663171) (lf 1663171)) (node (lf 2105561) (lf 1126010965704982602) (lf 2105561) (lf 2105561)) (lf 3227975)) (node (node (lf 10551960982613844549658) (lf 8855220876281263800364) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1679437) (lf 909804095509004300) (lf 1679437) (lf 1679437)) (lf 1144046262788374702) (lf 3416479)) (node (node (lf 7583703081) (lf 9298276019115222040654) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 891820483057057812) (lf 50033618231379) (lf 50033618231379)) (lf 136905775554777) (lf 878304193998700596))) (node (node (node (lf 112709673787525) (lf 6346391613663047041048) (lf 112709673787525) (lf 112709673787525)) (node (lf 16980091061) (lf 17247322148) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 107757643006002) (lf 14832853197) (lf 14832853197)) (lf 3457297)) (node (node (lf 14362591384) (lf 7527046288075924013086) (lf 14362591384) (lf 14362591384)) (node (lf 47834058006599) (lf 1157560357721391178) (lf 47834058006599) (lf 47834058006599)) (lf 1621361843598065704) (lf 3391829)) (node (node (lf 160532187643941) (lf 8855355985369596788782) (lf 160532187643941) (lf 160532187643941)) (node (lf 14832738501) (lf 882782498282045452) (lf 14832738501) (lf 14832738501)) (lf 8255348851) (lf 981891930814890000)) (node (node (lf 7718002739) (lf 1157533965012746248) (lf 7718002739) (lf 7718002739)) (node (lf 1098999269854716100) (lf 135247849734164) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 69827243696187) (lf 1135014320964337722)))) (node (node (node (node (lf 107761535877253) (lf 5756068777307456864272) (lf 107761535877253) (lf 107761535877253)) (node (lf 3825655833) (lf 1157552656979132428) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 1071941381092163610) (lf 5973401625) (lf 5973401625)) (lf 16980549853)) (node (node (lf 1216014783430770703) (lf 6862972505321892069400) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 17114325167) (lf 141300398063658) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 137447141425202) (lf 14967070879) (lf 14967070879)) (lf 3506473)) (node (node (lf 120407194837147) (lf 7822257243650597011486) (lf 120407194837147) (lf 120407194837147)) (node (lf 99135754527527676485861384) (lf 630578717978099720) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040943819) (lf 3178857)) (node (node (lf 1342130966965354539) (lf 9371864826031473524794) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 131406606491847) (lf 1071934784022134798) (lf 131406606491847) (lf 131406606491847)) (lf 138555110105300) (lf 981891931620196380))) (node (node (node (lf 110512261177481) (lf 6346391609265000529936) (lf 110512261177481) (lf 110512261177481)) (node (lf 34638576050203) (lf 17247322132) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 134148203888676) (lf 52232909905995) (lf 52232909905995)) (lf 9445881518900173848766)) (node (node (lf 9346855575561) (lf 7379409283991684235292) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548465) (lf 141303619682354) (lf 1548465) (lf 1548465)) (node (lf 663585) (lf 9224416979728653418564) (lf 663585) (lf 663585)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 7600842277067709333544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 1107960283043086344) (lf 1663051) (lf 1663051)) (lf 69826572574767) (lf 3252619)) (node (node (lf 16040468655) (lf 9298140907827865796680) (lf 16040468655) (lf 16040468655)) (node (lf 5436416017) (lf 134148203560980) (lf 5436416017) (lf 5436416017)) (lf 139654621749430) (lf 918841537642201128))) (node (node (node (lf 42333143965709) (lf 5829873772398985314328) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124061) (lf 141297579278362) (lf 4094124061) (lf 4094124061)) (node (lf 1126020867820175514) (lf 108857154650154) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3547567)) (node (node (lf 417819) (lf 9298140883638609985564) (lf 417819) (lf 417819)) (node (lf 178126521434181) (lf 1157552660871446598) (lf 178126521434181) (lf 178126521434181)) (node (lf 9445732885817342951584) (lf 1108013059601662034) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490121)) (node (node (lf 8191210140627843104910) (lf 9298086849239174463532) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12249052440094493458500) (lf 693631311784656908) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1974385) (lf 3539325)) (node (node (lf 11879702673) (lf 9298239996915272777818) (lf 11879702673) (lf 11879702673)) (node (lf 7718264915) (lf 909835981346619412) (lf 7718264915) (lf 7718264915)) (lf 136905641107641) (lf 981891933230809140))) (node (node (node (lf 95118293049477) (lf 7379409281792660979736) (lf 95118293049477) (lf 95118293049477)) (node (lf 9298010295745849426076) (lf 141300398063652) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353237) (lf 909835981346619442) (lf 16980353237) (lf 16980353237)) (lf 3473689)) (node (node (lf 10330573028833030774804) (lf 8043555122140730982430) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 179226167279687) (lf 134148203888673) (lf 179226167279687) (lf 179226167279687)) (lf 136904835670185) (lf 3391835)) (node (node (lf 1425576) (lf 9150512897748741242926) (lf 1425576) (lf 1425576)) (node (lf 1695823) (lf 1071933684510769164) (lf 1695823) (lf 1695823)) (lf 7986896979) (lf 878288798956634136)) (node (node (lf 64324987412501) (lf 1157552656710696968) (lf 64324987412501) (lf 64324987412501)) (node (lf 134155184283844) (lf 84665751076890) (lf 134155184283844) (lf 134155184283844)) (lf 140204713140443) (lf 981894683016511560)))) (node (node (node (node (lf 40134926016521) (lf 6420151563962208682000) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639529) (lf 882794047180668942) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 5503336484) (lf 5973286937) (lf 5973286937)) (lf 69827243729007)) (node (node (lf 96217938927759) (lf 7822203197156533583896) (lf 96217938927759) (lf 96217938927759)) (node (lf 1056831) (lf 141302814277674) (lf 1056831) (lf 1056831)) (node (lf 17114587343) (lf 1126030756914511922) (lf 17114587343) (lf 17114587343)) (lf 3244331)) (node (node (lf 120407194820747) (lf 8043681222930297585694) (lf 120407194820747) (lf 120407194820747)) (node (lf 110514274869385) (lf 882780298319003656) (lf 110514274869385) (lf 110514274869385)) (lf 15772262573) (lf 3211631)) (node (node (lf 11068316686594672508940) (lf 9371873833230728282170) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8191291231262545068174) (lf 1125977980356149262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 138554908508340) (lf 878296495940796446))) (node (node (node (lf 900812294115631236) (lf 7379409277394614468624) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 67623924949035) (lf 108856349040660) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072694811) (lf 108856349179946) (lf 67626072694811) (lf 67626072694811)) (lf 1056889)) (node (node (lf 79724190736521) (lf 8855148809891132719132) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515681) (lf 891820487016497220) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 1071965570347974726) (lf 1827025) (lf 1827025)) (lf 3547567)) (node (node (lf 121508719730843) (lf 7600959370658021179432) (lf 121508719730843) (lf 121508719730843)) (node (lf 1486246157188956235) (lf 1044909887320637448) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 13503584176538449985582) (lf 3449251)) (node (node (lf 16040452239) (lf 9371927886321861476428) (lf 16040452239) (lf 16040452239)) (node (lf 16174948559) (lf 108856349179924) (lf 16174948559) (lf 16174948559)) (lf 66528440393833) (lf 900827139401121836))) (node (node (node (lf 86321394720907) (lf 6862891440528599253016) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094009373) (lf 891797393312587802) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 1126010965704917034) (lf 6241869853) (lf 6241869853)) (lf 3326217)) (node (node (lf 5704687637) (lf 6862945487022662680606) (lf 5704687637) (lf 5704687637)) (node (lf 117111478853765) (lf 1157562556476244038) (lf 117111478853765) (lf 117111478853765)) (node (lf 1917122) (lf 1126030756914511954) (lf 1917122) (lf 1917122)) (lf 3244363)) (node (node (lf 270361) (lf 9150395804158429397038) (lf 270361) (lf 270361)) (node (lf 14027432139) (lf 76971317215244) (lf 14027432139) (lf 14027432139)) (lf 111225898279995991730552880) (lf 3473791)) (node (node (lf 16174686381) (lf 9372081028500401651824) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 1098987168514752532) (lf 46734814781461) (lf 46734814781461)) (lf 9445854496202495295672) (lf 918841538581725238))) (node (node (node (lf 7527046280383705464964) (lf 7895918115857467949080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8523341883) (lf 5503221793) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 1098987168514752562) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 1269787) (lf 7527055295275178770462) (lf 1269787) (lf 1269787)) (node (lf 113263121064130) (lf 141303753916498) (lf 113263121064130) (lf 113263121064130)) (lf 136355079848104) (lf 3375457)) (node (node (lf 57727112224777) (lf 9150666020136072118318) (lf 57727112224777) (lf 57727112224777)) (node (lf 61029271330891) (lf 78068681179150) (lf 61029271330891) (lf 61029271330891)) (lf 7718199347) (lf 900827138058944536)) (node (node (lf 12617973941) (lf 1125988426656464904) (lf 12617973941) (lf 12617973941)) (node (lf 12618104422856315822162) (lf 84667898609690) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1135045110511911098) (lf 981896882039767116)))) (node (node (node (node (lf 84122371432581) (lf 7600743184681767469072) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416639129) (lf 1157552657113350158) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 107757643005988) (lf 16711885015) (lf 16711885015)) (lf 115457138711701987074490430)) (node (node (lf 113811198697611) (lf 7896044216647034552344) (lf 113811198697611) (lf 113811198697611)) (node (lf 401441) (lf 141304022384682) (lf 401441) (lf 401441)) (node (lf 778329) (lf 891820483862380612) (lf 778329) (lf 778329)) (lf 3457325)) (node (node (lf 981871590655615114) (lf 9371873817837565493278) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 128106595147913) (lf 74772293959688) (lf 128106595147913) (lf 128106595147913)) (lf 16980222125) (lf 3342703)) (node (node (lf 103365905588364) (lf 9371927876426256826426) (lf 103365905588364) (lf 103365905588364)) (node (lf 8781650092016033906830) (lf 107756703219732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13798732086666477846582) (lf 918841536971112478))) (node (node (node (lf 10403029131) (lf 7895918111459421437968) (lf 10403029131) (lf 10403029131)) (node (lf 138001528610971) (lf 141300800765972) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733373595) (lf 130849266090026) (lf 121510733373595) (lf 121510733373595)) (lf 2105593)) (node (node (lf 97316510998665) (lf 7600842270470639566876) (lf 97316510998665) (lf 97316510998665)) (node (lf 2105505) (lf 107760797237316) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 1044946171204354122) (lf 1810641) (lf 1810641)) (lf 3293509)) (node (node (lf 990895282853224602) (lf 9298140890235679752232) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8043708269824413548682) (lf 639588116256112652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507191861423) (lf 3219847)) (node (node (lf 7583703087) (lf 9298140911126400680014) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 130849266090004) (lf 14027432081) (lf 14027432081)) (lf 66528306077753) (lf 900827139535339566))) (node (node (node (lf 112710479093899) (lf 7895909108658213191704) (lf 112710479093899) (lf 112710479093899)) (node (lf 12685107357) (lf 141297579606042) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 135247849734186) (lf 8389369933) (lf 8389369933)) (lf 3293455)) (node (node (lf 12282224793) (lf 8043537107742221467678) (lf 12282224793) (lf 12282224793)) (node (lf 918844288368394372) (lf 1071967769371164705) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129453998121) (lf 3457357)) (node (node (lf 1319065) (lf 9371783754641110941742) (lf 1319065) (lf 1319065)) (node (lf 14832738507) (lf 76971317280780) (lf 14832738507) (lf 14832738507)) (lf 16175194289) (lf 878304191582781456)) (node (node (lf 32439284441139) (lf 141303753916449) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 1044946171204288532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827377979451) (lf 900827140340645946))) (node (node (node (lf 1171471) (lf 9297870665461944008728) (lf 1171471) (lf 1171471)) (node (lf 12819325111) (lf 141303619682340) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 1071967769371164722) (lf 8523604055) (lf 8523604055)) (lf 3178789)) (node (node (lf 6107144219) (lf 6862999530218191224862) (lf 6107144219) (lf 6107144219)) (node (lf 44535120453701) (lf 1157559260223012968) (lf 44535120453701) (lf 44535120453701)) (lf 7449960491) (lf 3514795)) (node (node (lf 11879653513) (lf 9371864822732938641460) (lf 11879653513) (lf 11879653513)) (node (lf 61029271330831) (lf 693632411296284686) (lf 61029271330831) (lf 61029271330831)) (lf 68727597867093) (lf 878288799225069596)) (node (node (lf 11437512784544570728498) (lf 88520081621004) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 135804653068487) (lf 1125984577425653786) (lf 135804653068487) (lf 135804653068487)) (lf 14020102025499227619420) (lf 1135020368882270286))))))
set_option maxRecDepth 524288 in
private def p18981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc393873b0aae337c0e489430056213239dc63d0c76132c25c852b06fa0e744e546739a1a18f431d84c709820b241ee8d9c8ce318f431d863f13b226cc20a8981075a00443188157043203c433886730dfe1adc39d86d10b860c3c1648da19a1a18f431d863f13b2131c26082b9056607ec1f88d9f9306160c4e64d9d87e227326cdc7271b331bfc3344d9783920ec40584d9582ae03c26c9c63f0c8213c26b6c63f0c7a35b26c8c2170432250c01888a49b1f07a42c849e588c6279433b86049acf0b14005831705bd2a361e8858e8cef1d3437f867694c3034c57b48d18c8218fc27948c394c223444618107117529866b3891501fa267a527ca0f14c2049c5224239949e363c11c823b1519363e54f82351565294e0838a64949f293c532823714a53636320863d0a4534a66948558926b260431f863b134a137449a4d67820203ec4954ad3833e148a4f7c4c709820fa24ebc15713dd275631f863b0b5d1abe15080f10d5e19b639b866c9303190431d863d13ae18fc4ea82b9056607dc4c085810c9a359a4f9c9f315a51a9e35782a08c9f193c353497f89820afc159897e9b17055407e847b1a7f34fc0974d898dfe19c2563c1bf0ab127ce4f98305158d361e02280069b0b190431d81b70a8d360e5678add06e62bf24f2c259026126ee4dd89e515720c1c5604d71857a0ae40c446798cf21bda685c66d0e6e1bea325c64b0ccd1bce32786f28cf31d4c33c4aab812a001a4f7c0f30cd604c2396c73f0e5916b631f863b080a16b24ddc9e5061626ea4f3c041000d26ee1828ace9373190431f84cb098e0ca427849b79ae2059a4dac6410c7e061c279498f99da134a4bfc03f027d25a626582bf057a00bc063493995d6034c55548c789a6342c19a46498c92228631e88498c82279c2944733859a19d66b881648c9b18fc31e85908c93012c31e86410a52192400886750c7626e431884cb09720af415585211ac214242858733118e01a4424815903920ec405a8cf10cd206e41cd864d12d226d439385310aa919d631f863b137618f445089bc8cd719d43a3866a8c9318fc31d89bb0c7a26f432488a18b0227bc4bf46498c760af415c88a10312192449c48a18c7a1904294804b0c7626e431884cb09720af415584d90a423584284850b0e66231c034884902b207241d885590e4e193433480b100fe06e41cd8969010a26d2399c63b0c7a26f431884c109720acc155815508c60964302874d0c9a19dc09780f7048e11344c78101136d192631e86410a5218fc31d89bb137a26e43188217038e13743248069118e118c12c87330c0a12ac3a585590e6b192c39146498c7e18ec4dd8641137213740e382170c62131c15f82b910920ec42ac87210c921cd42e1841901ea22824f7c2b9056615e40fd49e7857a0acc0cf49e593ce279418189ee9b03193c3484d7f8c7e18f42c74d7d808e001a332c0b50cca192433680f09af70b3c6bcccf30d8535de21c8ada9aeb07241d885588e67096423185c30c0a1ccc3a2c7470e8935ce672818e9ae31a1435fc6f50d7d35be32786729adb0b4c2c74d6b8052001a557cb09153608dc5574d6794fe359c52546b989a61ae46b4c73d0e05359e0f58aae9acb2b5c1b98b069ac7010c0924d618c8218f428385209abf090c0924d5d8296047a6adc03f000d356626584c7001a002419646518e7a19426abc043000d35560f881689aa7291c0658aac85070a0c08a814e9aa313ac2eb42fb858a0bea6a2c3bb1a89353e69f81309a9b0aac25c814e8dcf044400343e189621b9c1f04d4b8962187c61986f68ea31d443a987429a8f057412f827f058135161698328940b0b0c1da848b1a8e3514267833b08420b8a501ca03140a0b026a4c2d308da0db26a3c46508ce0b8a356c6ad0541338e2698ce3031935161da8d45099d0b8616182e08d571aac1504d4586260e5a6a1c2c5000d1c0632787009a83192439a4d3f896219d43a386f88d3b1d1c34e46e78df21d1c37346fd8c9a1bf42584d3d896a0e5a370c6ff0dc11aae3558c338ea61d42614cc33086a30a269dc4270ba934e628485269a6f13bc2eb487d90fe160443e4d358a121492699c1d304c6067a542ca85150e0b02352c7370d4934c628484d695172a3454582c09a5f09fc120465d8e5e1972696c50d09ad187e319861e9a571d1c33a4d2985421c8c39286b08dd71d4c3754d019a020cda364c6410c7a18ec4e5852f13891a5e37a86c88c87190c34b4d278342064234dc03d1a21191e323869a9a4b1a6c16686470d81348e2828d218672347e68081909a3b33ec176465b8e7e196a68dc00b000d341668284d28daf1cbc36b46878c8e1a1a68cc6410c7a0d742904d1782d2345668786929a270c0c1764d11801a001a513ca2714a603245194d0f8e7a19fa686c63f0c7a0ae415981f70b21191632283369a17338436b4d09816e341e01e80a69a0b1c2c36c83389a0733d41664d018d321b6637a86d88c8b1b6426986450e1533fe1b98cfd86720bc467dc6c50da933e619b8cf785a233d63698cf38e7a1ae2678c00909aa33be01e800699db1c14362c73f0d891a5e34b818e99d7134c671819099d31cbc34b4ce78c861c1e38384d299cb134c671c69719c31cbc3834af195e215dc2b48aae95e32bc42b58aa8944f032c0678a2699bf0eb40e384df0aad) (ReplayFast.packedGroup 6 0x13744b649378c8218fc49b49979332265c56849b38d8a1a524ccc37b06fa2b324cbc37515c126560b4867f89a635a433f4991932235dc52f4991886e10cc52e49418c7e18ec4c089d309ba25024c1c6410c7a26044e785df133119d6320863b0ce91cbe397871892ff1cf433f816492fb13ec2b686170bd9258635c82d08e83140421c83388bdb17b4673874092a71a5c1784947829603aa4a2c73b0c8218ec4c9852f132d1c2638484d292872acc0698afa927b141431e863b12e625c449dc5df0bba348249bc93b127a136c49b492d8c8218fc4b7896d09b6258248fc14b01551c5e39f87168e1b1c3426947058e0a134a48ec56d0aea2ac247cc5e90bc601c22f0c5e70bc201c2469c8a51382177c4df48d1868e0cda452c63d0c7626444cb85dd13291c7626084b908910afe4a3852d1289021e15e807f055606e419784c109720acc123844d0e3a021c4ac899103521ce2043c32f098212e422682bf00fe35341bd87391222021c4ad471d865e130425c844d057e01fc6a6863d0c761c8c0d4837b0e3a25cc4b8896b0bbe294a426c3030599212668081908e7714cc29889808e73298c21c8b068e47298c11d8b06810b020c04288fc8e3b190431d891f123a14bc47c46f3952a1a460668a2e8cfb134c67682ec8cf30da4290467592c226b429789a68ce7010c513467184d2050a0e3c639038e137c2ac466f83aa030a334c4fd0a6a0cd436c871c8ccf123431746658926101a2e1c3c503ba03122c1c0090279155e1dd8467099d150631c855689570f0c06144a78c7a088c2c585d2828705740a142d784b2180a0a4c4b10cf20522083c1070bc6077c5ff4217828e10f4379867c8263055412b804d026107ee31a845b0b0a1812040c219083212c468580ee80e307ec0408071007a129a040c0810012085a0fdc63d1092132c15e80810c7a190426082b306da142c569408180e201fc31e863b1302190431f8631057e132c26384c1057a0ae4159808109b20fc40fd84a7007a010c0a088d302aa12ac063884d03920ec46ba87270dfe19a40598d97009e26f416b80f5114a005406d89b31a8a2732255c32509e10b5e03881fb094e00f44fd8d0d149618f431d84c100860acc15f814111a602041f8863f13b2132c26382bd0572031c07a89e1109a22940098015009e01344a189b3137a254c6a28d331b3d07ee686863d0c7618fc4ec82bf0996131c26082bd05720acc005800d0286031c0fd80f511a621344c188a501b2292c4f08583002a273416b89b2894f18f431d880d000d020631e863b0c7e276440689810996131c25384ab0102136c26e89b3128635ac19544ab894e01c403f863d0c7618fc4ec8981057e132c26384c1056600f4021814111a605542a084db09ba26cc4a1832b005e00443398031109a22941d88219083202cc33387250cde12ac07945418c7a18ec2608071007a0acc15f85c2894f01c431e863b0c7e27644068981057e130415985411366136c253869b000e170e0218141149e234a253c00b094d150618b84a78c7a18ec31f89d913020af415c81891286137404043f18c8218fc18a84f0865319d416740f1833e0db4294407180e203c4194831f062a085e686863d0c760afc26384c105720acc0fd80f51b420fc44c188a5042e292a194c0f100e2343431e863b0c7e27644c084c709820af415c82b303f602044c184dd1286062418b80310b860fc4452821781ba2732078c63d0c7618fc4ec89811366136c6c980819a1a2bfc53c863d0c760ae41598a4480e318f431d82bf0996131c15e82b901e20314426807101ea229425589fb13c202bc50a407181e218f431d880d057e12e41558071125a053c2538d5a80e318f431d807111a6132c15e82bf01e2031442684c709720ae407a88a50652085c50a8a3b0102020c39d897d1396291c1cb85411a310ca631d863d057e0ae426380f5114a343426584c106520fc44d989cd002a036c4f044a79a1a18f431d84cb098e00341948da113e626ca038c63d0c7620344bf800700e201bc253895281e318f431d863f13b2260400880f109b613744d989430ce600c401788a5109a055c10c8419076219c433242179a1a18f431d82b90566085a338c04b130218ec31e863f13b203c426d89b309ba250c01888a50956170e686863d0c760ae41598a4b03f628ac4c181ed146512ae686863d0c760afc26082b90566050c10bc1fb11a603644c140f18c7a18ec31f89d90ce23644338867301e20c9410b863b0c7a1a4439187250e7218fc4ec86310956250c01888a5083236842e14691930218c42ac44ab82ea2342253c63d0c82064c294435d81b611744eb42178022343431e863b0c7e27644c082bf0996131c26082bd0956129c1d883a9109a26f4061802f005a01b4035804b128622944a988d3042e095c4eb80db1b3903c63388673130218f431d8631057e132c26384b9057a287c1938acf0e7603c42ab83b107460ea442689cb137a030c1ae839681e319c46868aff0ce6004431e863b0c7e276415c82b30e461ca439286b70d2203c445280311286085c0be8a45948a07ec0f8898281e319bc4ee863d0c7618fc4ec8219083203c2339c9810c7a18ec0e381c9128600bc42646718022343431e863b0c7e27644c0863113660eb420a8671114a364c57f8a1f159e2914339830f0d9e)) (q (ReplayFast.packedGroup 6 0x363c50b4a03898e132c1938dab0972258c1ca8aad0cea26ec5678ab91b6624b41a6837b1406342450d4967898e132c1938dab0972258c1ca8aad0cea24dc27f89bb0c7a18ec4b38ad10a1236d46848a17143e36de0c8822b0be5287e31e863b0d321b6419b842d0be1285e26384cb064e36ac25c8963072a2ab433a8937098206a46d98a170606287a6dac4cb12c6190431e84c106da1482568cad715920c0c5814967898e132c1938dab0972258c1ca8aad0cea24dc4dd864109822b446d88db3127a0dec50d8d0906da192429689669b67131c26583271b5612e44b18395155a19d449b89bb0352363c50d4db1898e132c1938dab0972258c1ca8aad0cea24dc4dd8373060624f40d48a1f1b1f34240784ad1898e132c1938675126e13fc55c8ac106e624b44e983350d921b5c2ed8706955b36ac57e8a7b1b562b0c56883031532258c57085050c7e18f45568b0512922bb434286bf151b2a341674aed8c7e18f46c78166955b2bb435f84d30ad62ab2576c2cf07aa2bb2078c6410c7a132c26082bd056603c24a4c17502dd0afe4b282bf1291280e15e82b905660aac5078a090606280a4b2c73b0c8218ec4a6852f12a1258e28586410c7a0af415985230a420d8c0cf46758c8218ec33a873b12c614b44b24daf832a27824e1c303138536b66bc82ec9387270c1764dab8c8218ec28385469b53141c2a24da78a160d026d2c2210ba9368e0e780c31352031250cc46508990286050828d029d285e50b8a19099d36861fa82f09b3f0dcc19a4d9d97a2032c6384d9781962f826c8c5b709cd338e0c98ce29b1703345db4d7b81962f2a6bbc00309ad185638384d30dae1a5c30a4c0f981e03245f14d758326063a6b5c3f505dd35a61db82f68d571aac30e4d5187e60bea680cd010db501f600480c280f301f400080789a9f17dc2f9828b0ccd353611085d28c2b0dd430a4d4981962d22321c6430d05185630a82ec842f11ec10b473785fa1cda210c3c108420c9a6a2c00d05bd34ee17e82f692a7134c1ba89529a6f061410081709a4304cc08e4d198a1a1cf268ac18102dd04d608f815d026a133a688c0cd1769342e32f8698939f1c1c4e787029a03191c0c64cfd86220bda67dc31505ed33d60d4818c85d30dcc1744ced819a2d12673c31505f1338667a833499bf03345df4cdd847e182a312c14b014508fe11e823e8c1714342fc85f70c4a182c1604c9d86de231a11fc23f05812ffe23a826d02852e760578054958f0c1417747378e6e0bda559c0cd1739298e0bb816494bf010c0a5891f014a06b406349cf99d2343c4e74a53807e3442527c1b702dd292e0b98171034205d40c68a459a2a0592304c6090bed28ee681833493cb191c4e7c1650ea706343a3c175034205ba39fc03f001a0b0c003473d8586135a2d0c7050e5a168239bc36f0669185619a82fd068e0b7a2cec6150b391cae1ba82f0842f054c10b472582aa353a040c15701011c460aa89e488af115c6c542458bb20912387c52b139d0d76209835c85af18d416b46ff8c722b1a37ac63f1aa11bc631f8d368b8318dc2e0412f82aa04ba096c1550259186e319861a8c3b18cc30e40b582b202d2058c1590161156631c855881e7055c07940ef82ae03ba300c6350c01181631a86048bff18d42ff46038c6a180a2aac6390aa91b3e37f86f08d531bfc36746578d52195a32cc6f50cb1195637a86548dcb1c9437246df8e4a1b7a34fc7250d3d1b3639b86cc8ddf1d1c37746dd8e8e1b72376c7530dd91c2e39f87108ca71cfc32946fb8e7a1caa37cc73d0e1d134e38584d289631bec25846f78df212c2359c6f709610a8635982a08d631ac4150469b8c2e13ec29b467185861a6a0a3c153028d02ce0ac80b2838f0eb40e3458382ba160a037c06f0ce1199e31d8666946718fc69d466f82c219ba255c161095507ee12a81fa945f18e46ba428382b60a0a515c3bb1a911b2639d86c8818f058406340c582c2031209fc15d027d0b7e16182de81870584061413d82ba04f209dc15d027505060ae814086830b1c1a045638c82158a16ec2c305b90b8e16182e2866f141419b47018c72337a16dc2c305b50be616282f885eb0b1417a42f7858a0bda19ec2c706790d16163834481eb057c07a433f858e0cfa1a1c2c70685175e31f85d68c5f18ec31745d58c7e17522e9c63f0ba5174631f85d0829f056c0a7462d8c7618b2315c63b0c55184e31e86128b8705842e1468d8e6e1a3235ac2a109621c0435a46b785421adc35a4a278296029250ac39305f527ee01e80b700ed247e021891e93e71c644f98c9d0aee33724f9c5730aea32324dcc50107ea10cc67e47198ade15c42b68c8e873f134c670871887330e7c25b8398848b130425c82b30556113412288a4936b26d44dc46a38ea61a8a4f0c67f02c91c0e38184d293b313f468249d7885a34124e9c63f0c7626044e484db1359273e4cb83731439273667d833893970c0c4e2cd7b05d9270e6bc82cc938313ec2808ae091a718f431d85f2914b229447c88d2937f034c55249939302190431e899291a718f431d88d29327264c2ef89c4937b052c6b149a98012356a4d3c3d5059d198635486608cbf1bd432f493795222a5c1818a8e8e63190449b873109c213744d347318c8218fc4e184df13511c6e38d8730925f190431f892f12de) (ReplayFast.packedGroup 6 0xdbc38d8d510b45068e02482c509ae142427c83f1034608c457381a715d108c602482c509ae142427c86410c7a0af415c82b3055608c458685650b6e1c344bb8687118e0d1c2948d67032627e45318a848463190431e8567034e277c54e870d0c8e0ea439d897706ee06442df85bd046210c42ef852d12f110c6318898100e2154c2a885fb0bfa1ad21d4c4d30db21c3432386410c7a231c19c834711f235d429441a78ace16dc30b859f0e361c220d1c63113ba2b7454b8b01160615b430b8709130201c438d85fb0bfa167c2d185bb0b720fcc0d1836f05f5068e2b687070e5e134c36c88c706721a6c1d48431034e068c35a433b8db233a419c88f9031d0cae27e89c115d1091e195824712e90cae2bf858512ad0c3e19d8448857f101417d411b8c8218ec08d895e848f16044aa411b8a5a2572056c505118d02a6382870b09cd029e07180a8809336ac4b180ad15c22a6431f8641009213cc27884cb09720e5431e84c1057a0acc1558a7b0236265c51082bf142225a40cf8195014e148c02185090e721c8c226824712950afe0568dab12c6046c4cb8a21009219c44da411b9b5602b40248a7b136a258c570863f0c8213cc0ba84cb09720e5431e82bd0566046c0cf8369001a148417186710a120afa08dca990a0a190431e8529068e0da419a8a110da606544bf40ad8092190431f84f105fa258c2658dab09720e5431e82bd056602b4187819f0a52046c1a3852f06e60caa297ca9114e60654504432b89fa347419a430f815a190402484cb1b5612e44b183950c7a26d41b4800d0a420b8c2848671061e2a4450d8ad7133206a449e430f899612e41ca8373057f1cfc25c82b30556286412388a5153e021c51140ad8c7e190402484f302ea13c417e84cb1b5612e44b18395057a0acc5668a93057e067c187873b035228746848d0713d202b400d82ed0cae1b2a187c2b312c6012415e82bf033e064c54984ff159a18fc32084f105fa26d4338870f05da26cc0c642bf92c6012453a8a930c82132c6d584b9072a18f4294811b032a282c1b489b48237190431d82be8167064c0c6404992ce0b0c26b804912c636ac5708a93099612e41ca82b30556142408d8517016625940c58243128902ce4b180490a122ba45498dab15c213fc56e84cb09720e54320863d016619d4496897709b6260450b89788167258c2658dab09720e544b3804915c2046c0b7850915d22a4c27f82c3098e0cac01482d3005e02cc6bf80a715ca010c2b38a5d0e0e08ec501411b82362282059cae9152602cc566411b9b56258c4b3804915c22a4c56682c3099612e41ca86410c7a131c00683690a420b7c284832b15d23424059ca1d0e1e06a408d40499b5602cc54c89670586132c25c8963072a0c3c2978a210092294c6d58a1112c6265c54c8505099612e41ca863d0c760af41598aad160e29ec0cf8195139e253c2ed89508093190431e80870092142433c452f8ce60c3a20ac3470a510c3e6d580b315fa259c16184cb0972258c1ca84c7057a0ae41878a21132e001c005832b03121cc2187cdab12ce132c25c8963072a131c1878d09001a0da419582de861f132c6d584b912c60e5405382c3057a346c06340b392ce0b0c4b184cb1b5612e41ca84c709fa0c3c33a832b001602cc1bd873b06e6286c0038a9112c636ac26084b905660aac0218a59082a35942268247087208ec4ad441592f62a42059c9670c8218f415e82b3016614241d6c5210a460da40cf40b3861e13f40598a91153e0bb40b986c50416247438240b3875a132c6d584b912c60e54263830f0cea0cac4b3816f0352068c0d384cb1b5612e44b183950d92004427e82c90c7600bc018841515722604425852f0762012c1b480b30c92198c22f86dd06a514be31f863b0c62130415989811392212c4518159076202cc10c8d99054209640a188c8882b06a4008863b057a0acc4a68a230a5e3424509819f150e06544a843ad92ce132c2638dab0972258c1ca830f0cea0cac005801109fa0b0c320863f0c7a18ec318897312da25c44b783ad125e154c0178031108a22540ac821908322ab408d841512b2094413b86ae882b2a7c16182b3055608ac12381910dce1a6445f8a530db2284c0278334823718f44b8863b12e60acc15585df0bba25644b582470236001a1d6c4cb1b5612e44b1839509fa0eb2187c4fd12c6132c6d584b9072a0bf450f8373061e24b41d6ca97127a25ec581430f943e0dcc4b382c9099636ac25c8963072a2b440b7830f155a264a187c63f0c760eb429786ff13921c9c20a86a9061e00446b8499396060acc155899295a3132c6d584b912c60e543648a1f06e60bf427e8967060e274c2978aad129a2ae62ed85dd1a09253632082bd05662a7c4fc81a914463424509819f150e06544a64aad858634c250fc2fd12ce0b0c2658dab0972258c1ca8acf143e24b44e9852f1a620acc1558ad71327090c4c94a1f952213f4320863d0e7625dc26d898112f225ec56b8a178bb6177c6754a0399d206424bdc6410c7a14242908523068e064c50f818c92ef1cec320863f0c7625dc296897a92cf132c6d584b912c60e542638327155a19d44b38add159a0c0c55d4967955a190431e8967068e280c1b98a17158236c458185090a41285e26384cb064e36ac25c8963072a2ab433a89bb125a))) (q (q (ReplayFast.packedGroup 6 0x36120d1c06105fa364a030c6410c7a0af415981a3075a10c403086410c7e13cc0ba8963009218ec27c816b0b5e09145738ae514ea15943868687147e0c960f88166848b18fc31d864103460184279804907e2141c0b585af0a5e2474122844d15220dcc54c42458c7e19040d1806100920af41f882ab0a0e14bc4b184cb09720e540dc84f1064a132c3388a5f048914be31f863b0c82068c03084f300920fc4283816b0b5e14242188a9f16122c346b285448863068c03086410c7e13c42798049057a0aac2d6864d1a660da46b08671037101860308938846306546aa41a3834610c4162823106de15fc17b8581000e012415e82ab0372258c2cf42318462258c03081a315ba2a5c2978afe8463258c03081a315ba2a5c11886bd158218fc31e8a8c8a5f14bc11c42318a0a01240d086410c7a33a436b818d04620cd2297c56915d510c603081a30a5e10c22a2c565047114be4b1836f0afe360a218c06103462a5c4b18add0a0a01240d086410c7a10c429185bb0a4110c626384cb03460c9c0308a9712c62b742828049034218f431d84b90a0e14241ca8b03135a24ec4d541a38a5e0d1c320863f09e605d44b1863d034613e4291819308621514399850514e910c655d8505151d068e29783470c7e1904279804902d6258c31e863b03462aec5478a6f1496064c29185090b5e2b2448e844c834718fc32084f3009205ac0ba89630c7a18ec2a981930a4614242d785b9059a1af436086bf19d21b5c3438aed034616fc2188a9b0ace134a2dfcae715ca16f62b284d283472c240d184d28b73258c15e82b905660aac5338a75150a2a042b6844c8aa701240d085451a4a06322a2c73314cd14be31f864109e601240b581750c7a18ec2948521032613e428485af1a1a14bc2a28a9d0aa6299a2a2c9630a8a2b9c53a85538aca27822a2c04903420af415c82b3055606343498d0f02ca2a145408565089914be54d8a4b14fd01861958060866f05ac2d7432b92c6012415982ab13aa0cdc284816b04861c7419543378c7a27544b180490342190426084b90a420d1c379816b0a5e10b422488d304560cdc0698aa50a0a212219bc963066e2b6a297c63d0c760acc15585f104860cae2a9894280c314bc2a280610d22141402481a112f5021e28285b880c3021c2bf836f0a8a0184586856f0a5e2a7c11cc0490342190431e85050e1a231c3238238810f15140308b0d0ade13044b184b9089214bc02481a1057a0aac583832b153e06e438687070c8e021c0c88435045626f4532454580c2151457d457f8c8218ec6d445458a5e151454a85090092068431e863b0a0a1c1c6748db6866f142402481a10c8218f431d8d8d0a4217c40c98347085a2a5419b85051a01151657b8571155114be4b180b395b6258c4df40618a5e151403080b30456140c48e8ce51a4e0122059c503123a258c02481a10c8218f4059844d15ce16dc2bf861715c2141c67185228b770d1c0c985b99a020cd2059c91d0a06258c02481a10e1a11343238ae5016616b6320863d1ada14a22bfc9630c7e18ec4d282370bc21134552406180c214ba2a9c5530afd018626384cb09b20c9c0248581058a258c15e82ab000e018428381b90b3f00f40784061898e132c26c8327058a16040038db50c8218f429180610a4116064b18d5901e115fe49a88f91281154e320863f0c7a154c47c85dd1342268c26e89328aa718f44c1855309ba24fc2ef89308aa718fc31e89d10bbe266a2a2ca9d0a8a343454d45458ada258c54985010c8218ec2a986171532141c2a2836f12c62a4c28087070dae0ce42198a948aa716dc38487050e361c2c2cf84e703fa05d40b845518c8218f415e82b30a520b7c006819e8a5f17644b184c109720acc15584490a5e090c2a8452f8bb20acc155824311f218f431d852e8aa318f431d89871362177c4d7452f931617744c4452d8a0e135a226c50309a61c3436c86470863140c02481a10c8218f40c68191032623e44688528882b0c0c33e43a994f62a0434d8a8686ef1a5c176433b868e0b32032c4ff0cf901264b180650a120124123c2c509ad01960328942834715a457d40878c8218f467486d706720cdc39d823880e329140c74065834636ac4e0807115c22a64561806506de29ec4a482470326021c523424782ca1a1419d8682810f190431e8529068e0cd43698cf305a20f441ee8d7f160901960d180f11b5617640388a9915c20194510808700920bec26084b9089200fc0b985d905660aac0718d5e80cb012417d82f702de05cc0d182c5014e0194677896884730634118c1930829019607886410c7a01920d3c023018d019e3a286f680cb0194033852882371ae4167407185560acc15c82bd00e22a2c0698a9480e3176415982ab048601c42188dab13822ac4573891d046e08c408d40718566068c6d582b90c2e0ddc0d381f900e2176415982ab048618fc31d84cb098e130425c83e70892091c39d88a5073626f411c8991133d0dde31f863d13de163a0d3c6170ada176415982ab048636ac4e0863b15ca2abc1bb41a3889a0ea40b981fd0a5a068c6868a9b00920b1426b84f9034e3434572452d9b56354a1d4c049058a135c2848942834711342cc81a28237046c1d4444d8862298455844318b5a01221bbc95f04631cec1d441a78c2e15b402483a90e12) (ReplayFast.packedGroup 6 0x4ae0a8862b049e1ab41d586b70e9e1ac439a864b02c2056c09080fb108212ec0ae82a9025602c424e804d009e0ea41d6851f0a3a0ae40af8603116a1764078852b0c590eae0b0815b024218ac07d8841049e05741d583b1075a057c28c851d05720ea402685b882571ac435a864b025602c2315c12102b603e448842b783920ec4694415f82b6057446580fb124900660ad815d024212ec154862b1186132415b85d5122a05840af855b09d613a401d88bd125a004c00c8846917b056c0ae88bd01f6237a496c9f713ea185c4f848cd824223344cd42b98242056c0ae82b8919b056c0ae88cc925706544ca424589f60912462c5070ab6151a45ac1c90aa9144e28984d68243056c0ae8121116a29422d1c6170b450d8e285804106c60d0a45ac15b02ba04840658a248d93171427946a784260d72043c37b0352021a078c0f10bc6177c49540f181e224422c6c7450c0500566c48d99082e005210ac4c902b6085410988df120e16342dd45d389920adc0ad87590e9e186c2cc85d30af2162445a461989760aa42d288c4838b056c3d2815d04e609dc48489271185049e10a81c500260a843538d99024d129e0ad815d01f61e9449388c302c221041d8824f09920adc0a884a70baa353448e89290bea13642bc8b0b0c021d2c3a687350dfa1864364492789760aa42d388c4916b18044944015802a0ebc0798127824e02d2353c013038a1a9c0794103820622d2466c8cd01f6249a48ec0fb08c624a248ac15b02ba057c43c80fb10c123e60ad815d0bd2177c15c460988ce1822469c8d317460f5c61148d387aa0f645cf48a3832a0592341c8a30d0522be0aa815902a620ac01688ae91a306a427f8534919f043c464c46b028123163158d2d0c5d0f960ea80c687c70f8c1f284b8917f0d6c1a148a985f6132c17b48a584161912451c2f9076a0bea218c4d10861228613181f6912b09ac0e5819e8bf314242fc484b86860ecc1a248498a12181c2fb484580160b7239dc31705f11ce60008d5c8e6713fc2694333859a0ccc17647318b5a122c1a1472f862a13d2391c16102b60e34052471d8b8a1642353c66d0d4d1c3e12c860087e3036c06c83f081370ee404d46ff83660902379c9bd023a11ac0a146f186fa344a36ec4fd1b3d1b260e483b10a811af616282c70a760edc1ca44b186920d2c25846af808a0e341a0454985f615242a5850d0b551a763a2868a8d2308140b94683865a0be2339c6730cf319e41bd837d18dd19e663f837518e919d6148849b029d19ce5c78b8906e62e2a04dc1cf0136030a335c497051618aa265c4890995198e1a682cc85a30d3467082d08c9b11cc0a146498782158a322c1b702e5190e639830518d1190623684b88c7f1014074463d805603d22d9c5af0b66107c2eb463b860a0b32112c22501c918c60c3816e89971074265460b86f60ce22fec1d304ba0b022fdc3dd059d179e2f083b70ac60e541cc81dd0932028a2f0c3b70a7e07442b145dd8a4e148c1de85628bb7124425c45bf883e17522ddc2270de116e623187451a561a74301812f0476065a0e1c1c30aa916ae249828b0b5618aa2d6c35b1b4d167e215822901e910a620e842901d1160600481428aff19ac07745578856175a2a9c3691a8915462ad854880f701ec03a81d501891516283836b0a5f156c2924517830a136e10181708093012466e44cf8092182a09ac049026908fe024823e899701242ab44c780922812260c0491a8d12e602484ce85830124160448793660bb2226c34706de0d0215cc2b9125110c6321816887e326dc167427d890e09f435a43ad918a246407d898c875322a4477810111c50e7e05b8034866f10cc322432b846e33aa15ec043144d0ae64ce80fb119d0ace00489fa855719fc0b34257869a231a122c69b0ada0e7a0d1c1911a16023a078c5dd122902ce0aa825700a234fa024c9630166091402480618a0e091a024c24505560dbc162806105fa01240d080f1034615441a3836909ae142415982b9010e0cd436d864703221784543819514250ae654f857315290ace078806105fa15441a381a3048a327415542399a3e0cd20d1c50509fa2a62078c24500c20bf417c82ab06de068c20280f1152e2bac580856f047103c612280490556132c4b184b90736027c1628007048a0184155896306de18fc31e84c709820ae415980f100120af41f481f70b262bc411c42bd951e0c2c4f142ab9a760182122c049034209145488505055625ec56b42ab848a2a4422681a3159e15b41958ad4848b09142bf81a300c20bf44b182ab1b060dcc1818a99158614142a8836914220af42848d6514f606544e7832b12390af615e86410c7a0acc56942ab80920684320863d075a0aac291852103260d1c04342ab80920af415582450afe06e40d1806105fa0acc19b85170aa226ec678819e866f14241d68505048a01240d086410c7a14a41a38087066a1b5436d87170c8e06441f883a9032a0cda1f8c049057a0aac2bf81b9034601841b48cf113750ea60d1806105fa283c50989d30bce08e219bc5090afe068c03082fd0092068431f863b14f20ea419b8730875b09142bf81a300c20bf402481a10c8218fc31e82bd056624dc54b855106d20d1c4e98a9909fa19a40cf84db0a46271c46385090bb62a7a122c963099612e41ca83970a0e)) (q (ReplayFast.packedGroup 6 0x65e285819687db011c1f64443808e13321a2c009016e00da0e2c1c508860d120a2c08f085a08ac0a28124838b0d1421f81c48deb1424123425d84ba09022f8c6070be11b860c38170824f01141c681268d9f0b1c6c346bd871a0bea35cc6071a711ade2ad84f08d6b13fc49542b18a220ac2358c6070a450fb628883ec899b144426646af840e06cc0b9450f8a1e135a356c50b09ad1a863508cb30a0a3142350c5030a02313234fc437196519b630385208c9713f42808c968687142c1a1463b8a0a13f461f42b18c0e0ac231cc4fd0a0a316a1c9c2910c5d0ac62cb85910562165205ac4fb0169029e053855b07250a163038285109118de30385968c5b18b463084fb18b518b628184ff19ad18ae3158c530a023182315c5030a0a331a30ccc5709f631521c4c1a903210d0e1c1838909720d7c21f83428b2b108c1f4412785ee049c17d40b58e121c6c05a41c18b8a1652093c127071a070435746138ae230c22fdcc610aea30ea2a4c43f067d0a162f882850c5d0e4e1c981b70a92191213ac50f04e90cee17e833a8bf332342b28c8a8beb08041a8436b84be04ea1b2c36506d5147e5af8195069a129c34286990a3d176e1ee8baa87230e441c384b88ba70ffc1c882fa8b771a14253c6bf0db21cdc1664363888e0d8a1fcc4fd09a50fb62238342814f28541c981b70c8a293c01784a7014d00be50a8393036e191452780a7005e0bda1a2c34507da0d0a18ec3f9063a0be218dc31b07f20be22dcc375139a1caa2d1c36f0155161e32c868485770f7415d455788e604f22aac20b1495137626e87028aa300cc255803889cb0f5c272454387ae0f545f545418d9e1d3228fc753114514560bd84ed9b021ca2272c3d5175d1376679884c899f15ac2ba8cda899b111c1a244cb843607da252c30509491326643857519a1130e18186cb0d820bb4226884c897705cc10e816e894f076424b44a59b5a18ea24ec3031635125e0b78173043a0622228c5770ade31b2227c30505d910662ba8b96882f15cc2bb8b90881f0c142fd43f1896612fc1ca43ef839e0b021b5c36b097102c605884e4838b01040e284b907060d021f6c38903890ec635c8102875b0c0c281811a875705dc0b3801d0caa1a120dfc153037d0ea627f870c873f199c2f9439b840e0e2e0da8172851f0a3c2d7435984fe0b020e2c35903890dfe1a2884b0bb50896100822502e10d86140817286a718842f84351830605c203bc07504d201da19ac20b02e10cb6147862c85af06740cd82c085a72e2c2828b848577343c67986fb02ce0b3c270858685730c1416742b786360fec17c42b188ca11b41a142a98a0a0ce2076c0ed00390a861678d791ad509f61818d9084eb0e2c1a088a9068909ce18f82f8849f101417c423387de12f41f6422f8606046a10cc237031d08560668b76841f03445bf41c586c212e20e0c4cb068906fe319827c816711840594135807e04d2009c013099d020631b80808333096438840f1876603c2058c1c9016100560df8014832f0d6c398416180120e7a00cc2270031057e231870e82bb142c45f415b8a0e1542098c505066904ae23182d68253089c37a4127808a1c8a090c4970d79042621385ba820b08a42ab406f88e201ba081c30b059d03fe1dc80c281e7156c27940f1876a0b7a058c3b10162366c45a40b58ada168a042c4510966113a03cc20b02e5013623486128033108c37a40158a621502009c12100260424009812101fe0484009815b02ba0414456401382ba004c460812102b6040a009c12102b618ac48a80fb0032021400a8293046607144668419009a0ae448e82d70e9219b46ca81210c5603ec0ad81611082245400c8085002a09d447e827300262422026c1210c56245407d8019010a00540e288cd0832056c0ae8277118609d447e8273121208bc0b08841049e12ec0a884cd00f2057c1d8804d0752147c48c804f08c202d43938d990dc21bf4058835106f201fc197891b0a860e6a05ac16102b621041d8855909ba03c2026c3b1009a065c3508d99016a004e00980f182d6237a03cc15b02c221040ae85190a36246403c804f13fd02160b0815b024218ac07d884102ba18e431a815f1252146428d891900f2013c4ed401982c2056c090862b01f621040e4815f02ba07041d485150f4a135a00ac15b024218ac07d87a5049e24540a8815d0562130c00a849f094a103c2098419082e248c49088cd122e186410a88c30d6e174c2ec88f90b12184a00ac15b024218ac07d87a5122a057400a820f0432084c48488cd120e249c4618085057224742fa88f905ae1d343a18c3301e211fc49185a90032129c0af40f182c2056c090862b01f621040a886fd0762186c0af85990031021615884c30b1617e4309401582c2056c090862b01f621041278915099205440ae84cd0d621adc35682a10d3e1b7c39a874f1a56362400a89170756049c09580850d6a2474230812908ba0eb407989210a320044169815f065a136415b4085824218ac07d815b11be245c0b08841049e133415d849d055215540af84ed0ac604c415c860301e214ec29e8085123504c60b0815b024218ac07d8841049e24540ae851b0a320ea448c804d033204c41f88352855301fc0ad81210c5603ec3d284bb02ba1334154852b06fe246c1ce82f3124611fc4618d310c59) (ReplayFast.packedGroup 6 0x241447f818b11e6026c48182f50279027e013802d008a004c39881530286193425f8471108a070c0a080050222010c6d1821b013e0b2c09c42dd82a6097c16e87a711c2244c0898163145229a40f7823714fa212454142dd84be054c16e88d702c628a40658a6885bb12a414f829b0532062c02e86030e921a3416e816302f10b760a988d911aa237404d82f511b604f61738a07032a29c202ec153046e178c53481630f2a044c46f4027808a038410f801302b2054c008883f004e20c402e813704d2097c1368265105e20d4421813d084a0b7400583e885bb054c0ac8833105e1d74254829f05360a64089884102d6178c416816303f705e434e8602827b054c0ac883310861d7407b84a9053220f42c2813d022621042f180950a821802089c113000d04f60a981591066210c41e8585004a20b40b1859714f9025625484a30bc60f1c21e405d850e05440a1864d0c820b0423a81cb0a51009e02280e100261cc40ac8153027a025441b802700b902560a184710c9a0bf44228094827b09a412f882f031620d204ac15302b220fc0a18471109620f202ec15302b2038441f875d01ee12a414c84a30dce20d40c581fb105e044c1348841028611c423a883d10860f1c2f1843d0dda1d0c3014045802600fc00481fb0026087c022805d02661cc40a88153017e1304160828713521e6c0c5879880bb00fc00488be808b004c0ac815300d21d744d4401382b2054c009804500ba025409e8009016e028c41781a1039609a43d1413d808a017404a815902a604ec134882f0f2e007c003409580ba055c0ac81531022219c034809480bb004c0c9805d04ca04fc09d847305650176022801300ba002405b81fa80bb017409e41fb82b2054c3a7405d88e611c402e80450e6205640a980e102821d7441e883f000e002c013884b106d05060a9801f005a0b740e181410eaa0b2c3cf800682831e74003405d808a004c398815702b2054c408886b01760dac436818b10d20a1c04d805d03f611c42398875028221c20fdc04502a6055c3b788ac8283054c0ab826d10fe1dbc0fd87430e961bb436f88ad068e054c0ab826d10fe21cc25784a9094611ac19f88790662178c51e843b07ae0d3a02ec15302ae21cc0ac881102a21c244648141058221c419f887908e211d411083310b261ca4571404580261cc40ab815902a600f402e80451022024c434818b06d621b2022c05d002600f4000873102a6087c02280bb012600b42608557013e04f423882dd0272070c165821b9216062c47a41c3940206545364139921e062c47d409f91ee062c4864045802600f40ac8153008a155c41c404582a60564009805d0e6200f409d825f106a062c418809f10760114070813d107e11c4235883d10820f1c1988ad880bb004c01e815902a60174417809584d204ea02ec7350026025405d803d02ae054c433821f005a13042ab815311c62394474815710ce004c022803d00021cc4473805d046a038447682f505ce2a8202ec9fd14b60d3416f8a548027070c009801f00ba1cc410d8057017e04e410f84c102a622fc0c5879b000d22fe0a988bc8273004c10d80bf00ae070c00f87a304ca04e245ec797000d04e6009821b0386007c02b80bf02721e8e10f815102a60b0414388bc8273070c009801f043601ac02b802d04da04e43d148bd8f32001a3d1c7a3084a220616f83e88f47054c16e85970eb21d563d18006843704ec09e82af097e030a009c05d0386087c398815902a620bc10d80e1027604f441f82a3055e097c136826508e211ac41a8843106620f4420818b0b0a0f1c2f1883115f22bbc00981b8843705640a9821b1072017c004874f8eba001a10dc15902a6086c3a78834843701740e1873102a60564417818b106205ac416821f0436099445f883284370d1c0a88641027e11d4294405d82b2054c134821b0eba04ec004805d000d070e0ab815902a620440e1821b84d201a445e84bf0281070e0ac815302ae204439884af053e0a6c14a84a302a20044433874f10da062c434816b050e073c0dc88650a56086c160826510d6058c0bc868d149a1d54390823b0c3a070c440853d10f5086e0a9815710ce1cc410d886b117f058c526823514d122f6034866e8e1301ac384407d816e02fc03e48b5821e11ac456c583000d22a6019821d03a521f62c98759104101f6144814f096e01f400346fb878a1bea426ca370192295a425c15902a611cc23588391082211e16583c715791d663ac8abd14820f7457747598eb228d41ec8ac48eb30f541eb8a488e6f09940fb41d384d20b040e9873687d711c41f5474f84be34ba39bc1d500651cc63988a888e6b09a402e813a8e63032c516472982ae054c43e886a8e47055c0aa815902a6213c00f882a86b3086c1ac471b8c0e142442485f3091a11942254711836a1a4221bc7110e3610d421b8ca28e3732b421c8ca08e233014601843318011b5636a8bf517e610cc5f846d5985210e421b8c268d371b5438b869a8e1f0f142b1464f8c9e1d62384c47302811bee0ee80c28c830a1c0e882c08bb70fec07a80e486a714341a9441b88ca106c24484b88997099426544f1843608842c844cf85c20b7c20d864086670c0c1994319863235a427844cd87aa176a0e2c03f03890d0e0238342833318d40cc43a38aee133a00ac3a30029)))) (q (q (q (ReplayFast.packedGroup 6 0x20ac01588a7004222bc03f821f095e12b414d82950946004429980450b32187c3ab86e507020b9c45980390b52170445c404580820c3426c84e1117210ac6d2401582aa054c455815910560a7c14d84df02f6137c3bf868d0e420054019caab1161008600f8013095e0a7c0aa815902a600440108033105622bc01586fb114e22dc26f80450d1a1c842ac4045853e0a6c0bd404185ce0102010c01f01be008400f801302aa05640a9882b0efe22bc01580c1017e229c02284d909be22dc02bc5630a72135a022c1550026054c00f8159105600ac457804500420024398801100ad01662ad84f480af05540a988a70efe12bc256829f053605ec344868f0d1a30cc35186a90e420c34172805713ce0e6202bc15502a6229c1b7829f052a128c0ac852b0e0222dc29f853b115622ec0d5861d0c3e140c2cd808b0cba1c1a010c021008b05540a98013003e037c020c0e1116500e626c84e1117216a42df402187e6008400f801302aa054c01988af11620b9c009815302aa1dfc4d4884c8067037c00f4021803e004c17a82fd01be22ba00fc7310026007c0aa815702a6213c071885f00420a240ac880f0eda001c019885303aa016406180ff095612dc1df885d05ea21640a7885b05ce011c08b8acb06622182019c15702aa004c3b68153109e1cc400f80e310be00840038159101e00cc1e1803901860abc0e788550316215c08a8d2e807305540ab81590026203c3b68153109e1cc400f80e310be008400382891352016c020814f10b6123c24c886110ba0cc452d80cf154500ce0ab815500261db40a9884f0e62007c071885f0042001c0ac880f10b200e40ec816b10aa062c42b8283096e123c24c80c310c2217417a805b00820b9c42d8331159500860aa815702b2203c25784ad0022002401080230df6214442c886309be00cc4298045032a13d450640338df6218c26f81d501fe21740e382e70e4e1aa4186401f82aa055c0098159101e054c427876d0132024442e80e30296001c42f802310b20bd4173884c8027132c03480130e6212a414f829b0532055c0ac801100fa00cc12f826d00ae017400f875b1032205440d8095102620a404e8163116a05e4412868b0bc6163200fc0570066097c00980e30296007a02ec0570066097c03e806900261cc40ab815902d6025404880210271015e019826d04be0abc03e806900ae004c144873102ae056402e816b012a030c01084b70272042c0a7405d802601a402b84a9053e0a6c14c815702b200442a88001000622d40888819102a206c41288131052058c2f181fa803f01f4034805700261cc40ab80970132024409c8003001600842c1802308e211cc17a801f116a0cfc02e401f82ae007c089888e8067004c071813d00fa01a402b82890e62055c0a888cf021a04ec160810b0066002c2c0864d08e211d404d81dd0a51026e0ab8159104a206c411882110520f1c3ac85e310922be2019c09b013e073c0e68032827b01a402b801302ae056415a82ad0442087409e85510016160425f847108ea030c43e413d829604ea086c10d027504e604d809f813e001a089c1570386062c44988910596225a04ac817102a062c40d407d80d2015c009828902a209a403e81d302a2004c144805700d209a403e88cf02ae056416081d5104a12a414c806f0b0204ec410847501ee0434414881b0bc6180c071874310461bb404a407d856a067a034c0df0025017e16384d50586148c2938473077a0db202bc01301be00240ab815900ae02dc01e875b000d015e009828902a2017c0348057017e01ac10082c1026609b403e84d50a4d027e3b8818b0ee5026e3ba800680bf002400982890e62055c0a881590eb622a40198815043a05ac40b818b103604342608675029e001c0ed848f0932017c02088270a96209440f881d0a620cc456f405d82ae2234444888b110e221419882e71595007e0ab818b1136220c44c889f113a058c09e401382ae007c0a9805d002600fc004876f000d01760a98157003e1dbc0098731013e04dc433809b0272097c136826510da21fc435818b10d205ac43281631452044c02e8a69150607bc4248a7c82731cc4009801f02a6055c04f813710ce026c3b786e70e62004c00f815302ae027c09b886701360564408876f02a221b40c58869005a087409c886f0956044c6b1413985fa00e209bc269033d026e0a9815702b220440108865004621bc005800102a200440e1813704be0994436812510d6062c0b188691452011404d887b10e60f1409c8875083621dc17a813d85ce29c209cc3d714ed04de0ab815302b22044011886f0b02193409b409f82b2054c0ab801f10221cc415781d5039e219c434818b10da027c00580230b02070c326886f026f11c443882cb10e9027e009815302ae007c3b786e6808b0a7c14d84df038e13b40be402d850e0fba013c3bf06d9007e0228bff004e007c0228013013e00b40a9847102860abc13488bd0086044606186fb077e14a2016c111013e009c016801f008a004c17080e102a604dc0a1826904be1e5c47688f111d6238c08988ef02721d641e385e3077e0db457c8047056104de070847308d604dc09c81d5033d04e60a988ed11ca239c477884711d5044610f8736813f087c39b8027005a00ac00f804501c2004c39881530022027c12f82dd1202) (ReplayFast.packedGroup 6 0x1f940ef87d8825b0b0c16282b481fb014407e812d025205c2096c513058a0b0c028832703ca1f243ef80fd0faa077c12585890fd604b411381db066e0e2c2b1412d8af20b1416183270f921f5410684d5058e1eb428c851b0c1e02443db811302c611dc6098a6903e6305c60a8a6b07a61a9425840fd80a208846d285d7016603f4080c1d102dd03f61108208816708840ed820880a3144c16384bd096a107c215842708e6173c24280510fda1ddc3ef8157042603a405981db02d6158c19b87bf0a36181c295827105161edc22487f303761fbc23f836a80a311cc215841f00a203a4059c5cf0901014624284730b9e144c00184270856108c20f8409096a12f4162800509aa0b1c0ed8563066e146428d8607089206240da817305160a242a68125086a04fc0b080b30f761e2c3aa87f50fc6200402880fd03dd02ce05987f70ef21ee43c387e10202084c126812c8167001409282c3058e0e9c16584370f4a20143de87e510161e3c31980b2890b11cc2e78427084612d425e851303ca0b0c00282c70f921f3424281db0ac60cdc28c86070f96112416581b50f9e05cc21b82890249121621585cf083e03a4240c16f03a20a1c19b447388e610ac20f85d1044203a2239c42b083e171c2e48473041616ca23ac6331a95079613381e48413082419b44738b4e03a219bc611022108fe1d38459066d08e611f823918b907ee5dd8bc107aa2ed20fcc4330bd90796111858b03f104be0fd812e83c307840f2843088d3167c07444638ae61c0a1e1c5090be104361c1810c876b0ed41e180a4871f0c344de814384be050a0e6c50103990a661c78298889b18a410385b2877f06cc34840c58b8603141df8524887703941fe80f4886b131469e442989fa182a05cc03d029602e40d8c111022e348205cc03d036202e4051417d84b605f2212c48b0766044a0e2c491038910761ba82ec8837049408f825f0c990fe6034837d090d02a62b285b7015101f60ca807c87ef15c42b58cd88103007404084e687df032c5cd432b8aea0caa123c511048d0fa6214868287cb032c06980cf17350f8e0518041015508163488205051a039210cc19504310f860ca8d72878f032c0698bd086ef0dcc1bb83f8878b032c069856b17c90eee06580d317410ee61a383ec874b1134166439199a607b46164385835233aa1c0c0cb01a62f721bfc0cb01a62f2a119c1db043a0442096c0db08ba04b20afc6210a1a151a0a3c1470cf61d14119857902bd0dae319824b0bd21aaa1b2c515145d07fe30d864f03fd04be2318259025d0d6615182af037107be5a681ef16a10d5629088950a490d3e20e8112868709fc09c433f83e20f643e64039800a047416386d50fca1e943c780fb17ea00e45f641558ad215dc596412b82aa118c033812a866f104416583e082a713a451940ef9ade03ba0a4c5cb022504b62bf812c8107054c1d28083090a05220a0c1130282100417d40b381f61204059430d8e72355a17ac3bb022501b61df806c84d3002401e82b304d201d2170c573066d07362b981cc85bf034c0688bf885bb156c6d441158b5a057408a809280830ee402042d79626033459342d196420c0c59142c19632127458b42b5855a2c84591830316510ab6321829f860e0c2c631429b81d212540724299870a044a141cab3182d09d64698c1f185e0f745d0426d87aa323a132cba5019a30ea11fc4cd188e0f645d3423989ca312a10fc0cb17c9086e1eb8c8a84030f1c20583f683f719dc0af41ef847608dc5a741d5968e2d2c21c8b4283a7052c07340298416101416282f902e2001c01481d30d0613bc2d841d3884e16c20c1c4fb06f61a6c19c417f82fe060c088413f88ea09b409f41cd886634120e3c0d3187102463f484d6805b024401641c58122133a0e1c0910c8106ae048837e8317024420d417d81220d620bdc091038905e6048836482a302441a1414181220e4209ec09105ad04ee04883e2827302442fe40498122012208bc091047d045604884c68227024425c411181220b02086c355021a00041a0410d86220d5416f410b81220d6c17182db00020c541898311032e09d40ae84b908d2148429381d70c9101b603683e481ff134416840e38296251c06fc0e7043e03d2063c1690b0e2e72061c35b0b5a000416f40c186b6142c29040bf83261ae205ec5050471027e115897c813b1b6c098409b87a2271204ac195086102460488aa7019a28c2049c35b05bd024606980cb148501fe0d4824480fb14140c6406989fe33d202ec4271a99016e0b881cd02e5015e2848d4e808b05fc0d6816e808307640634039846e2fba019c20d03be07d2010c47f0bbe186c3a88600803f007c603869f1961007e00f8cbb0872302200fc4350866302a00ac2c71af9004e00f80df0042004c0aa815902a620ac391877f002a024c003401582aa004c0a9801f02b220ac01588a7004202f405d88af0efe1c8c03f84af095a0a7c14d84a30022005445b80450dc600e402b80410065015e18686d11b0205ea01cc21f09b200e402b8563116622c429582e7070101160a981550026004400f80210e4622bc0ac882b0056229c25784ad05363504366805d1162016c02288bb0b32169c45c84e10b8101760aa81530efe0564555882a80af1dfc26c805680b71b346a0801302aa054c455801f02b2)) (q (ReplayFast.packedGroup 6 0x1c6c00140838af2020a085c4fd19fd00ce20980328213140c19541078a020b82082c29f05a10406284828481b70b1c2874027804e036a00cc4eb003103ee27f838881df15dc1fb40e78a16042a06ec21d0685036e2338424816b15b405a40d98b8a163c13381c0818b16c424985ae816706142e684f281330ea43238068812f2ffc293409180560392041c1fb07b20f7463340758c1a17ca039c1dd0e1d019e2fb848d0be501465fd804b81a603345cc402182b2103401040038c0e163c31b82231142000a009c1490ac5000e303858f0c6e088c28485790bb21ae429183bd1a620b1c0028003058a0b0c048805100ea048424d8291010617dc304836d0226112c02584090856109c2e380f703a6043c074866700e6157c06281110022004c1248067025e1fc440187ff100e1df41ae845d08fa0e8406d829d0e49019e3c587910f1a1e143c4863508b617fc23e83a100cd020e02886b91a620b1c03a82910936142430385230b1e0ef416280910586000c31b822304b604442b0855f03b607740418393006e169c23440758a12181c2f983c308ce123c08c844a80a3181c2c786b90a12148c1de8d31058a024431b83bd0a12181c07580e7085601442f983c304b605f423385610abe044c222807480a3088c14585a702a63694028855b0c5d024620f808507861694332408588ce12240894083884e0c9a03ac563054e0902028c5090c0e0144222848d0be601ae12d8d2e80a312d41e188490c4605f46d28561030213d201cc24f04160cd42778038809f081c1018110807310142d840358bca14da019c0dd04260f7c07786e8804f12d425e830e80430ebc37b401983b6006429685628033076c2b1822700a200642cb85d100d6082c059401f847a17ca00cc2270846175410581db0ac6009c11384230baa01ac01984b30a0e006431e80e5003e15341468097027a19ba00fc2c5058e02641cb401980660b1411384230baa076c2b1802700d601442328353003212cc229851d0586108401a80210736147400283d103260b0c16282c703b605d408881390492048c0b98645029e178401c809100ea10dc00f832906020bfc18180830ffe1d8c3c487a10c6a013c22b4083858e0cc40648c0c80eb0b0c40487e50f1e202c3fe87a501b2177c24180fb028d01ae2d3853d02e500862838579044e108c2ea803500d6000c002807506a60b14163852b0736044409c81890492048c452820b072e053c0488021010a127c25087fd0f4a1d9c06c8082810b0b0c16381d5086e055c1a68bde8067009c28e8423058a0b0c21080031101008616380850b320e9c01985a902d6004c010829701b2115408086fd0e9a18143e2827b101903663f28277101500ce1d382c7010a036431a845f0066181414a82930e921d3437e86a502021f3c09f81f482030b0c16282c7086e0c0400f40d9901a1f6c3e887e7101209e410681df0bd207fa019c45f00661d7c3c1804f033100ce12886050e861d2461986a50c3e1f4c01987dc81231f2c3fc879f0fee1f8408387d6804302443c0878f0f221e343c9878304aa11540104091874e1184048804f0332201c406840d08e902463b4875f0eca1dac12c802080d702443c28101009e1d8201ac00308e22202013c2c303b6158c28380510a9e149c06c80270252165a013c2270006062416182c7020a17442eb8109006a113425e8027022201ac13740d9844e000c0c48011068e0b0c16282c702ea16d407e81110492097c0968597020a175c0848035097a1024013804b02c210d406c87770f921e1435387ea81b3165c161812b01b2058c0da80cd195106d616283d719720c0c666416387ba058a06cc7cd0f1603643bd4163858606d40b18c21067e32920dac2c3058a306c19f8c9e82c70b0c16384e30e2a1a1c1928275183a06d45c0412b85860b14163816302562de45e48bc717962e9c1ba85050ad2231a095c163058a0b1c0958bd317c22f7c5be8543036b0dd43fd412b858a0b1c181830914722f3c5e88ba90a0a0f5467c878b100610bc219812a82c70b0c1628bcd17ae0c0c5f5412d858604a6236859482031e140cc87f0816716cc2e8405180a20984059822703b6044407ec27f06c102ce028826102e208840e1816e80a301440da80b30c1e044a059c1b50a260b0c28c805102520404059851b03ca181c07e8c691842312465782370f6a1f1c0b187aa81fb06d402880b30a26000c16282c3064e04b401b81dd0c0e07bc2ea870f0c4e0cdc09480fd0a32146c0f2800509aa05c414382890a9a122c09281570f861f3c3d987f70f7a20043d2880b037a094c10883a708b210440df412d80a206d42bc8513058614640948101016603f40f282c5025a07cc0f581bb058107ae23b82c303d6034c59841eb85860b140bb83070f621ea43d78ab5156e07ac11f41f381a632920f7c22904420a6a0dac051016606d42eb41298b1211bc1f3410180a202cc0da85d7020204a20dac22102e104a6028860f0226181c30885630a26079407e80b30a3607bc00284d5058e175419b86270252070c144854d0916049436a87f705962002094c05102e202ce11381db0252175419b8563036a02cc0b941ef83de07cc0b187cd05961f2a0f9c7bb05961ee20f7c7b105961eba0ddc2c3058a0c1c1858c1a82af0b0c16282c7086e0c0c00f413f8f9e) (ReplayFast.packedGroup 6 0xfc014403384d60f94019873f0a0a06d46a4403384d6040c01883e5006602d401c8b73062e04d45a08043014e052c5b786f516ea042411181a107c504d628287070dae00c437a8b75046e04241928d73034206045b7410387ca09ac01980b50a0a040a05ac3171af6032c01c8d37056e2f9c07a8205027a0adc01f85050e0e134c32e8ce90dae129c1a3816317c604645bd814b01c603941f9840103fa168405a85b517d20c6409a8140823310a41bd81a9028a03ea081c1b516cd00ce12b826b1b2e05dc28280cb17961c0c096821b061619446878cf30696040a00ec01d0066046212bc31705b906660a583e282fb0d14017827a81e303345e2402f81e200ba018c34d0a0a05f2017c19904ae012c0178345058a26a41a78031065a0b144d48cec869f00c41a7432d866e0cb21a7c50518262d6419881b48333095c025802f068a30d416289a9068a2d541a681071a623112017c34518ce0d1412b8bfb058a00bc4d48b5e805f0d1460b834d069e2e340178c8909fa086c61d8199066d0d3e1a68345182e30ec0ca808700c232221a2c0d305320c5e07883168687032c5f443418aea15dc656432d869a141426980ad0d7e0dbc69d8662863b065404c418f832a063a18bc0d300620cdc6bd825700960c5c282826a862f0b144d480cb062e2d220dac70d1b5e191c0da4031849e0cd410580310c7d066618e85d3008a1abc19683410a3d05f60cc817c868305e402a433f858a0cf66988b74866f1bd44f9427984f203ba198c451195615c4633432d809e05fc0b8432b99d634140d085a2865314142818c848643141419041278a16049a190c3210c3213fc66442a185422ee2192c4fb06490c9e0d48108864b08dc1c243218a06186201ac37b0db61c7c01a8428835f04440d78160840308dc1f04103823208040814317869a086a116c5050a023112047c22d042e023a0e4c1c906c9020e1648082809b0d6c02642bb83e20aea13cc57704f10c5628486b0854b0a94226423b887208ec4be41838352060a03fc37b00fd0c46672807c861f340c0984309870e33f2180c235009502ee05d80a28407080c025423f8d7608fc38242ff8086092210dc4a709a507ee1b982c0810707ec041821a85eb0c34238838e82fb14140be42e1868e0a2a0d3c14b034d0b760658b1485a30334589414d808611140a6811e85831c1468286c507960bc215fc0cb187504d62208134856b2f74153c0cb18f50a865ae823119010a7e2de829d8d2e113a077c0ef0bf10a6e0ff8207840e012a128c251009501ee2a9836900f5094e069825280f70c8403d429981962f7214ac0d304d50a4e28486b90d620d1c2a78668852310a4644428f819a2ef20f5c50503d5085610a8b8c851b362c638428b99ee04c2144c5090006181c5158520850b07ac64a427f8a9e23420f5c1eb0ade263a13dcc7b019a2ee20c8c505032109e62b78569193109460688250802b002c00a427781962e8213ac1e700e109c61358c3a84df032c5e8426b81962eaa134c0db17f9099e0698c3684c30d6c1f6425981a2080a12bc0d1040d09562b7857718f1094e0658b7a84a3033c63840d986e62762058c1ed0d69006e28284d30d2e1c0c37c865102ee0c1c00d83771b5e107405840c38b8a0362050c07904160afc0618499014109360d68d14817f043c11580be84971b14227421382ee1a143898213023107d60b18545053207d2096c67f025909261618d1a847f0f2416740bf80060f4405f423983da0aaa076c3731385012e02580ec84530dcc4dc4227858614b2100c033003906060c9815282770dbc10040bf92c235cc1a380be81db0fbc5fd40e981d205d407640d98b5e031419680788027171467380130632145c1ff8181044e04ec06c401399f6339c248831502de1cbc27b81d10a7e0edc009813b06ce0b6a113c04f02220a3c0b9422382de05c40d081fd048a02d41b78d50843f0fd4563405d80b20174079421d862a093a0fbc30503b5070606c81f70381084e2bd84e6841b0b1c356420984161b82100c6b705ba16d42ce41cf88f208020d5c0d3043d0576244834e821b03345e140eb86e6095a073c31107060bda061c40501d503061db83c10185013628580c102ba1494135804c81bf037c0754085808e021404bc50b008e05441a040858a160d7c1ab8085035501be03780968127142c073835b021a062c0ae833d00020bcc04941a79aae010c48f80a5039e069a0a4c5770291081e067820381922eea0ffc0cd01a603445cc41f383e630ea0fac2f705f6100417a41f3819e2fda0f7c3a9016f065434389e480ab02dc13440178d321a4c32c86bf1a1e0154166801702c907ae1fa872a83cb33b45af41df8802122c17d41dd8ada140438641db87aa0a820eac5ab0cd60bea0e2c3751371070e2b88702837f0c144d341bd87b60c0416741bb914606d63a3807c8333129c0ba869902de068403e417d869a16ec45141578012055a0b5c0430155056e2b683a882a7056c0b1836f02a5058e283852e82c305fc0b74157858e279a0a9c3470261053e685808c829315a42b98c9a828f05d41a2413f8bea044209cc7170a6904be1e88003047104b60f68118825716442cb84231b4904a62ed80ea82472d040ca8b828243082c07540f180161cec18b80f1038a0bda078c0f119f904660bb8166821f))) (q (q (ReplayFast.packedGroup 6 0x6dc25d8a4f0c8a010c0a580a3015607641b789d7024900966328c831902076c0fb8303164a18c463e4019833207fa002c1b70976293c322800f0a1214b43038019000a00940a580a30156076408b80490be601b429d812b11420c52039c0d3001e04d403a863b01ce30dc63a807318ee029c0718c6307aa15a463187030e1a258405b834716b603f463982bb176d03f63578509049a145c088813d0c1a149a071cc6307aa15a44b0811b069a03445ad804b01422c8c07182ac814f15a43388b5b014a2eda039c07501a6039c61b863b04ae003c0358c63014e000c1e8850904aa258405f83470086037c33685e700e60af2073c0d300ea337c31d805f03f5029e3578045808a001c089407581a604d412b8c3918de31fc27f8075190215a4269870d0d7e029c63283d512c20ae41a38b2501ca02dc02a8b5c814f32042b487031a1e19c41504075987231fc27f800f00060f440358c6500ea1abc02280a70d76039c0038b2481cf194c36283050173088c17740a785720b3c5928303041231f203ac00307a2320c2b7822f05be037c63e406b955a003a02fc3cd079e042a00cc10f0c0e02e4035815f0b22157400c4025836e12ec52786450a121abc0af86210049011608780a7055e0902012c55f0466045c03a4007808a039c021802502960284003811d026e2ffc02f40e7847a045c027835080db1424462855b0c6217bc291806d0a41039602283bf027d019e284805700ce17cc0b981b30c5d038e12685091a6e0efc03181170222199c03a406f8c0e000c0218509058619c400382d900de1ae4336814d03ae067c08082a3047a0e7a06fc6070a12093406e817302e206cc0c28117073e212206ec60709e2045c02b40b98a12043c30380dd00d6148c2ad812a803f183400f40a7821e181c12080a70a12043c12e85dc814f1834087825b0e3902860228043029617d41df81b080c7052c03189bc8047052c011409f836e12ec38880b881230b1c26b408387a2000c041407798d613fc61a4063844a045a020c03116bd00be60c8c4516ca00c4642402b845a0ca461c402989f613fc62240278296010c0b580a3008205ba011c079066a08940d68188801f00ac0538091001e303c0f9800f00560284007802b0122049c02582b50026323c11d8c8c801f00ac048800f1776004c0118bdc801f024415f802b0086350c053827700ee0cbc015802f0122029c021862d058a27cc013814b0052003c115806280ef024403b82a6812307fc01580a70086350c13b80cd0056024402180a701a62efc5e18bb9178a10cc04f8028804f00ac0be86710612037c01582f705f20c24338804302fa052c1df824f044a0abc0948125004e062c16d40df8626037c17980e281bf0b140d3409183fe01de0158023871a0bdc36782bd00460e3417b86bd01ce0572015c0911b3a07fc12b8077012200ac6ce40a583e21ad2015c09104ce024412880a504ae00ac06f40a584ae024435082cd014a03345ea8bd9176e2f3c30b823703f1029616e8091814a024410340a583fe024612b809100ef229403b40918122029412b802b04e203940e3402b836e18c401540e5819a2eb45d9822917610296052825700ee037a048c091114a024407281b70c62095c01540e58122029645280de8123024412b83210086052c03b89f301be092415a80e501fa10b406c832b050608dc05240fd8296010c12189bc81cb010c15a814b017627cc69b80e50dc20684092842d014a042406c8c88814b036466b409184ae03f403bc6af0086052c089820b066a09dc090817f0122100c052839507e20ecc2248077028503f6186804304ae27cc06f8249019a034c14181d3178502ee0d680ba81bf052c021825701be065c4de8143023e04cc07e430d861a0824089430d84ae03340698bc3177e074e5e28229177103961268173097618c4021814b01be065c092402b836e12ec5278645061a0114021814b024a028c072802b03a50c3652781b70086125c0ec86248333293c0db80430ce20bfc0cc43078aee15cc64b42f58aee15cc62242dd819a2f6a09cc1390e090b560bb8dae859b15bc2b98cbc8507322464b8bbf187e31ac64883d707590a0606980cb17c509de012811284eb2d7c05b8c3a84bf0e8c64785671915095e367850b1aed092e20a870504962cda121c11f04be03f607e8242824b0494260811e849f090c379419781ca112425a80e28287052c02189bd0286047a06fc4b3097a101c06f41138296082c09082250875024e0498ce681cf011c163800701ce0bec17b83fb08020b542a4811282bb0b1c021814b001e0ed421f815c818316b40cb804d01820e720e0c17502d903962448449097a101a032c5170381018e216832a801f355c007814b007a26f4186825f00c6090c14080a280b70c141be8064804b082c03c833501ca016c0128205029606e2072c20b066a0094072422387e603a20fec3b9059903a610580e90669077e4c7844e830333a436b811882c70b0c17a814b0086106c1c782db097e0fc40d34145868e01520a0c5770c25030e10580c2826b0eec141410386fa234205ac3070cf900ce127840504160fa2014c9bd0296077c224846b0239004e13b83e504d6141412b80330aea00a419b8aad0746004c26481770e7e0cfc0ca8274805315d419b8029067e00c437a83408053) (ReplayFast.packedGroup 6 0x31fc0ea855b0a0e23140d08355031a0d1c00b402382fa017459240078026003c0358029065200740118c7b16be001c10e89f30369008e0788329019a15cc02b8bb8801f00740358013005200ec0118b27001e2eec064805517f5003e06d8c890352323c0078b5f01260654057818d18ce09d434a8699002e056c32d8659068e32340448053063603e404b8bfa804701ac0148013003a03c401181ff00ab0adc285817a804715cc0688039004609a415b806e804706a415b831d169e2d8c122836f00c1007603580130052019c281805500c605f40368c8718f62c9c0bb807118ce0c2c0118c8d13e602a410d84d30e1a0ec41a586550d0e0072038c73f040501b6009806b00ce018c281806d00e20a3c164817d02ee0c2c0668bb900462f0c0ee8463039a041c32b86f906e20de41a5808080e305f4168406d802601540368d1080ab004c035805500cd01be0a88061810a0bea02ac50300c605f402a8c8718f62d7c5938177032a228c03882d50d0a17ac36c8061052101560668b450a0615cc02a82d5036a31f202ac17d00aa2c92036c0d10e7e012a035c01304c9019e014801301e2323a009c25300260a54014806701b60a02033c32701a60d0a01dc273030e1b8418f80e1007613d40ab86fa80c70b14356402980521bd4146405d865e05f45908031161d015e0da8b4480ab0cbc0be8505036a2c3a027c50906f606a4149819300d2021c34a83470e2e09fc3364049830e01743704045801a00fc2a9836900f60c8c1f582e2805300a41e34043803e06ba019c621054a007c0bf84db035d007e284801e8053091c00940259902269c63240138196034c0098bdc804700e4019401b9922006c595401996ba06543a98dae801f00a42818c96800b001437a800e800f32840098c66800b095c00c8007004631c40228c3b18f6141460b8a4f02ea003c0db8c8d1a32319c0028c8b04f216f438687050db21a1c38581650326054c13e8c868047001c00c8257004a313c4528c531822293c0ba81b7001e317c0118c47000a31740f681670d021a1468780cf0d8a1afc0e1804b0666010c0a5809f18b218c41f14025800e22940124045914a001a012c025000e293c0ba801904ae01140028279009e0124007404f8a0a08e46d78b708093033c04f804a804b001c00c8257184a22946138505001e30c40a08023183e070c6798025019e027c5f940258e0a1cb45a9834d0cc6137446382fd05ce04ec615402383320f92003c01904ae003c09a8025000e30ec6448c7118f613f41b98aad18ce015c5af804f004600f46458049068e03f41598c87164e041414e821280930dcc36e828b061e1b4c2be82fd060a343c0b38147164d00f600186b907a20b82011c3730e6602b434b8347089e0acc5934007804a006412b8023000e15ac01e8cb8800f006409a802304ae009465b8cb109fa313c007804916d2015465c8063196a033c096804b000e2cca031ccb109fa013c00785090d5e093428b80fd02221834291820b066a13ac2d880c507fa05e2024ccb109fa07ba011c01904d6009400c813504ae01ac0228639009215ac02a8ca919a60dcc02b8b71009e0dcc0078063199a03b41a382b300460f92031c0fd04120d1c59d8305061d015e05b834d0139015612b803d0049013e0c9819b033a013c52540498c7200f40248391066a05d4155404980f2003c0d081ad19d6018c180404584ae006414c403d8d5e01140074025803204d412b800f004a30ec6448c7118f613f41b9803d04f2000c30383d100d6319c07f828b16be0d1c35c8193033a012406f8a4b1a5e019a024c00307a232241b989cb190d00f663d8c8906e613f401e8c6701d6134c0568b5f0d2e0d1c2278b2700aa039201ecc7b1912003c3388b5f007a322c0528bba807b00f4644402580320094137403d89fa009a012c01904ae009462d8c5318be13f41b98571007a311c07584d316ae1a5c2278b1f01ca0514463403d8032009462f857104ae314c62d867101b210b40b183e4804b006409a8257001e012431c8025007a09e4386868700ae0f94269869700e601b403a806f014e334c665812d01422ce2053c0f709a61a5c38386d70bb20dcc06c86dd089e11541a482cb05d2102c23c843d0dda0284051c9eb13da1aca03ac24d01962f8c031c06301b101b6653806d01b20934031c42d00c501ce0218b6f16ce0dcc06c844f085a2c440a580bb00c5015e0ca816903da0e440758ca8807b009412b8019026a012431c800f0a12000c1e880570ae20cc466a837301fe0a2c5b98347007a1ae4336819303ae06740f080730096043c11a86ff1a5e070403840738006037c06e8ccf0842179c181898480af003c1f2800307a2037c269802700ae01b4037c6bf045e0ae40508b3680db329400d80a11661015e5b3822f16d9009e3838ce90c0e063c6d7807d045605d40d0805702d9009612b8019026a012431c802507ca09e433882ff004e06841888d488093003c6608cc50ae2012465087330d7e01b466181ed0d6a2dac1f280a1166a103c5ee406d998213fc00183d1045e32fc06f80be809333142b88cc10ce22dac01280b119850096007806f07c9006612b80d300e600144528279003231bc0248c36803300140db82790032009461a8c411886076c0fb8303163a18c461e4025836e0094024c1ff0a0a)) (q (ReplayFast.packedGroup 6 0xe041ba801d09a215c42ba81e7006200e426c8631001a06840c88d23017a068c34a845508f6085c362865b00a210f414b82f105da1bbc010403983ce15d406980cb078a2f8c1ba803d06061bc44e286c707a233a400180fb0bf500c66538341007200c200ec0070002009c067838106ea034c065801d0c72105402481870dc218c414381b903a2072c27a82fd14760d1c69a820917d22f9c5f1807f1755012662c8ccb064a0172022c1870b8a03ca01ecc59009e334201cc04f188d00c62bb856b1951009e06d8026805308240244027803a000400880070196034c0ab8b4917562f8c00ac19500290076005837e802b01a401883f90d2a1a4c18187171a1e040c0b4816504220722009c05f18d5003e632805518d5003662c820918bd002e161800f0026002c5c68d31082d002e0078013171a0004007801300160b0c0068b8b01a2012c5c282d30e061c1c6878ce91ab606ec59f400d801600341074013801e0004005801500260b0c2688d5b155a27cc00e8555032a079200ec2f51875005600780130002002c0068007003a1cfc30a8014803b0064066827b0a0a2e9200ccc3b0a0a31ea00ac70719d2006461c40138046003e0008007002a0074069822700162e1c0078aad0025003e5c984fd06e60b0c383802919d2012c6ad8b4102461ad4007855503da2e5c0138b9480532e4c27e87070dae0b0c3a08d31172d0076113800700020054069800b05860f9439f86390c2a15d40f181e7003a025419e401d9a6217ea00ac3e50002034c00a8298801b011c08a4001801a0854003801d06ea0004006802905ae0c1411689c503be0f4400d89f307922eec03280d501ae0eac26440298002001c00e8375001a00a401c403b98760f54620403986ea2c9c58e805b0a0a0b040aa8555005f064c01e40018002003400b4029860a020c4e2401d801a007406d827a803b0004006829b000e0184017803b060a00e4014801d041a0114026401d93e6134c34b801c807300e400d804d00a6018a01dc20d18c900be00384f900ee0c1401780290122015a00ec01d007500a617280030052026a017c30509f200e402b8047005e195c0338c891926018c0df86bb0d8a02e2033c37d09f627141368c9a80c7322464981f7192900e618282e50052113c3618cf303fa00e2030c20d1649011663d85731909006e0a4825e8003001c006829b00360184161852d000100d607881c5021900061ba82c300c634c4325804500ce322461d8c8f0352000401a864700fa1cfc5af4001858634c402280670c960002033c64b00d6019a022c2c31a6227cc32580450003000464440458c960112035c05f060d019e1ba8055016a030c6484063964e2cac02f805480c3003413d850b0e79015e63f84fb190901162698697019a01141be8bbe808b3684086402986de110c33c401b800e003414d8029155a006c12f8c8f0a0200041138c8880031c1c30a865d19d21b5c00081191875006e55680070052003414d8227065e00ac1ba814900aa30fc02b801b008a2d840ca855480b72c740f58b2e80af18ec142405589fa0b02014c00d0536001c172805504f6011c014405584c209ea009c577083100361298007052a015c06983750026032c0068be90aea015411b85750196141426981091ae61a5c0d0819300b6329c2278b3880b7141426986d902a6092c5e5400d800e0a5402b80130196034c5f485750196141430a8201001a2d22009c0070536004c14a805701a60dd407b85d90196016c03080cb03c6079c2188193007a2f2a030c50506ea231c38684d312a63414330869708f2115420e843d00a210341d386ed02b2028c359844f157d01760d4850506ea231c38680d9070a198422a808e80b734640278be280af034c065820d17b9015639983250d2e32b400e8b3c809b0c1426986970caa02e2009c253000e004c06580d3009a0dd40d581ed175614145e58b15060a0a7c187834b06920154342816702ea0cd45f34055860a1a5c32a86bf0db20bac0de82b905520fcc23c81cf01d21bac5798af50d65013606980cb009a2f72029c98f0039004e003804d053603dc16182950196034c0d58bdd14a614141ba81ed058634c402980130d0a16f40b48167032a05d419a8b728027197c36c8131055211545a480af00260146046808b034a085a026c253009a001c02883a3052a032c0698bcb162a016c06d8be280a72c4459e80138a06004a028c04d0536001c0d5805106c607b41f6834708860dbc06580d3162a014c2528b6680a70654063405187da0d1c221836f01a6311c2528b1e809b001c172829b008e0984014c0290181008e011805080830bb44e286c507a21c140018718807731ac644821f192900e66408c7b037e3192018c37d0352053c034402f860a1b2c36083a5089d00a62d6804d0abe156c29f849680470f9412c401d86fa113a007c5030431001e09a8007001e0a32009c219032a345a007c3c7000f004c10a806b00260b14014801d001e001c63d8c8f0072323403f852d1911001e009806b001e001c00e817d004603345dc843300720adc69b8bc301ea060c1028bbf027a07d2011c013005203c200bcd1118cd001e007801d00d6004c0148007002e010463d4017805e0b1401c8017086600c45b181830a5a2d8200bc329005e0b2401180390ae62d740ca80991496) (q (ReplayFast.packedGroup 4 0x8fc167802b07a2000c01285050075004e181841d04f500460668507008e055c5d28017168a1c442fa81af00221b2c2618bbd030e016410482fd1ad62f0a008c0b70a062f14223823d0c1a17da007c9f309a5002600680070016000400882e5003a08343398399001e004c00f8c8918f6005461d8009007e26a40d487c106b2008401186c70de20bb464382fd030e1b8428b802d006d008e32e8180804327cc0278278803f134406683cf079a16e45dc400f801a001c172820d0ce6002c000800f003e322463d84fd09a6105434b8c8705da061c31882fd034213d42a78138803f0b9433980cd177201545df400f800e0b94339800f18cd004e632801318cd00760068022802b322461d801516bd00360038027019e012c06980cb0016000400e8bdd06ea00842b881e303ce00c400f84d9030e156c014800d0d9210c401789f2803f15c428380d30e2217d40d78039007a13246678621003d00f63088303138627141a383d10a4e098c2cb403981de00cc1d1403186820cc4310839b0bea010a010c0070002002c01380cb01a600745ee83750a0e2f2c01081870dc218c42ad805901e60a1c17e8221035e00a430885210a460d1c09e8a3b051218aa010c0cb01a62f745e58be1060610544e2862b0a0a04ba00ec007004e033c069800b0002) (ReplayFast.packedGroup 3 0x28135000208541298001801a001c0058001001200740088c67002631ec00c83750006061c2ad802900b21b2417e80411919000e61d8507190e0c0c20a82ed138a1b1c34b83d119d21b5c19c8003191e006c00785eb007a0e6c0c881a102c1000e001803304f1004e6338507008e055c00986c10986321c0c386310ab6016419d8354802730ec5af819517761a1c13a81690462140c0f48c8b0562323a008c00900020074283800d000e002c0668011002e004c5de81870dc218c42ad802900b20a1c0598045035e1844291813d051200d413d40138606004c36186c519e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18981 : (runProg 6 (evenMask 217) (s18981,get4 s18981 0) p18981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h82 h83 h85 h89 h105 h114 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s18981 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 (R u75 Z1394 75) 83),Z6061,(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨(R u75 Z2233 75),Z7445,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3181⟩,⟨⟨Z308,Z4936,Z308,Z308⟩,⟨(R u96 Z1600 96),(R Z6396 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R Z7709 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3489⟩,⟨⟨Z628,Z5237,Z628,Z628⟩,⟨Z1820,Z6668,Z1820,Z1820⟩,(R u49 Z2698 49),Z3764⟩,⟨⟨(R u83 Z1022 83),Z5649,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z2002,(R Z7085 u82 82),Z2002,Z2002⟩,Z2959,Z4140⟩⟩,⟨⟨⟨Z179,Z4744,Z179,Z179⟩,⟨(R u96 Z1446 96),Z6156,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),(R Z7525 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3248⟩,⟨⟨Z346,Z5028,Z346,Z346⟩,⟨(R u32 Z1642 32),(R Z6497 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2459 48),(R Z7741 u105 105),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3533⟩,⟨⟨(R Z667 u73 73),Z5293,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1856,(R Z6829 u89 89),Z1856,Z1856⟩,(R u118 (R Z2781 u114 114) 118),Z3828⟩,⟨⟨Z1148,Z5748,Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R (R (R Z7208 u74 74) u82 82) u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3023 u51 51),Z4224⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4779,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6205 u74 74) u105 105),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2331,(R (R Z7640 u85 85) u89 89),Z2331,Z2331⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z392,Z5143,Z392,Z392⟩,⟨(R u96 Z1658 96),Z6548,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R Z7799 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3641⟩,⟨⟨Z721,Z5411,Z721,Z721⟩,⟨Z1920,(R Z6894 u105 105),Z1920,Z1920⟩,Z2829,Z3869⟩,⟨⟨(R u32 Z1215 32),Z5831,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R (R Z7245 u74 74) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3077,Z4392⟩⟩,⟨⟨⟨Z283,Z4916,Z283,Z283⟩,⟨(R u96 Z1549 96),Z6328,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),(R (R Z7672 u85 85) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3390⟩,⟨⟨(R u75 Z548 75),Z5206,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R Z1762 u114 114),Z6616,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2648,Z3677⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5543,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1959,(R Z6988 u89 89),Z1959,Z1959⟩,(R u118 Z2879 118),Z4012⟩,⟨⟨Z1258,(R Z5964 u74 74),Z1258,Z1258⟩,⟨Z2162,(R (R Z7272 u74 74) u105 105),Z2162,Z2162⟩,Z3112,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4704,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u75 Z1405 75),Z6068,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2242,(R Z7454 u105 105),Z2242,Z2242⟩,Z3190⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4958,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1604 96),(R (R Z6449 u85 85) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),(R (R Z7714 u89 89) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3508⟩,⟨⟨(R u9 Z637 9),Z5253,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1830,Z6708,Z1830,Z1830⟩,(R u118 (R u113 Z2712 113) 118),Z3771⟩,⟨⟨(R Z1041 u82 82),Z5715,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2014,(R Z7119 u89 89),Z2014,Z2014⟩,Z2984,Z4160⟩⟩,⟨⟨⟨Z183,Z4749,Z183,Z183⟩,⟨(R u96 Z1458 96),(R (R Z6177 u74 74) u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R Z7545 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3255⟩,⟨⟨(R Z351 u67 67),Z5058,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1646 96),(R (R Z6508 u89 89) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2464 48),(R Z7751 u105 105),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3613⟩,⟨⟨Z678,Z5305,Z678,Z678⟩,⟨Z1866,(R Z6833 u89 89),Z1866,Z1866⟩,(R u118 (R Z2786 u114 114) 118),Z3832⟩,⟨⟨Z1164,Z5765,Z1164,Z1164⟩,⟨(R u48 Z2044 48),(R (R Z7229 u74 74) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3035,Z4264⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4875,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1519,(R Z6221 u74 74),Z1519,Z1519⟩,⟨(R Z2342 u105 105),(R Z7646 u85 85),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3333⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5171,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1712,Z6568,Z1712,Z1712⟩,⟨(R u112 Z2483 112),Z7814,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3649⟩,⟨⟨(R Z749 u11 11),Z5430,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1925,(R (R Z6910 u74 74) u105 105),Z1925,Z1925⟩,(R Z2836 u115 115),Z3876⟩,⟨⟨(R u32 Z1221 32),Z5836,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u9 Z2093 9),(R Z7249 u74 74),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3088,Z4432⟩⟩,⟨⟨⟨Z287,Z4923,Z287,Z287⟩,⟨(R u96 Z1559 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R Z7691 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3397⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5214,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6628,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2671,Z3715⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5558,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u118 Z1969 118),(R Z7002 u105 105),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u49 Z2901 49),Z4044⟩,⟨⟨Z1307,Z6000,Z1307,Z1307⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z7277 u74 74) u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3121,Z4556⟩⟩⟩,⟨⟨⟨⟨Z141,Z4734,Z141,Z141⟩,⟨(R u32 Z1424 32),Z6088,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),(R (R (R Z7505 u82 82) u85 85) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u118 Z3202 118)⟩,⟨⟨Z328,Z4969,Z328,Z328⟩,⟨(R u96 Z1608 96),(R Z6460 u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),(R Z7719 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3515⟩,⟨⟨Z652,Z5263,Z652,Z652⟩,⟨Z1845,(R Z6724 u105 105),Z1845,Z1845⟩,(R u113 Z2724 113),Z3794⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5727,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2021,(R Z7127 u89 89),Z2021,Z2021⟩,(R (R Z2994 u114 114) u121 121),Z4184⟩⟩,⟨⟨⟨Z187,Z4770,Z187,Z187⟩,⟨Z1481,(R (R Z6190 u74 74) u89 89),Z1481,Z1481⟩,⟨Z2309,(R (R Z7550 u82 82) u105 105),Z2309,Z2309⟩,Z3264⟩,⟨⟨Z377,Z5065,Z377,Z377⟩,⟨(R u96 Z1650 96),(R Z6528 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R Z7769 u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3617⟩,⟨⟨Z697,Z5368,Z697,Z697⟩,⟨Z1873,(R Z6841 u105 105),Z1873,Z1873⟩,Z2797,Z3855⟩,⟨⟨Z1184,Z5782,Z1184,Z1184⟩,⟨(R u48 Z2050 48),(R (R Z7236 u74 74) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3049 u115 115) u121 121),Z4288⟩⟩,⟨⟨⟨Z267,Z4905,Z267,Z267⟩,⟨(R u32 Z1523 32),(R Z6306 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2347 u105 105),(R Z7659 u85 85),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3351⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5186,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6588,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2499 49),(R Z7822 u105 105),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3660⟩,⟨⟨Z777,Z5487,Z777,Z777⟩,⟨(R Z1948 u54 54),Z6945,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2846,Z3880⟩,⟨⟨(R u96 Z1236 96),Z5866,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,(R (R Z7258 u74 74) u105 105),Z2136,Z2136⟩,Z3100,Z4464⟩⟩,⟨⟨⟨Z291,Z4928,Z291,Z291⟩,⟨Z1572,(R Z6365 u82 82),Z1572,Z1572⟩,⟨(R u112 Z2387 112),(R (R Z7698 u89 89) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3437⟩,⟨⟨(R Z590 u11 11),Z5220,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6644 u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z2675 u114 114) u115 115),Z3739⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5564,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1981,(R Z7019 u105 105),Z1981,Z1981⟩,(R u49 Z2908 49),Z4064⟩,⟨⟨Z1327,Z6014,Z1327,Z1327⟩,⟨(R Z2188 u74 74),(R Z7403 u82 82),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R Z3152 u121 121),Z4584⟩⟩⟩,⟨⟨⟨⟨Z161,Z4738,Z161,Z161⟩,⟨(R u32 Z1432 32),Z6132,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3228⟩,⟨⟨Z335,Z4980,Z335,Z335⟩,⟨(R u32 Z1634 32),(R Z6480 u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2436 112),(R Z7730 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3524⟩,⟨⟨Z660,Z5280,Z660,Z660⟩,⟨Z1850,(R Z6797 u82 82),Z1850,Z1850⟩,(R u118 Z2774 118),Z3821⟩,⟨⟨(R Z1121 u54 54),Z5743,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2026,(R (R Z7191 u74 74) u89 89),Z2026,Z2026⟩,Z2999,Z4200⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4775,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1485,(R Z6199 u74 74),Z1485,Z1485⟩,⟨Z2315,(R (R Z7635 u85 85) u89 89),Z2315,Z2315⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z382,Z5070,Z382,Z382⟩,⟨(R u96 Z1654 96),Z6536,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R Z7779 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3632⟩,⟨⟨Z717,Z5389,Z717,Z717⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6865 u105 105),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2816,Z3862⟩,⟨⟨(R Z1198 u85 85),Z5813,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2065 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3055,Z4336⟩⟩,⟨⟨⟨Z276,Z4911,Z276,Z276⟩,⟨(R u32 Z1535 32),Z6316,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),(R (R Z7667 u85 85) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3378⟩,⟨⟨Z471,Z5198,Z471,Z471⟩,⟨Z1756,(R Z6601 u105 105),Z1756,Z1756⟩,⟨Z2628,(R Z7830 u105 105),Z2628,Z2628⟩,Z3668⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5534,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1954,(R Z6982 u89 89),Z1954,Z1954⟩,(R Z2866 u54 54),Z3886⟩,⟨⟨(R u96 Z1244 96),Z5872,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2146,(R Z7263 u74 74),Z2146,Z2146⟩,Z3105,Z4496⟩⟩,⟨⟨⟨Z297,Z4932,Z297,Z297⟩,⟨(R u32 Z1579 32),(R Z6380 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),(R Z7703 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩,⟨⟨(R u9 Z619 9),Z5227,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6649 u105 105),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2681,Z3759⟩,⟨⟨(R Z1010 u19 19),Z5582,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1992,(R Z7043 u74 74),Z1992,Z1992⟩,Z2946,Z4088⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6028,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2223,(R Z7436 u89 89),Z2223,Z2223⟩,(R Z3157 u121 121),Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u83 Z1395 83),Z6062,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u75 Z2234 75),(R Z7446 u105 105),(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R Z3182 u54 54)⟩,⟨⟨Z309,Z4941,Z309,Z309⟩,⟨(R u96 Z1601 96),(R Z6397 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R Z7710 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3491⟩,⟨⟨(R u9 Z630 9),Z5239,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1821,Z6672,Z1821,Z1821⟩,(R u49 Z2699 49),Z3765⟩,⟨⟨(R u83 Z1023 83),Z5652,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2004,(R (R Z7088 u82 82) u105 105),Z2004,Z2004⟩,Z2962,Z4148⟩⟩,⟨⟨⟨Z180,Z4745,Z180,Z180⟩,⟨(R u96 Z1452 96),Z6168,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R Z7528 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3249⟩,⟨⟨(R Z347 u67 67),Z5035,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1643 96),(R Z6501 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2460 48),Z7747,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3536⟩,⟨⟨(R Z669 u73 73),Z5298,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1858,(R Z6830 u89 89),Z1858,Z1858⟩,(R u118 (R Z2782 u114 114) 118),Z3829⟩,⟨⟨Z1152,Z5750,Z1152,Z1152⟩,⟨(R u48 Z2038 48),(R (R Z7212 u74 74) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3025 u51 51),Z4228⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4782,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6206 u74 74) u105 105),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2336,(R (R Z7641 u85 85) u89 89),Z2336,Z2336⟩,Z3322⟩,⟨⟨Z403,Z5147,Z403,Z403⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6556,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2480 112),(R Z7800 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3642⟩,⟨⟨(R Z723 u74 74),Z5417,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1922,(R Z6902 u74 74),Z1922,Z1922⟩,Z2833,Z3873⟩,⟨⟨(R u32 Z1216 32),Z5832,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2074 112),(R (R Z7246 u74 74) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3078,Z4404⟩⟩,⟨⟨⟨Z284,Z4917,Z284,Z284⟩,⟨(R u96 Z1556 96),Z6336,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R Z7688 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3393⟩,⟨⟨(R u75 Z557 75),Z5211,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1763 u114 114),Z6617,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R Z2650 u50 50) u51 51),Z3683⟩,⟨⟨Z894,Z5547,Z894,Z894⟩,⟨(R u118 Z1960 118),(R Z6990 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2891,Z4020⟩,⟨⟨(R u9 Z1264 9),(R Z5984 u85 85),(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2176,(R (R Z7274 u74 74) u105 105),Z2176,Z2176⟩,Z3115,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u83 (R u75 Z1406 75) 83),Z6072,(R u83 (R u75 Z1406 75) 83),(R u83 (R u75 Z1406 75) 83)⟩,⟨(R u48 Z2243 48),Z7460,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3191⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4960,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1605 96),(R (R Z6450 u85 85) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),(R (R Z7715 u89 89) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3509⟩,⟨⟨Z646,Z5258,Z646,Z646⟩,⟨Z1834,Z6710,Z1834,Z1834⟩,(R u118 (R u113 Z2713 113) 118),Z3773⟩,⟨⟨Z1044,Z5716,Z1044,Z1044⟩,⟨Z2015,(R Z7120 u89 89),Z2015,Z2015⟩,Z2985,Z4164⟩⟩,⟨⟨⟨Z184,Z4751,Z184,Z184⟩,⟨Z1466,(R (R Z6180 u74 74) u82 82),Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R (R Z7546 u82 82) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3260⟩,⟨⟨(R Z352 u67 67),Z5059,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1647 96),(R Z6512 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R Z7752 u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3614⟩,⟨⟨Z680,Z5306,Z680,Z680⟩,⟨Z1869,(R Z6835 u89 89),Z1869,Z1869⟩,Z2787,Z3842⟩,⟨⟨(R Z1173 u19 19),Z5766,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u48 Z2045 48),(R (R (R Z7231 u74 74) u85 85) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3044,Z4272⟩⟩,⟨⟨⟨Z247,Z4882,Z247,Z247⟩,⟨(R u32 Z1520 32),(R Z6224 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2343 u105 105),(R Z7649 u85 85),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3335⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5183,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1723,Z6569,Z1723,Z1723⟩,⟨(R u112 Z2484 112),(R Z7819 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3651⟩,⟨⟨(R u75 Z761 75),Z5459,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1929,(R Z6916 u74 74),Z1929,Z1929⟩,(R Z2838 u115 115),Z3877⟩,⟨⟨(R u96 Z1229 96),Z5837,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u9 Z2096 9),(R (R Z7250 u74 74) u105 105),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3092,Z4436⟩⟩,⟨⟨⟨Z288,Z4924,Z288,Z288⟩,⟨(R u96 Z1560 96),(R (R Z6359 u82 82) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R Z7693 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3433⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5215,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6632 u105 105),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2672,Z3716⟩,⟨⟨(R u83 Z967 83),Z5561,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u118 Z1970 118),(R Z7009 u105 105),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u49 Z2902 49),Z4048⟩,⟨⟨Z1315,(R Z6001 u105 105),Z1315,Z1315⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z7280 u74 74),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3124,Z4564⟩⟩⟩,⟨⟨⟨⟨Z158,Z4735,Z158,Z158⟩,⟨(R u32 Z1425 32),Z6100,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),(R (R Z7512 u82 82) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3207⟩,⟨⟨Z329,Z4970,Z329,Z329⟩,⟨(R u32 Z1628 32),(R Z6464 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R Z7727 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3517⟩,⟨⟨Z653,Z5266,Z653,Z653⟩,⟨Z1846,(R (R Z6753 u74 74) u89 89),Z1846,Z1846⟩,(R u118 Z2762 118),Z3799⟩,⟨⟨Z1095,Z5728,Z1095,Z1095⟩,⟨Z2022,(R Z7154 u105 105),Z2022,Z2022⟩,(R Z2995 u121 121),Z4188⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4771,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1482,(R (R Z6192 u74 74) u89 89),Z1482,Z1482⟩,⟨Z2312,(R (R Z7551 u82 82) u105 105),Z2312,Z2312⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z378,Z5067,Z378,Z378⟩,⟨(R u96 Z1651 96),(R Z6532 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),Z7775,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3618⟩,⟨⟨Z705,Z5371,Z705,Z705⟩,⟨Z1874,(R Z6849 u105 105),Z1874,Z1874⟩,Z2807,Z3859⟩,⟨⟨(R u83 Z1191 83),Z5788,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2058 112),(R (R Z7237 u74 74) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3051 u115 115) u121 121),Z4296⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4906,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1530 32),(R Z6308 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2348,(R (R Z7660 u85 85) u105 105),Z2348,Z2348⟩,Z3352⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5192,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1749,Z6592,Z1749,Z1749⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7827 u105 105),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5508,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1950 u54 54),(R (R Z6952 u82 82) u105 105),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z2847,Z3881⟩,⟨⟨(R u96 Z1238 96),Z5867,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2138,(R Z7259 u74 74),Z2138,Z2138⟩,Z3101,Z4468⟩⟩,⟨⟨⟨Z294,Z4929,Z294,Z294⟩,⟨(R u32 Z1573 32),(R Z6368 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),(R Z7699 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3439⟩,⟨⟨Z591,Z5222,Z591,Z591⟩,⟨Z1796,(R Z6645 u105 105),Z1796,Z1796⟩,(R (R Z2676 u114 114) u115 115),Z3741⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5565,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1989,(R Z7020 u105 105),Z1989,Z1989⟩,(R u49 Z2910 49),Z4068⟩,⟨⟨Z1329,Z6020,Z1329,Z1329⟩,⟨Z2189,(R (R Z7404 u82 82) u105 105),Z2189,Z2189⟩,(R Z3153 u121 121),Z4588⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4740,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1440 96),Z6136,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),(R Z7522 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3234⟩,⟨⟨Z336,Z5002,Z336,Z336⟩,⟨(R u32 Z1637 32),(R Z6484 u85 85),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2437 112),(R Z7731 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3525⟩,⟨⟨Z664,Z5287,Z664,Z664⟩,⟨Z1852,(R Z6800 u82 82),Z1852,Z1852⟩,(R u118 Z2775 118),Z3823⟩,⟨⟨(R u118 Z1137 118),Z5744,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2027,(R (R Z7195 u74 74) u105 105),Z2027,Z2027⟩,Z3011,Z4212⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4776,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1486,(R Z6200 u74 74),Z1486,Z1486⟩,⟨Z2316,(R (R (R Z7636 u85 85) u89 89) u105 105),Z2316,Z2316⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z385,Z5072,Z385,Z385⟩,⟨(R u96 Z1655 96),Z6540,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R Z7781 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3633⟩,⟨⟨(R Z718 u74 74),Z5393,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1899,(R Z6866 u105 105),Z1899,Z1899⟩,Z2821,Z3863⟩,⟨⟨(R u32 Z1203 32),Z5815,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),(R (R (R Z7241 u74 74) u89 89) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3056,Z4344⟩⟩,⟨⟨⟨Z277,Z4912,Z277,Z277⟩,⟨(R u96 Z1546 96),Z6317,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),(R (R Z7669 u85 85) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3384⟩,⟨⟨Z472,Z5200,Z472,Z472⟩,⟨(R Z1759 u114 114),(R Z6604 u105 105),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2645,(R Z7831 u105 105),Z2645,Z2645⟩,Z3670⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5537,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 Z1956 118),(R Z6983 u89 89),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u118 Z2867 118),Z3976⟩,⟨⟨(R u96 Z1245 96),Z5879,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2150,(R Z7264 u74 74),Z2150,Z2150⟩,Z3106,Z4508⟩⟩,⟨⟨⟨Z298,Z4933,Z298,Z298⟩,⟨(R u32 Z1581 32),(R Z6388 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R (R Z7705 u89 89) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3462⟩,⟨⟨Z621,Z5228,Z621,Z621⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6652 u105 105),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u49 Z2692 49),Z3760⟩,⟨⟨(R Z1014 u19 19),Z5585,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1993,(R (R Z7046 u74 74) u105 105),Z1993,Z1993⟩,Z2950,Z4096⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z6036 u74 74),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u75 Z2224 75),(R (R Z7437 u89 89) u105 105),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3164,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4676,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u83 (R u75 Z1403 75) 83),Z6064,(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨(R u75 Z2235 75),Z7452,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R Z3184 u54 54)⟩,⟨⟨Z310,Z4956,Z310,Z310⟩,⟨(R u96 Z1602 96),(R Z6398 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),(R Z7711 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3495⟩,⟨⟨(R u9 Z631 9),Z5241,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1822,Z6692,Z1822,Z1822⟩,(R u49 Z2700 49),Z3767⟩,⟨⟨(R u83 Z1024 83),Z5664,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z2009,(R (R Z7107 u85 85) u89 89),Z2009,Z2009⟩,Z2965,Z4152⟩⟩,⟨⟨⟨Z181,Z4746,Z181,Z181⟩,⟨(R u96 Z1456 96),(R Z6174 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R (R Z7532 u82 82) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3252⟩,⟨⟨(R Z348 u67 67),Z5056,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1644 96),(R Z6504 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),(R Z7748 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3566⟩,⟨⟨(R Z670 u73 73),Z5303,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1860,(R Z6831 u89 89),Z1860,Z1860⟩,(R u118 (R Z2783 u114 114) 118),Z3830⟩,⟨⟨Z1162,Z5751,Z1162,Z1162⟩,⟨(R u48 Z2039 48),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3031,Z4236⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4818,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1515 u89 89),(R Z6212 u74 74),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2337,(R (R Z7642 u85 85) u89 89),Z2337,Z2337⟩,Z3326⟩,⟨⟨Z404,Z5160,Z404,Z404⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6557,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),(R Z7801 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3644⟩,⟨⟨Z724,Z5423,Z724,Z724⟩,⟨Z1923,(R (R Z6906 u74 74) u89 89),Z1923,Z1923⟩,(R Z2834 u115 115),Z3874⟩,⟨⟨(R u32 Z1218 32),Z5833,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),(R (R Z7247 u74 74) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3080,Z4416⟩⟩,⟨⟨⟨Z285,Z4921,Z285,Z285⟩,⟨(R u96 Z1557 96),Z6348,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R Z7689 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3394⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5212,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1765,Z6620,Z1765,Z1765⟩,(R (R Z2651 u50 50) u51 51),Z3684⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5550,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u118 Z1966 118),(R Z6991 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u49 Z2895 49),Z4028⟩,⟨⟨Z1267,Z5992,Z1267,Z1267⟩,⟨Z2179,(R (R Z7275 u74 74) u105 105),Z2179,Z2179⟩,Z3117,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4732,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1414 32),Z6077,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),Z7462,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u118 Z3193 118)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4961,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1606 96),(R (R Z6452 u85 85) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),(R (R Z7716 u89 89) u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3510⟩,⟨⟨Z647,Z5259,Z647,Z647⟩,⟨Z1843,Z6712,Z1843,Z1843⟩,(R u113 Z2718 113),Z3774⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5720,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2016,(R (R Z7121 u89 89) u105 105),Z2016,Z2016⟩,Z2988,Z4168⟩⟩,⟨⟨⟨Z185,Z4768,Z185,Z185⟩,⟨Z1477,(R (R Z6185 u74 74) u85 85),Z1477,Z1477⟩,⟨Z2295,(R (R Z7548 u82 82) u105 105),Z2295,Z2295⟩,Z3261⟩,⟨⟨Z353,Z5062,Z353,Z353⟩,⟨(R u96 Z1648 96),(R Z6520 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),(R Z7753 u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3615⟩,⟨⟨Z694,Z5312,Z694,Z694⟩,⟨Z1870,(R Z6836 u89 89),Z1870,Z1870⟩,Z2795,Z3852⟩,⟨⟨(R u83 Z1180 83),Z5767,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u48 Z2047 48),(R (R Z7234 u74 74) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3046 u115 115) u121 121),Z4276⟩⟩,⟨⟨⟨Z261,Z4903,Z261,Z261⟩,⟨(R u32 Z1521 32),(R Z6293 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2345,(R Z7652 u85 85),Z2345,Z2345⟩,Z3337⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5184,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6572,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R Z7820 u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3654⟩,⟨⟨Z765,Z5484,Z765,Z765⟩,⟨Z1931,(R Z6934 u85 85),Z1931,Z1931⟩,(R Z2839 u115 115),Z3878⟩,⟨⟨(R u96 Z1232 96),Z5852,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u9 Z2099 9),(R Z7254 u74 74),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3093,Z4444⟩⟩,⟨⟨⟨Z289,Z4926,Z289,Z289⟩,⟨(R u96 Z1561 96),(R Z6361 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),(R Z7695 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3434⟩,⟨⟨Z565,Z5216,Z565,Z565⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6640 u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2673,Z3733⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5562,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1972,(R Z7016 u105 105),Z1972,Z1972⟩,(R u49 Z2904 49),Z4052⟩,⟨⟨Z1316,(R Z6003 u105 105),Z1316,Z1316⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R Z7399 u82 82) u85 85),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3131,Z4568⟩⟩⟩,⟨⟨⟨⟨Z159,Z4736,Z159,Z159⟩,⟨(R u32 Z1430 32),(R Z6104 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3211⟩,⟨⟨Z330,Z4971,Z330,Z330⟩,⟨(R u32 Z1630 32),(R (R Z6468 u85 85) u105 105),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2434 112),(R Z7728 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3519⟩,⟨⟨Z658,Z5267,Z658,Z658⟩,⟨Z1847,(R (R Z6757 u74 74) u105 105),Z1847,Z1847⟩,(R u118 Z2764 118),Z3800⟩,⟨⟨Z1101,Z5730,Z1101,Z1101⟩,⟨Z2024,(R Z7155 u105 105),Z2024,Z2024⟩,(R (R Z2996 u114 114) u121 121),Z4192⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4773,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1483,(R Z6193 u74 74),Z1483,Z1483⟩,⟨Z2313,(R (R Z7633 u85 85) u89 89),Z2313,Z2313⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z379,Z5068,Z379,Z379⟩,⟨(R u96 Z1652 96),Z6533,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R Z7776 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3619⟩,⟨⟨Z706,Z5372,Z706,Z706⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6856 u105 105),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z2810 u51 51),Z3860⟩,⟨⟨(R u83 Z1192 83),Z5795,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u112 Z2061 112),(R (R Z7238 u74 74) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3052,Z4328⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4907,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1532 32),Z6309,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),(R Z7663 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3357⟩,⟨⟨(R u9 Z463 9),Z5194,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1751,Z6596,Z1751,Z1751⟩,⟨(R u113 Z2516 113),(R Z7828 u105 105),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3663⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5514,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1951,(R (R Z6971 u85 85) u89 89),Z1951,Z1951⟩,(R Z2864 u54 54),Z3883⟩,⟨⟨(R u96 Z1241 96),Z5870,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,(R Z7261 u74 74),Z2144,Z2144⟩,Z3103,Z4476⟩⟩,⟨⟨⟨Z295,Z4930,Z295,Z295⟩,⟨(R u32 Z1574 32),(R Z6372 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),(R Z7701 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨(R Z617 u74 74),Z5225,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1813 u67 67),(R Z6647 u105 105),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R (R Z2677 u114 114) u115 115),Z3756⟩,⟨⟨Z989,Z5569,Z989,Z989⟩,⟨Z1990,(R Z7021 u105 105),Z1990,Z1990⟩,(R u49 Z2911 49),Z4080⟩,⟨⟨Z1330,Z6022,Z1330,Z1330⟩,⟨Z2203,(R Z7410 u82 82),Z2203,Z2203⟩,(R Z3154 u121 121),Z4596⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4742,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1444 96),Z6140,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R Z7523 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3235⟩,⟨⟨Z340,Z5004,Z340,Z340⟩,⟨(R u32 Z1638 32),(R Z6488 u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),(R Z7732 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3528⟩,⟨⟨(R Z665 u73 73),Z5288,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1853,(R (R Z6818 u85 85) u89 89),Z1853,Z1853⟩,(R u118 Z2776 118),Z3824⟩,⟨⟨(R u118 Z1141 118),Z5745,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2028,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2028,Z2028⟩,(R Z3020 u51 51),Z4216⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4777,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1502,(R Z6201 u74 74),Z1502,Z1502⟩,⟨Z2318,(R (R Z7637 u85 85) u89 89),Z2318,Z2318⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z386,Z5083,Z386,Z386⟩,⟨(R u96 Z1656 96),(R Z6541 u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),Z7796,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3635⟩,⟨⟨(R Z719 u74 74),Z5394,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1918,(R Z6868 u105 105),Z1918,Z1918⟩,Z2822,Z3866⟩,⟨⟨(R u32 Z1206 32),Z5816,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),(R (R Z7242 u74 74) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3066,Z4352⟩⟩,⟨⟨⟨Z281,Z4913,Z281,Z281⟩,⟨(R u96 Z1547 96),Z6320,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),(R (R Z7670 u85 85) u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3385⟩,⟨⟨Z475,Z5202,Z475,Z475⟩,⟨Z1760,Z6608,Z1760,Z1760⟩,⟨Z2646,(R Z7832 u105 105),Z2646,Z2646⟩,Z3672⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5538,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1957,(R Z6984 u89 89),Z1957,Z1957⟩,(R u118 Z2869 118),Z3984⟩,⟨⟨(R u96 Z1247 96),Z5930,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2156,(R (R Z7265 u74 74) u105 105),Z2156,Z2156⟩,Z3108,Z4512⟩⟩,⟨⟨⟨Z299,Z4934,Z299,Z299⟩,⟨(R u32 Z1582 32),(R Z6389 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R Z7706 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3467⟩,⟨⟨Z622,Z5230,Z622,Z622⟩,⟨Z1818,Z6660,Z1818,Z1818⟩,(R u49 Z2693 49),Z3762⟩,⟨⟨Z1015,Z5586,Z1015,Z1015⟩,⟨Z1996,(R Z7047 u74 74),Z1996,Z1996⟩,Z2956,Z4116⟩,⟨⟨Z1360,Z6041,Z1360,Z1360⟩,⟨(R u75 Z2225 75),(R Z7440 u89 89),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3165,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4688,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u83 Z1404 83),Z6065,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2236 u105 105),Z7453,(R Z2236 u105 105),(R Z2236 u105 105)⟩,(R u118 Z3189 118)⟩,⟨⟨Z320,Z4957,Z320,Z320⟩,⟨(R u96 Z1603 96),(R Z6400 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R (R Z7712 u89 89) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3496⟩,⟨⟨Z634,Z5242,Z634,Z634⟩,⟨Z1828,Z6700,Z1828,Z1828⟩,(R u118 (R u113 Z2708 113) 118),Z3769⟩,⟨⟨(R u83 Z1025 83),Z5712,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z2010,(R (R Z7111 u85 85) u105 105),Z2010,Z2010⟩,(R Z2970 u50 50),Z4156⟩⟩,⟨⟨⟨Z182,Z4747,Z182,Z182⟩,⟨(R u96 Z1457 96),(R Z6176 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R (R Z7539 u82 82) u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3254⟩,⟨⟨(R Z349 u67 67),Z5057,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1645 96),(R (R Z6506 u89 89) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),(R Z7750 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3579⟩,⟨⟨Z676,Z5304,Z676,Z676⟩,⟨Z1865,(R (R Z6832 u89 89) u105 105),Z1865,Z1865⟩,(R u118 (R Z2785 u114 114) 118),Z3831⟩,⟨⟨Z1163,Z5764,Z1163,Z1163⟩,⟨(R u48 Z2041 48),(R (R Z7228 u74 74) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3032,Z4248⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4863,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1516 u85 85),(R Z6220 u74 74),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2341,(R (R Z7645 u85 85) u105 105),Z2341,Z2341⟩,Z3328⟩,⟨⟨Z405,Z5164,Z405,Z405⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2482 112),(R Z7802 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3645⟩,⟨⟨(R Z747 u11 11),Z5427,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1924,(R Z6909 u74 74),Z1924,Z1924⟩,(R Z2835 u115 115),Z3875⟩,⟨⟨(R u32 Z1219 32),Z5835,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,(R Z7248 u74 74),Z2084,Z2084⟩,Z3081,Z4428⟩⟩,⟨⟨⟨Z286,Z4922,Z286,Z286⟩,⟨(R u96 Z1558 96),(R (R Z6356 u82 82) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R (R Z7690 u89 89) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3395⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5213,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1770,Z6624,Z1770,Z1770⟩,(R (R Z2652 u50 50) u51 51),Z3708⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5555,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u118 Z1967 118),(R Z6994 u105 105),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u49 Z2898 49),Z4032⟩,⟨⟨(R u9 Z1273 9),Z5996,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R Z2183 u105 105),(R (R Z7276 u74 74) u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3118,Z4548⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4733,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u32 Z1419 32),Z6080,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R Z7470 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u118 Z3201 118)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4968,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1607 96),(R Z6456 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),(R (R Z7717 u89 89) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3514⟩,⟨⟨Z648,Z5261,Z648,Z648⟩,⟨Z1844,(R Z6720 u89 89),Z1844,Z1844⟩,(R u113 Z2719 113),Z3793⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5724,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2020,(R Z7124 u89 89),Z2020,Z2020⟩,(R (R Z2993 u114 114) u121 121),Z4172⟩⟩,⟨⟨⟨Z186,Z4769,Z186,Z186⟩,⟨Z1480,(R (R Z6188 u74 74) u85 85),Z1480,Z1480⟩,⟨Z2306,(R (R Z7549 u82 82) u105 105),Z2306,Z2306⟩,Z3262⟩,⟨⟨Z354,Z5063,Z354,Z354⟩,⟨(R u96 Z1649 96),(R Z6524 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2469 48),Z7758,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3616⟩,⟨⟨Z695,Z5332,Z695,Z695⟩,⟨Z1871,(R Z6837 u89 89),Z1871,Z1871⟩,Z2796,Z3854⟩,⟨⟨(R u83 Z1181 83),Z5781,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u48 Z2048 48),(R (R Z7235 u74 74) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3047 u115 115) u121 121),Z4280⟩⟩,⟨⟨⟨Z262,Z4904,Z262,Z262⟩,⟨(R u32 Z1522 32),(R Z6304 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2346 u105 105),(R (R Z7653 u85 85) u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3339⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5185,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6580,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R Z7821 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3658⟩,⟨⟨Z774,Z5486,Z774,Z774⟩,⟨(R Z1945 u54 54),(R Z6935 u89 89),(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z2840,Z3879⟩,⟨⟨(R u96 Z1235 96),Z5864,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u9 Z2102 9),(R Z7257 u74 74),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3094,Z4452⟩⟩,⟨⟨⟨Z290,Z4927,Z290,Z290⟩,⟨Z1570,(R Z6364 u82 82),Z1570,Z1570⟩,⟨(R u112 Z2386 112),(R Z7697 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3436⟩,⟨⟨(R Z588 u11 11),Z5217,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6641 u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2674,Z3735⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5563,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1977,(R Z7018 u105 105),Z1977,Z1977⟩,(R u49 Z2907 49),Z4056⟩,⟨⟨Z1317,Z6008,Z1317,Z1317⟩,⟨(R (R Z2187 u74 74) u105 105),(R (R Z7400 u82 82) u89 89),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3134,Z4572⟩⟩⟩,⟨⟨⟨⟨Z160,Z4737,Z160,Z160⟩,⟨(R u32 Z1431 32),Z6130,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3222⟩,⟨⟨Z334,Z4972,Z334,Z334⟩,⟨(R u32 Z1631 32),(R Z6472 u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2435 112),(R Z7729 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3521⟩,⟨⟨Z659,Z5272,Z659,Z659⟩,⟨Z1848,(R Z6796 u82 82),Z1848,Z1848⟩,(R u118 Z2770 118),Z3820⟩,⟨⟨(R Z1119 u54 54),Z5731,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2025,(R Z7157 u105 105),Z2025,Z2025⟩,(R (R Z2997 u114 114) u121 121),Z4196⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4774,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1484,(R Z6197 u74 74),Z1484,Z1484⟩,⟨Z2314,(R (R Z7634 u85 85) u89 89),Z2314,Z2314⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z380,Z5069,Z380,Z380⟩,⟨(R u96 Z1653 96),Z6535,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R Z7778 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3620⟩,⟨⟨Z707,Z5374,Z707,Z707⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6863 u105 105),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z2813 u51 51),Z3861⟩,⟨⟨(R u83 Z1193 83),Z5810,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u112 Z2064 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3054,Z4332⟩⟩,⟨⟨⟨Z275,Z4910,Z275,Z275⟩,⟨(R u32 Z1533 32),Z6313,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R Z7666 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3359⟩,⟨⟨(R u9 Z469 9),Z5197,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1753,Z6600,Z1753,Z1753⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R Z7829 u105 105),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121)⟩,Z3665⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5518,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1953 118),(R (R Z6975 u85 85) u105 105),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2865,Z3884⟩,⟨⟨(R u96 Z1242 96),Z5871,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2145,(R Z7262 u74 74),Z2145,Z2145⟩,Z3104,Z4480⟩⟩,⟨⟨⟨Z296,Z4931,Z296,Z296⟩,⟨(R u32 Z1576 32),(R (R Z6373 u82 82) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2401,(R Z7702 u89 89),Z2401,Z2401⟩,Z3456⟩,⟨⟨Z618,Z5226,Z618,Z618⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6648 u105 105),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z2678 u114 114) u115 115),Z3758⟩,⟨⟨Z1005,Z5581,Z1005,Z1005⟩,⟨Z1991,(R (R Z7042 u74 74) u89 89),Z1991,Z1991⟩,(R u49 Z2913 49),Z4084⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z6026,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2212 u11 11),(R (R Z7427 u85 85) u105 105),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R Z3156 u121 121),Z4604⟩⟩⟩,⟨⟨⟨⟨Z178,Z4743,Z178,Z178⟩,⟨(R u96 Z1445 96),Z6148,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R (R Z7524 u82 82) u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3236⟩,⟨⟨Z342,Z5006,Z342,Z342⟩,⟨(R u32 Z1639 32),(R Z6492 u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2457 48),(R Z7734 u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3531⟩,⟨⟨(R Z666 u73 73),Z5291,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1854,(R (R Z6822 u85 85) u105 105),Z1854,Z1854⟩,(R u118 Z2780 118),Z3825⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5746,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2029,(R (R Z7205 u74 74) u82 82),Z2029,Z2029⟩,(R Z3021 u51 51),Z4220⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4778,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1508,(R Z6204 u74 74),Z1508,Z1508⟩,⟨Z2330,(R (R Z7639 u85 85) u89 89),Z2330,Z2330⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z391,Z5107,Z391,Z391⟩,⟨(R u96 Z1657 96),(R Z6543 u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R Z7797 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3639⟩,⟨⟨(R Z720 u74 74),Z5410,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1919,(R Z6890 u89 89),Z1919,Z1919⟩,Z2823,Z3868⟩,⟨⟨(R u32 Z1210 32),Z5830,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3067,Z4384⟩⟩,⟨⟨⟨Z282,Z4915,Z282,Z282⟩,⟨(R u96 Z1548 96),(R Z6324 u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),(R (R Z7671 u85 85) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3388⟩,⟨⟨(R u75 Z544 75),Z5203,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R Z1761 u114 114),Z6613,(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2647,Z3675⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5541,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u118 Z1958 118),(R (R Z6985 u89 89) u105 105),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u118 Z2870 118),Z4008⟩,⟨⟨Z1255,Z5946,Z1255,Z1255⟩,⟨Z2159,(R Z7266 u74 74),Z2159,Z2159⟩,Z3109,Z4516⟩⟩,⟨⟨⟨Z300,Z4935,Z300,Z300⟩,⟨(R u96 Z1599 96),(R Z6392 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R Z7708 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3488⟩,⟨⟨(R u9 Z625 9),Z5236,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1819,Z6664,Z1819,Z1819⟩,(R u49 Z2694 49),Z3763⟩,⟨⟨(R u83 Z1021 83),Z5624,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1997,(R Z7071 u89 89),Z1997,Z1997⟩,Z2958,Z4124⟩,⟨⟨(R Z1382 u19 19),(R Z6054 u85 85),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2232,(R Z7443 u89 89),Z2232,Z2232⟩,(R Z3179 u54 54),Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18981 ok18981)
