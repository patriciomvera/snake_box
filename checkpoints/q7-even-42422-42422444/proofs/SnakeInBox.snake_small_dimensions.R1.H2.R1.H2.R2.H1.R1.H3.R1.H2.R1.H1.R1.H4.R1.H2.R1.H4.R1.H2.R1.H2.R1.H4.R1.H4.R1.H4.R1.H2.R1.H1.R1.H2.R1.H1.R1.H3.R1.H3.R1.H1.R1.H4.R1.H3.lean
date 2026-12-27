import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s34056 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 954852740864573456) (lf 1204357) (lf 1204357)) (node (lf 11879686289) (lf 8855419035764380090414) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 9076473698983914684424) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 1107993270808395844) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697043081) (lf 963862690173468712) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622825) (lf 9372026969911710318676) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 91268860756006) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084845) (lf 1098969576328544294) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719730843) (lf 963880282359513160) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564861) (lf 88520752775190) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 882796795959738406) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 1107993268392411204) (lf 3375389) (lf 3375389))) (node (node (lf 10920724719606218129416) (lf 9298077833243826683932) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1679437) (lf 134148203626529) (lf 1679437) (lf 1679437)) (node (lf 136354744303784) (lf 909818394260586518) (lf 136354744303784) (lf 136354744303784)) (lf 3424599))) (node (node (node (lf 1188989886728896521) (lf 963859940656201752) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64324987412517) (lf 7822338320538517733428) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433491) (lf 9224119709167897591816) (lf 7852433491) (lf 7852433491)) (node (lf 8121147447) (lf 137449289236590) (lf 8121147447) (lf 8121147447))) (node (node (lf 151738242203676) (lf 1135001675037114412) (lf 151738242203676) (lf 151738242203676)) (node (lf 1548349) (lf 76974941806600) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 945863683283238980) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 945847188595556390) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 105014031999119) (lf 981901277938794580) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 10335821874) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 945863683417456708) (lf 761937) (lf 761937)) (node (lf 3326247) (lf 1062964968163213394) (lf 3326247) (lf 3326247))) (node (node (lf 483375) (lf 9372080988917983051816) (lf 483375) (lf 483375)) (node (lf 130306155323533) (lf 115462278226002) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 8707745990788493377558) (lf 132507057873069) (lf 132507057873069)) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 954852741669879836) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258023) (lf 9372062982216054931510) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470487) (lf 10335928460) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872528070710259286072) (lf 1098968476816916516) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 819742003801809042) (lf 837768497676632116) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685058205) (lf 10805674034) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 134149814780014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 1107993268392067122) (lf 1056881) (lf 1056881))) (node (node (lf 1351717) (lf 1135043456478969976) (lf 1351717) (lf 1351717)) (node (lf 14430101705) (lf 945846092506480676) (lf 14430101705) (lf 14430101705)) (node (lf 9445732885817342951584) (lf 129751902437484) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359031)) (node (node (lf 1062952877965025444) (lf 9298113870836938735660) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893197967) (lf 1157562557281550418) (lf 13893197967) (lf 13893197967)) (node (lf 69826572574799) (lf 9224480004834669281302) (lf 69826572574799) (lf 69826572574799)) (lf 3449251))) (node (node (node (lf 113811198828687) (lf 954852741804097566) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655861) (lf 9298276008120105762874) (lf 3825655861) (lf 3825655861)) (node (lf 14967038103) (lf 82472768225302) (lf 14967038103) (lf 14967038103)) (node (lf 1702429936633724986) (lf 945846089083928612) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 102814874558611) (lf 1080963977066709046) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341855) (lf 10805690418) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 107762475450436) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 1126034055449444402) (lf 3375377) (lf 3375377))) (node (node (lf 8412526040113556504708) (lf 6862999526919656341528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270217) (lf 1157540564095877158) (lf 14564270217) (lf 14564270217)) (node (lf 16443547813) (lf 84672462569494) (lf 16443547813) (lf 16443547813)) (lf 3424585)) (node (node (lf 1450033) (lf 7822257252446690033710) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1062926487001071624) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011597390000) (lf 1098969578879221798) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3441023)))) (node (node (node (node (lf 9463472261) (lf 734172511369134104) (lf 9463472261) (lf 9463472261)) (node (lf 16174686353) (lf 9298239972726016966702) (lf 16174686353) (lf 16174686353)) (node (lf 133605361377491) (lf 738665109035188232) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664330421) (lf 13557252206) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252833928) (lf 1134999476013858856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624193450035) (lf 9372026971011221946454) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885013) (lf 1062940780920668198) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 7748515307749944885286) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282853224588) (lf 1144024267454660680) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105535) (lf 111061480161302) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 91268995465254) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 1062964974337228882) (lf 3490077) (lf 3490077))) (node (node (lf 11342766245) (lf 9372026939125384740892) (lf 11342766245) (lf 11342766245)) (node (lf 12249124504285802504260) (lf 137447141163041) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906726091) (lf 9002758787979561713686) (lf 15906726091) (lf 15906726091)) (lf 3490139))) (node (node (node (lf 92919001391241) (lf 1134996726496591896) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702591025317) (lf 9298113875234985246772) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330785989) (lf 1098953083654127624) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672215) (lf 7231871364596804927524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832447000599) (lf 837765199141748782) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 141296371384328) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 115462278053970) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186634616894) (lf 1062940778907402278) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140627843104910) (lf 1144030864524427348) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521466949) (lf 115459526705234) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 1107993270003089476) (lf 1827025) (lf 1827025)) (node (lf 3326251) (lf 1126015363751723090) (lf 3326251) (lf 3326251))) (node (node (lf 7315267629) (lf 9297969755648862617644) (lf 7315267629) (lf 7315267629)) (node (lf 130306960629901) (lf 134153975898228) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057627309) (lf 111060741636118) (lf 132507057627309) (lf 132507057627309)) (lf 3457393))) (node (node (node (lf 112710479093893) (lf 1116982328255512604) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 9371864826031473524794) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384979) (lf 107761670127684) (lf 14564384979) (lf 14564384979)) (node (lf 16712130777) (lf 7748515306650433257508) (lf 16712130777) (lf 16712130777))) (node (node (lf 963870386419851410) (lf 954862087988478004) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 141301338177618) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 84672462831638) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 134153975529522) (lf 2105585) (lf 2105585))) (node (node (lf 160532187643941) (lf 7822230214356251344912) (lf 160532187643941) (lf 160532187643941)) (node (lf 1753294) (lf 141298250924068) (lf 1753294) (lf 1753294)) (node (lf 1990891) (lf 134149948997742) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 8707709976289488437388) (lf 9372062976718496792620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1157562559026380908) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 945846092036718628) (lf 8523735087) (lf 8523735087)) (lf 3187075))) (node (node (node (lf 113261375897743) (lf 1116982328389730334) (lf 113261375897743) (lf 113261375897743)) (node (lf 3825639465) (lf 9372026963314640552008) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 107762475434052) (lf 1777753) (lf 1777753)) (node (lf 140204713140411) (lf 9003074047650059616292) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 120407194820755) (lf 900822190994817082) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325179) (lf 115459526606930) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 135250266144886) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 111063828643908) (lf 3490065) (lf 3490065))) (node (node (lf 3691323431) (lf 9371765728147973521432) (lf 3691323431) (lf 3691323431)) (node (lf 13490495625) (lf 1157560355305472038) (lf 13490495625) (lf 13490495625)) (node (lf 974887) (lf 6125057705276382412822) (lf 974887) (lf 974887)) (lf 3440973)) (node (node (lf 7583703087) (lf 9297996778346138517550) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 747675612596191240) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 13557252146) (lf 16846348531) (lf 16846348531)) (lf 734170311808974864)))) (node (node (node (node (lf 13221601413) (lf 783715955561054232) (lf 13221601413) (lf 13221601413)) (node (lf 168229171789875) (lf 6863008549512073887796) (lf 168229171789875) (lf 168229171789875)) (node (lf 1089990970954121427) (lf 738665113061720072) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9150688575524852891828) (lf 1062964971116003410) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 115459056910483) (lf 819749701120606252) (lf 115459056910483) (lf 115459056910483)) (node (lf 138001394393243) (lf 9372026973210245202010) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 1125991175703969830) (lf 16711884953) (lf 16711884953)) (node (lf 139105067180253) (lf 9076680881059448520742) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1288081174635479071) (lf 1117004868713644108) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 2105533) (lf 1157554856673509398) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 107761669537842) (lf 17114587351) (lf 17114587351)) (node (lf 3473695) (lf 1126015369120530514) (lf 3473695) (lf 3473695))) (node (node (lf 11879653541) (lf 6862999530218191224862) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 945863679390810145) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 111060741144598) (lf 68727060930637) (lf 68727060930637)) (lf 3440993))) (node (node (node (lf 756688309946753156) (lf 774708756574732316) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 134153036562613) (lf 8043618185729653817398) (lf 134153036562613) (lf 134153036562613)) (node (lf 134705007206597) (lf 882780301137838088) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 747687705479266340) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118207768879251) (lf 954858789453594670) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 1157554855733985288) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 135253487353974) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061709118619870) (lf 1098969576329035814) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 270361) (lf 1135024764781297750) (lf 270361) (lf 270361)) (node (lf 117111747289221) (lf 134151224377460) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810641) (lf 134153975742580) (lf 1810641) (lf 1810641)) (lf 3506477)) (node (node (lf 97318390243469) (lf 8043618180232095678508) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1062964971585765458) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 945838392502534166) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178869))) (node (node (node (lf 918820095555379332) (lf 774708756708950046) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135801968320663) (lf 9371873833230728282170) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384919) (lf 9530605678) (lf 14564384919) (lf 14564384919)) (node (lf 136905641107641) (lf 9224254832549881741348) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 828750302635278472) (lf 1116991674574110772) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341807) (lf 141303619879028) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 111060741898262) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 115456103563314) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 9372026932528314974224) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101460473106039078920) (lf 1157560355171254308) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941733) (lf 1126035156303298678) (lf 1941733) (lf 1941733)) (lf 3506497)) (node (node (lf 7449468967) (lf 9371756733043346669614) (lf 7449468967) (lf 7449468967)) (node (lf 5436465169) (lf 1157560360539963508) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946257) (lf 1107975678622351396) (lf 62129856946257) (lf 62129856946257)) (lf 3375485))) (node (node (node (lf 10035389090458612408328) (lf 783718705078321192) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12416639157) (lf 9372026965513663807564) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 90169349128228) (lf 5973401625) (lf 5973401625)) (node (lf 138004481663163) (lf 9076897052742051069988) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 981871590655615122) (lf 963872585778118714) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819226783) (lf 17248141422) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 882795696448110628) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 8707809066472044118084) (lf 3293461) (lf 3293461))) (node (node (lf 95668787273890) (lf 9372026936926361485336) (lf 95668787273890) (lf 95668787273890)) (node (lf 129206509478091) (lf 13557309490) (lf 129206509478091) (lf 129206509478091)) (node (lf 15369576617) (lf 7748371183765775745046) (lf 15369576617) (lf 15369576617)) (lf 3457359)) (node (node (lf 3288670225) (lf 8855364992568851546158) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 1062927586512699400) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 134150754304050) (lf 2007157) (lf 2007157)) (lf 774708755769425936)))) (node (node (node (node (lf 22541666230281) (lf 900809545872900120) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834789) (lf 7896044232040197341236) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089990970954113170) (lf 747672308289945608) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8523817079) (lf 1126015365899305042) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704687645) (lf 954857689941966892) (lf 5704687645) (lf 5704687645)) (node (lf 1126004373065261210) (lf 9372081028500401651824) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12765696389844770185298) (lf 129751768203314) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 139104664395965) (lf 111061815377958) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218076311) (lf 1080977171206242382) (lf 122606218076311) (lf 122606218076311)) (node (lf 1450145) (lf 1157560354231730198) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 9530359858) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 134153975529582) (lf 3195173) (lf 3195173))) (node (node (lf 12416524425) (lf 9372080983420424912926) (lf 12416524425) (lf 12416524425)) (node (lf 121509793849485) (lf 1098986069003108385) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868396) (lf 1098960780235522070) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3539297))) (node (node (node (lf 900812294652559497) (lf 837759151358033948) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109380) (lf 1107996568135319560) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144050661371592886) (lf 882795691481907236) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100615985488019) (lf 1116988376039227438) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 10805788812) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 1098993767195508818) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 111063828299826) (lf 2105473) (lf 2105473))) (node (node (lf 1319065) (lf 1135026963804553306) (lf 1319065) (lf 1319065)) (node (lf 954875284611965060) (lf 141304022646906) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105561) (lf 115458251276370) (lf 2105561) (lf 2105561)) (lf 3277107)) (node (node (lf 130304812884133) (lf 9371783753541599313964) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448523) (lf 1098993765584617505) (lf 14027448523) (lf 14027448523)) (node (lf 9298240007367613317292) (lf 1107967979624972310) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3252619))) (node (node (node (lf 7527046286980976582788) (lf 837759151492251678) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1107986675685179542) (lf 9298140900131284402234) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16577650899) (lf 747680010911137814) (lf 16577650899) (lf 16577650899)) (node (lf 69827377979483) (lf 1098989370759610404) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 972878685320454280) (lf 927841589735833654) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 17248239758) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1107967981235650582) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 1126029657402867762) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 6641584554839210524696) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 1157532867514368038) (lf 13490495625) (lf 13490495625)) (node (lf 16443613413) (lf 882790199426842646) (lf 16443613413) (lf 16443613413)) (lf 3227973)) (node (node (lf 104465417232550) (lf 8855256906177794457646) (lf 104465417232550) (lf 104465417232550)) (node (lf 7583965257) (lf 747674513084563464) (lf 7583965257) (lf 7583965257)) (node (lf 16175177937) (lf 111061815738406) (lf 16175177937) (lf 16175177937)) (lf 3506557))) (node (node (node (lf 114908697059469) (lf 900812295390167080) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622761) (lf 9371927887421373104206) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1062939681409040420) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034554964132026) (lf 111061814886438) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1286173) (lf 1135009371618508858) (lf 1286173) (lf 1286173)) (node (lf 499761) (lf 141303754113142) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 90169483837476) (lf 6376087583) (lf 6376087583)) (node (lf 3375385) (lf 1062957271581818948) (lf 3375385) (lf 3375385))) (node (node (lf 26940786663461) (lf 7822203199355556839452) (lf 26940786663461) (lf 26940786663461)) (node (lf 119860593524939) (lf 141303082745906) (lf 119860593524939) (lf 119860593524939)) (node (lf 16711753897) (lf 9076536757075279380502) (lf 16711753897) (lf 16711753897)) (lf 3277139)) (node (node (lf 11879702697) (lf 8855392014166615818286) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 6124994647185017716744) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727329169461) (lf 945863684222763076) (lf 68727329169461) (lf 68727329169461)) (lf 837759150552727568))))) (node (node (node (node (node (lf 1335429) (lf 963859940119330832) (lf 1335429) (lf 1335429)) (node (lf 16174686381) (lf 9298140893534214635566) (lf 16174686381) (lf 16174686381)) (node (lf 133605092925651) (lf 882790198487318536) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028021) (lf 1126007669317910596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674566190327676371080) (lf 981877088682983464) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 9372062998708729348180) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 882796795825520678) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 1107976775717503014) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084556) (lf 1080973872671359048) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564857) (lf 141297310908438) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 111061815640102) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 1126007667170328644) (lf 3391773) (lf 3391773))) (node (node (lf 97318121824421) (lf 9371864809538799108124) (lf 97318121824421) (lf 97318121824421)) (node (lf 59929625468997) (lf 141303619682354) (lf 59929625468997) (lf 59929625468997)) (node (lf 136355549610152) (lf 7748380190965030502422) (lf 136355549610152) (lf 136355549610152)) (lf 3359067))) (node (node (node (lf 1188989886728962057) (lf 981874339165716504) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7852171315) (lf 9371864822732938641460) (lf 7852171315) (lf 7852171315)) (node (lf 7852433477) (lf 882780298319118344) (lf 7852433477) (lf 7852433477)) (node (lf 66528440148023) (lf 1126034057596977268) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 1144008874291871788) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 141296640524296) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 1062957273595084868) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872510601273245884) (lf 9002956955159259398182) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 122606218043535) (lf 1080980469741125716) (lf 122606218043535) (lf 122606218043535)) (node (lf 46734412161093) (lf 17248239666) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 1062957273729302596) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424553) (lf 9003074072938827055186) (lf 3424553) (lf 3424553))) (node (node (lf 163831125229612) (lf 6862999537914772619308) (lf 163831125229612) (lf 163831125229612)) (node (lf 130306960629957) (lf 141301338685522) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 882787997719232534) (lf 130307900154029) (lf 130307900154029)) (lf 3375473))) (node (node (node (lf 112710479126669) (lf 963859940924637212) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258007) (lf 9372080996614564446262) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 90169484083236) (lf 65426781003799) (lf 65426781003799)) (node (lf 13872528070710125068344) (lf 1107975676205875236) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 963857191877664914) (lf 900818892459933748) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091061) (lf 107762945196100) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 135249326424174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105599) (lf 115462277578802) (lf 2105599) (lf 2105599))) (node (node (lf 29140078370853) (lf 1144050655733727352) (lf 29140078370853) (lf 29140078370853)) (node (lf 14362984648) (lf 1157540563961659428) (lf 14362984648) (lf 14362984648)) (node (lf 1925349) (lf 1099008060980887660) (lf 1925349) (lf 1925349)) (lf 3522871)) (node (node (lf 1062946280693858444) (lf 9371900847131911159852) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609439694991) (lf 141303082762348) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574767) (lf 90170288652324) (lf 69826572574767) (lf 69826572574767)) (lf 3473785))) (node (node (node (lf 95668115996815) (lf 963859941058854942) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825655849) (lf 9372062984415078187066) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068439) (lf 1098960781846675478) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204713140467) (lf 9002956954059747770404) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 120407060603027) (lf 1116992774085738550) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 107762945212484) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 129752708005996) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 1126035154961088562) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 7822230218754297856024) (lf 1368103) (lf 1368103)) (node (lf 1646729) (lf 1157554857747251238) (lf 1646729) (lf 1646729)) (node (lf 15369543845) (lf 1098962981541019670) (lf 15369543845) (lf 15369543845)) (lf 3457353)) (node (node (lf 3288719405) (lf 8043618181331607306286) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 76974941650952) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 1107976778133979174) (lf 16577896691) (lf 16577896691)) (lf 3473791)))) (node (node (node (node (lf 11074084997) (lf 734173610880778264) (lf 11074084997) (lf 11074084997)) (node (lf 8855234388183685070992) (lf 9372026949020989390894) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410953375891) (lf 7231862342004387381256) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513108) (lf 134153975840884) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10403111059) (lf 1144006675268616232) (lf 10403111059) (lf 10403111059)) (node (lf 8254906427) (lf 9372062999808240975958) (lf 8254906427) (lf 8254906427)) (node (lf 14564368537) (lf 91268861247526) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245805) (lf 8707745999584586399782) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1302559) (lf 954875282128011340) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 945844442500841494) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 1098969578073915430) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 115462277808210) (lf 3359007) (lf 3359007))) (node (node (lf 11879653543) (lf 9372062967922403770396) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082885) (lf 141304022384690) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250187) (lf 9076545764274534137878) (lf 16846250187) (lf 16846250187)) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 1144003925751349272) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702859460773) (lf 9298239976024551850036) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206611) (lf 1107960283043086344) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672183) (lf 909818395200110628) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 900815593925050414) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 111061480046600) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 129755929215084) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186097745982) (lf 9003074048749571244070) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8191210140627843072142) (lf 981902377450422358) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 141301338292306) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 1126007668512604228) (lf 2105567) (lf 2105567)) (node (lf 3375405) (lf 9224480037820018114642) (lf 3375405) (lf 3375405))) (node (node (lf 4094009381) (lf 9371765739143089799212) (lf 4094009381) (lf 4094009381)) (node (lf 8707854109071898132676) (lf 141303620386932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 1098989369820086294) (lf 130307497500845) (lf 130307497500845)) (lf 3482023))) (node (node (node (lf 112711552835717) (lf 1134996726765027356) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669479) (lf 8043708259921224646714) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 13557153932) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130745) (lf 882795694300626980) (lf 16712130745) (lf 16712130745))) (node (node (lf 1253401) (lf 963869287243235380) (lf 1253401) (lf 1253401)) (node (lf 9298010295745849426076) (lf 141303083008108) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369947) (lf 738672811790598166) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 135253487173682) (lf 3187075) (lf 3187075))) (node (node (lf 160532187676709) (lf 9371765723749927010320) (lf 160532187676709) (lf 160532187676709)) (node (lf 1646665) (lf 1098968479837356068) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 135249460641902) (lf 1925283) (lf 1925283)) (lf 3408193)) (node (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 141303619682414) (lf 5436465229) (lf 5436465229)) (node (lf 7449731119) (lf 1062939682348564516) (lf 7449731119) (lf 7449731119)) (lf 3219847))) (node (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 9372081006510169096264) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 13557252236) (lf 5973401685) (lf 5973401685)) (node (lf 139105067163867) (lf 9076861023945032040484) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120409073901723) (lf 918836589504331834) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 129753177768044) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 137449289400442) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 1098989372907094084) (lf 3522833) (lf 3522833))) (node (node (lf 3691372583) (lf 7822257240352062128152) (lf 3691372583) (lf 3691372583)) (node (lf 14027399305) (lf 1157562554328760358) (lf 14027399305) (lf 14027399305)) (node (lf 16175112393) (lf 738672805616582678) (lf 16175112393) (lf 16175112393)) (lf 3457357)) (node (node (lf 3288703017) (lf 9371783754641110941742) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 78074452787208) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 115459056353330) (lf 16577880275) (lf 16577880275)) (lf 734172510832263184)))) (node (node (node (node (lf 13221798021) (lf 810737553325326360) (lf 13221798021) (lf 13221798021)) (node (lf 168229171806259) (lf 7896026217641687826484) (lf 168229171806259) (lf 168229171806259)) (node (lf 981902380739747986) (lf 9002749773083725561864) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298262528114529304756) (lf 115459056582738) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3557007385) (lf 837764099630121004) (lf 3557007385) (lf 3557007385)) (node (lf 138001528610971) (lf 9372081016405773746266) (lf 138001528610971) (lf 138001528610971)) (node (lf 1794139) (lf 107761535320114) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 9224254833649393369126) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10551960982613844549654) (lf 1135019267223158860) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1515697) (lf 141297311399958) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 13557153842) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 129755928969324) (lf 3490079) (lf 3490079))) (node (node (lf 12416524453) (lf 7896017198347805163550) (lf 12416524453) (lf 12416524453)) (node (lf 130305886871749) (lf 1157540566109143108) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 945838390623223830) (lf 68727060930605) (lf 68727060930605)) (lf 3473761))) (node (node (node (lf 900803498022609028) (lf 783715955829489692) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134152768102564) (lf 9297996782744185028662) (lf 134152768102564) (lf 134152768102564)) (node (lf 9003002018649834406084) (lf 9002893888271801679880) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371822294) (lf 9002758795676143108132) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 100615985504407) (lf 963865988708352046) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107757) (lf 1157559253780561928) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 137452510609530) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099733975230) (lf 9076897053841562697766) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270353) (lf 1144031964036055126) (lf 270353) (lf 270353)) (node (lf 125907840311429) (lf 141303619993716) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105565) (lf 135253487370358) (lf 2105565) (lf 2105565)) (lf 3162419)) (node (node (lf 130304007577765) (lf 8855274919476792344620) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1157554860700041298) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 9002956946363166375958) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277173))) (node (node (node (lf 918828891648401540) (lf 783715955963707422) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 855785096552431766) (lf 9298113878533520130106) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415255) (lf 134149949194356) (lf 135804250415255) (lf 135804250415255)) (node (lf 16711884985) (lf 945866983428735012) (lf 16711884985) (lf 16711884985))) (node (node (lf 972865490711134344) (lf 1135006073083625524) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341791) (lf 88520753528854) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 945838394650017814) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 1098993765584617522) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063557) (lf 9372080975723843518480) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027399365) (lf 1125990077601628196) (lf 14027399365) (lf 14027399365)) (node (lf 2007269) (lf 738675011350724630) (lf 2007269) (lf 2007269)) (lf 3522881)) (node (node (lf 97318524477583) (lf 6863008546213539004462) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 1157562559563251828) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991998988336) (lf 1125990077131866148) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3391869))) (node (node (node (lf 10035389090458612408328) (lf 810740302842593320) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12416639145) (lf 9372062994310682837068) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 882795696313892900) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134042) (lf 9224471005331995918372) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 981886983952629915) (lf 981886984287633466) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 134151224279156) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 111061681422372) (lf 6376087639) (lf 6376087639)) (node (lf 3326229) (lf 945863681269973060) (lf 3326229) (lf 3326229))) (node (node (lf 100066833784994) (lf 9372062965723380514840) (lf 100066833784994) (lf 100066833784994)) (node (lf 129207314784459) (lf 17248632882) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712081609) (lf 8707601875600417259542) (lf 16712081609) (lf 16712081609)) (lf 3162451)) (node (node (lf 7583703081) (lf 9298086850338686091310) (lf 7583703081) (lf 7583703081)) (node (lf 8855378520966094717072) (lf 78074453278728) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727597867093) (lf 135250265948210) (lf 68727597867093) (lf 68727597867093)) (lf 783715955024183312)))) (node (node (node (node (lf 40133852274697) (lf 918823944382414872) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094074931) (lf 9150422829054728552500) (lf 4094074931) (lf 4094074931)) (node (lf 1744981) (lf 909818393321062408) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 1099008061786194028) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 151736094523416) (lf 963864889196724268) (lf 151736094523416) (lf 151736094523416)) (node (lf 1126004373065261210) (lf 9372081032898448162936) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1558312547588472923) (lf 9396142130) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 139104127525053) (lf 1098989370893828134) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014032031887) (lf 1135020366734786638) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105521) (lf 1125988427595989014) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 134149948997682) (lf 778333) (lf 778333)) (node (lf 3260709) (lf 135253487173742) (lf 3260709) (lf 3260709))) (node (node (lf 6789194545579406164104) (lf 9371765736944066543656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871693) (lf 1157559257807093828) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639371844329504812) (lf 1107967979624480790) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3244397))) (node (node (node (lf 86321394720901) (lf 900809546141335580) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772796967) (lf 9371900852629469298742) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 8707809033486695284744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050111280234678) (lf 111061680668708) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118208171532435) (lf 1135002774548742190) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107357) (lf 90170759151652) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 129751768219756) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056895) (lf 945863679390810162) (lf 1056895) (lf 1056895))) (node (node (lf 1319057) (lf 1144034163059310682) (lf 1319057) (lf 1319057)) (node (lf 1026932878649892996) (lf 1157532867380150308) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1777825) (lf 1098993767329726546) (lf 1777825) (lf 1777825)) (lf 3309875)) (node (node (lf 130303739076749) (lf 9371864818334892130348) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 1098993768604794962) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751535) (lf 1125982378402889750) (lf 8523751535) (lf 8523751535)) (lf 3375481))) (node (node (node (lf 96217938927759) (lf 900809546275553310) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651826838) (lf 9150666026733141884986) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134423) (lf 82472767733782) (lf 14430134423) (lf 14430134423)) (node (lf 69827377979451) (lf 1107996570014367780) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 87421711769747) (lf 954863187500105782) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341879) (lf 90170759168036) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 90170289405988) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 135247849963570) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113757855906) (lf 7822194189957278826520) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1712329) (lf 111061815795750) (lf 1712329) (lf 1712329)) (node (lf 15906676933) (lf 111061010399254) (lf 15906676933) (lf 15906676933)) (lf 3260741)) (node (node (lf 96768768655502) (lf 9150404811357684154414) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436416017) (lf 76974941159432) (lf 5436416017) (lf 5436416017)) (node (lf 16175177905) (lf 945847191548346406) (lf 16175177905) (lf 16175177905)) (lf 3539325))) (node (node (node (lf 114908697059465) (lf 918826693899681832) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622745) (lf 9298239990318203011150) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 90169349619748) (lf 5973286937) (lf 5973286937)) (node (lf 9298289549712696230074) (lf 945847186716246054) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1279072875734892573) (lf 1144016570873266234) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 466993) (lf 141304022548602) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 1098968478562287652) (lf 6376054863) (lf 6376054863)) (node (lf 3408153) (lf 9003074065242245660740) (lf 3408153) (lf 3408153))) (node (node (lf 31338833174565) (lf 9371756723147742019612) (lf 31338833174565) (lf 31338833174565)) (node (lf 128656686547147) (lf 7382384673) (lf 128656686547147) (lf 128656686547147)) (node (lf 136355549839560) (lf 9224110709665224228886) (lf 136355549839560) (lf 136355549839560)) (lf 3293523)) (node (node (lf 11879702673) (lf 9371900848231422787630) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 675614714251886600) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675405039931916340) (lf 1062957274534608964) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 900809545336029200))))) (node (node (node (node (node (lf 1335443) (lf 1080953530431176720) (lf 1335443) (lf 1335443)) (node (lf 11879653521) (lf 9371927869829187059758) (lf 11879653521) (lf 11879653521)) (node (lf 118211795902611) (lf 111061010284552) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641074869) (lf 115462278168658) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 1080956280485314600) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 9372081013107238862932) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 111061815623718) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 1125991174495420454) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224602) (lf 1117002669690388552) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564849) (lf 882787994900373526) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 945847190743040038) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 9076897070334237114436) (lf 3440925) (lf 3440925))) (node (node (lf 101716168335525) (lf 9298113862040845713436) (lf 101716168335525) (lf 101716168335525)) (node (lf 1495245659191222340) (lf 135247849472033) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1117024664285675688) (lf 8707610882799672016918) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3391835))) (node (node (node (lf 110510650499205) (lf 1080953530968047640) (lf 110510650499205) (lf 110510650499205)) (node (lf 7852171301) (lf 8855392017465150701620) (lf 7852171301) (lf 7852171301)) (node (lf 119311307530437) (lf 111059801620488) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 1126035157108605046) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650343447) (lf 810743601377476654) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 88520216608776) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 107761535664196) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 9076743931454231822374) (lf 2089087) (lf 2089087))) (node (node (lf 8191075032088930599054) (lf 1117009266760155220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 178125984563269) (lf 13557309594) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 107761669881924) (lf 1827037) (lf 1827037)) (node (lf 3522857) (lf 9076861049233799479378) (lf 3522857) (lf 3522857))) (node (node (lf 1417261) (lf 7822230229749414133804) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 141303083516012) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 9002893895968383074326) (lf 139104396091597) (lf 139104396091597)) (lf 3408241))) (node (node (node (lf 112711552868493) (lf 981874339434151964) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633159703) (lf 8855355991966666555450) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 91268995711014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130805) (lf 1125990074983792676) (lf 16712130805) (lf 16712130805))) (node (node (lf 963870386017198226) (lf 918833290969448500) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12684992669) (lf 13557309580) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 137448349712494) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 129755928952882) (lf 2105597) (lf 2105597))) (node (node (lf 1315079681447624741) (lf 1144052854756982908) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1687752) (lf 1157554857613033508) (lf 1687752) (lf 1687752)) (node (lf 1990885) (lf 1108015260235645036) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 1062952877965025420) (lf 9371909854331165917228) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972559) (lf 1157559260491448428) (lf 14966972559) (lf 14966972559)) (node (lf 62129856700463) (lf 882795697253416996) (lf 62129856700463) (lf 62129856700463)) (lf 3506553))) (node (node (node (lf 113260302041231) (lf 981874339568369694) (lf 113260302041231) (lf 113260302041231)) (node (lf 3825655833) (lf 9372080998813587701818) (lf 3825655833) (lf 3825655833)) (node (lf 16577650839) (lf 90170289389604) (lf 16577650839) (lf 16577650839)) (node (lf 140204713140459) (lf 9076743930354720194596) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 120409073885339) (lf 1135007172595253302) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 141300398669892) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 10335928430) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 945866985576218692) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 7896017195049270280216) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399365) (lf 141298385141798) (lf 14027399365) (lf 14027399365)) (node (lf 974959) (lf 1107970180795777046) (lf 974959) (lf 974959)) (lf 3539273)) (node (node (lf 3288719401) (lf 8855274920576303972398) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 84671925911560) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 1125991176643493926) (lf 16846332147) (lf 16846332147)) (lf 3506559)))) (node (node (node (node (lf 13221568645) (lf 756694357796782104) (lf 13221568645) (lf 13221568645)) (node (lf 32439284441139) (lf 9372062977818008420398) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 909817293809418248) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513076) (lf 135253487468662) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 8254873651) (lf 9372081014206750490710) (lf 8254873651) (lf 8254873651)) (node (lf 16711885001) (lf 1098969577939697702) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 882796793812254758) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1288081172622204950) (lf 981896879892283468) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 1548465) (lf 1157540563022135318) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 1107976777328672806) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 1098993771356258386) (lf 3408159) (lf 3408159))) (node (node (lf 12416524455) (lf 9372080982320913285148) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323595) (lf 111063829061700) (lf 130306155323595) (lf 130306155323595)) (node (lf 137454793089226) (lf 9224119716864478986262) (lf 137454793089226) (lf 137454793089226)) (lf 3375457))) (node (node (node (lf 110512261177481) (lf 734173611149213724) (lf 110512261177481) (lf 110512261177481)) (node (lf 103366442524836) (lf 9372026952319524274228) (lf 103366442524836) (lf 103366442524836)) (node (lf 134704470319301) (lf 909834885995724808) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775308983) (lf 7748380198661611896868) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252047979033067543) (lf 918829992434565166) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074909) (lf 945844441561317384) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 13557137518) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457138711701987074490430) (lf 9076861025044543668262) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270367) (lf 1080981569252753494) (lf 270367) (lf 270367)) (node (lf 112713432342661) (lf 141303083122796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826977) (lf 115462278070354) (lf 1826977) (lf 1826977)) (node (lf 3391789) (lf 1108015258624966764) (lf 3391789) (lf 3391789))) (node (node (lf 7315234853) (lf 7527109346167288709164) (lf 7315234853) (lf 7315234853)) (node (lf 8117504253868195217548) (lf 141303754604662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 1107996569074843670) (lf 139104127393965) (lf 139104127393965)) (lf 3506545))) (node (node (node (lf 112711552966797) (lf 1144003926019784732) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642742935) (lf 8855364999165921312826) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 115458251522130) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114393) (lf 9002893903664964468772) (lf 16712114393) (lf 16712114393))) (node (node (lf 1677910025) (lf 981883685752750132) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 17248125038) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 747680011045355542) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 137452510462002) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 9297996761853464100880) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477229061188648968) (lf 1157559255659610148) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1990819) (lf 1108019658282156148) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 3288719399) (lf 6862999539014284247086) (lf 3288719399) (lf 3288719399)) (node (lf 5436465225) (lf 141303753916526) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 90170289143844) (lf 69826438094895) (lf 69826438094895)) (lf 3244411))) (node (node (node (lf 1225023081257508872) (lf 1144003926154002462) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 8120639529) (lf 9298113888429124780108) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 129752707989612) (lf 5973401673) (lf 5973401673)) (node (lf 139105067032763) (lf 1098968476817408036) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073868947) (lf 927843788759089210) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292319) (lf 141303083024492) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 747687707626749988) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 1107996572161851460) (lf 3178773) (lf 3178773))) (node (node (lf 1324087980348211239) (lf 9371864807339775852568) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14564270217) (lf 107762944606258) (lf 14564270217) (lf 14564270217)) (node (lf 16711983305) (lf 7231862349700968775702) (lf 16711983305) (lf 16711983305)) (lf 3490125)) (node (node (lf 3288702993) (lf 9371864819434403758126) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 111060204978184) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 129752707727410) (lf 16846315731) (lf 16846315731)) (lf 734173610343907344)))) (node (node (node (node (lf 882795696314450053) (lf 819744752580083736) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1482805) (lf 9371765743541136310324) (lf 1482805) (lf 1482805)) (node (lf 1089988771796639890) (lf 9076536749378697986056) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298276040562678857908) (lf 1098993768135032914) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5704491033) (lf 900814494413422636) (lf 5704491033) (lf 5704491033)) (node (lf 104466222637210) (lf 9298276037806919712880) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626206978131) (lf 13557137458) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104664527069) (lf 945866983562952742) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 87421577519247) (lf 1144026466477916236) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515681) (lf 1157559254720086038) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 115458251046962) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 1099008065007419500) (lf 3522847) (lf 3522847))) (node (node (lf 11342749833) (lf 9371864810638310735902) (lf 11342749833) (lf 11342749833)) (node (lf 112713566560397) (lf 1157554859760517188) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 1062931982679687190) (lf 62129722466349) (lf 62129722466349)) (lf 3490145))) (node (node (node (lf 900812294115631236) (lf 810737553593761820) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134153036538020) (lf 9371783759039157452854) (lf 134153036538020) (lf 134153036538020)) (node (lf 990910679573217476) (lf 945866981549686792) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144050661371822262) (lf 9076545771971115532324) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 118208171548823) (lf 981880387217866798) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 10805690508) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 1062964970176479314) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153061709118423230) (lf 9224471006431507546150) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1319071) (lf 1080983768276009050) (lf 1319071) (lf 1319071)) (node (lf 125908377182341) (lf 135250736005238) (lf 125908377182341) (lf 125908377182341)) (node (lf 1810593) (lf 137452510625914) (lf 1810593) (lf 1810593)) (lf 3195187)) (node (node (lf 130304007577741) (lf 9150422824656682041388) (lf 130304007577741) (lf 130304007577741)) (node (lf 183624750727247) (lf 115459526344786) (lf 183624750727247) (lf 183624750727247)) (node (lf 9298240007368015970476) (lf 9076743922658138800150) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309941))) (node (node (node (lf 918828892453732493) (lf 810737553727979550) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107989974287311014) (lf 9371900854828492554298) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967038163) (lf 135249460822134) (lf 14967038163) (lf 14967038163)) (node (lf 9445854497302812229816) (lf 1062960573740580900) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320454294) (lf 1144013272338382900) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341883) (lf 10805788814) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 82472902443030) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 1108000964973576242) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 9371648634557661675544) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270277) (lf 1157562554194542628) (lf 14564270277) (lf 14564270277)) (node (lf 1876165) (lf 747682210605482006) (lf 1876165) (lf 1876165)) (lf 3547567)) (node (node (lf 105015105872015) (lf 7600878309163263246382) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 1157562559697469558) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323012656) (lf 91269800280102) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3416479))) (node (node (node (lf 79724190736521) (lf 819747502097350696) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 9372081008709192351820) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 111061681405988) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134010) (lf 9224480012531250675748) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 981886983818403986) (lf 1080966176089964602) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325151) (lf 141303619895412) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 945846091231412260) (lf 6376087631) (lf 6376087631)) (node (lf 3211543) (lf 9002956971651933814852) (lf 3211543) (lf 3211543))) (node (node (lf 100067236438178) (lf 9372080980121890029592) (lf 100067236438178) (lf 100067236438178)) (node (lf 129207314800843) (lf 115459526115378) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081577) (lf 738672809643114518) (lf 16712081577) (lf 16712081577)) (lf 3195219)) (node (node (lf 7583703057) (lf 9371873826633658515502) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1098956383531728904) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 137449289236530) (lf 68727597867061) (lf 68727597867061)) (lf 810737552788455440)))) (node (node (node (node (lf 40134926016521) (lf 927831143637172248) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325524299827) (lf 9297996781644673400884) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 9002758780282980319240) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511223) (lf 1126029659550466156) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 151738242007064) (lf 981879287706239020) (lf 151738242007064) (lf 151738242007064)) (node (lf 137451571470490) (lf 141303082745889) (lf 137451571470490) (lf 137451571470490)) (node (lf 121510733439179) (lf 134149814779954) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 1107996570148585510) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122606218076303) (lf 1144027565989544014) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 1157562553255018518) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 135249460641842) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 1108019662308687988) (lf 3309861) (lf 3309861))) (node (node (lf 3959808045) (lf 9372026945722454507560) (lf 3959808045) (lf 3959808045)) (node (lf 130306155323589) (lf 1157560357318737988) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639378441399271468) (lf 909834886935248918) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3309933))) (node (node (node (lf 95117487743109) (lf 918823944650850332) (lf 95117487743109) (lf 95117487743109)) (node (lf 34638307680295) (lf 9298140897932261146678) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269854716100) (lf 1098953083654619144) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2039929) (lf 945846087204618276) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 1144009973803499566) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091067) (lf 141298251169828) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1099008060846669932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 107759522054194) (lf 1056893) (lf 1056893))) (node (node (lf 1351843) (lf 1135039058432458864) (lf 1351843) (lf 1351843)) (node (lf 1026937276696404100) (lf 111061681578020) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2105553) (lf 1108000966584483922) (lf 2105553) (lf 2105553)) (lf 3326259)) (node (node (lf 130304812884109) (lf 8855392013067104190508) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448463) (lf 1157559258746617938) (lf 14027448463) (lf 14027448463)) (node (lf 7584211023) (lf 9076897045045469675542) (lf 7584211023) (lf 7584211023)) (lf 3408249))) (node (node (node (lf 113810124972175) (lf 918823944785068062) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107989974220062870) (lf 9298239979323086733370) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804116164759) (lf 111060741881878) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727731871803) (lf 1126010968523882532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 102815008792731) (lf 963870386754863158) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 91270270795814) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 91269801033766) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 137447141654578) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 9371720692151699734552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399305) (lf 141300801519654) (lf 14027399305) (lf 14027399305)) (node (lf 15906676901) (lf 945840594210144278) (lf 15906676901) (lf 15906676901)) (lf 3293509)) (node (node (lf 104465417232526) (lf 9297978763947629002798) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965201) (lf 882782501905924104) (lf 7583965201) (lf 7583965201)) (node (lf 132507057660081) (lf 1062940781860192294) (lf 132507057660081) (lf 132507057660081)) (lf 3359103))) (node (node (node (lf 114910844559503) (lf 927833893154439208) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622837) (lf 9372081009808703979598) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1098968478428069924) (lf 8120901657) (lf 8120901657)) (node (lf 9372076526007534436538) (lf 1062940778772709414) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 103914386186381) (lf 918844286085726280) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056825) (lf 88521022029846) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 1107975677817045028) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 9076861041537218084932) (lf 3424537) (lf 3424537))) (node (node (lf 22542605918217) (lf 9371765730346996776988) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491853515) (lf 8657944626) (lf 128657491853515) (lf 128657491853515)) (node (lf 136355549839528) (lf 747680004871340054) (lf 136355549839528) (lf 136355549839528)) (lf 3342675)) (node (node (lf 16174686383) (lf 9150548926545760272430) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 675614718278418440) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407238955171892) (lf 107762475188292) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 918823943845543952))))) (node (node (node (node (node (lf 10872832132) (lf 1144003925214478352) (lf 10872832132) (lf 10872832132)) (node (lf 16174686377) (lf 9150666020136072118318) (lf 16174686377) (lf 16174686377)) (node (lf 120410819158163) (lf 6125057697579801018376) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664461525) (lf 129755929329772) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252850312) (lf 1116985077504344104) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341811) (lf 9298239994716249522262) (lf 4228341811) (lf 4228341811)) (node (lf 14564368585) (lf 945847190608822310) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672121417788) (lf 909834888008990758) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939724) (lf 1135017068199903304) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564833) (lf 882787998994300950) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 1062940781054885926) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 9224480030123436720196) (lf 3473693) (lf 3473693))) (node (node (lf 92919941079177) (lf 9371909845535072895004) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495254456089575501) (lf 141303753916466) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 16846266603) (lf 747680008897871894) (lf 16846266603) (lf 16846266603)) (lf 3440987))) (node (node (node (lf 92919001325701) (lf 1116982327987077144) (lf 92919001325701) (lf 92919001325701)) (node (lf 93091568025198314593337380) (lf 9150539922645040398388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771155) (lf 74774173073416) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975031351) (lf 747687701452734500) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836387863) (lf 819750800632234030) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 738678858701897736) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 1098986070614114372) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243729007) (lf 9224317884044176670758) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8191210140627843104918) (lf 1135023665269669972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178126521434181) (lf 17248632986) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 1098986070748332100) (lf 1827033) (lf 1827033)) (node (lf 3244331) (lf 1108000964973805650) (lf 3244331) (lf 3244331))) (node (node (lf 3288703013) (lf 9150395803058917769260) (lf 3288703013) (lf 3288703013)) (node (lf 130305886822541) (lf 17248632942) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 945866982489210902) (lf 139104396091565) (lf 139104396091565)) (lf 3441009))) (node (node (node (lf 95118293049477) (lf 1080953531236483100) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407757334) (lf 9298077849736501100602) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856315822102) (lf 9530605618) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 136905775554777) (lf 909834887874773028) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 963870386419859607) (lf 927840490224205876) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091053) (lf 115459526590546) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 1126034056657453172) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 13556891698) (lf 2105593) (lf 2105593))) (node (node (lf 160531650773029) (lf 7822203192758487072784) (lf 160531650773029) (lf 160531650773029)) (node (lf 1753288) (lf 90170758905892) (lf 1753288) (lf 1753288)) (node (lf 1876131) (lf 1126029658745159788) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 1062952877763625100) (lf 9372026947921477763116) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 999913480378728590) (lf 1157560360003092588) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8523735119) (lf 111061681520676) (lf 8523735119) (lf 8523735119)) (lf 3539321))) (node (node (node (lf 113261375783055) (lf 1080953531370700830) (lf 113261375783055) (lf 113261375783055)) (node (lf 8120639543) (lf 9371864833728054919240) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 10335911986) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204713140443) (lf 9224317882944665042980) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 102815008776339) (lf 1144014371850010678) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 13557309582) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 134150754517108) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 1062960575888064580) (lf 3457297) (lf 3457297))) (node (node (lf 3154452519) (lf 9150395792063801491480) (lf 3154452519) (lf 3154452519)) (node (lf 14564270277) (lf 1157559255793827878) (lf 14564270277) (lf 14564270277)) (node (lf 909351) (lf 1125984579305291798) (lf 909351) (lf 909351)) (lf 3391821)) (node (node (lf 3288719377) (lf 9150422825756193669166) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 738668413341433864) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 107762474844210) (lf 16443662547) (lf 16443662547)) (lf 3539327)))) (node (node (node (node (lf 11074117765) (lf 774708756306296856) (lf 11074117765) (lf 11074117765)) (node (lf 168228903354419) (lf 9372080992216517935150) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605361344659) (lf 8707601867903835865096) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618382004) (lf 137452510724218) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14161240211) (lf 810742501865848876) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751533025091634) (lf 9298239996915272777818) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564270233) (lf 1107976777194455078) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245757) (lf 9002893904764476096550) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551960982613844549654) (lf 1080976071694614604) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1548449) (lf 1062938032812687382) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 1125991175838187558) (lf 14967038159) (lf 14967038159)) (node (lf 3440927) (lf 1108000970611015762) (lf 3440927) (lf 3440927))) (node (node (lf 11342766217) (lf 6715425577628246376478) (lf 11342766217) (lf 11342766217)) (node (lf 114912724082829) (lf 141300801765444) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 882787994900512790) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 110512261243017) (lf 756694358065217564) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098981675520925860) (lf 9372080995515052818484) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 8707745983091911983112) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805995245751) (lf 8707610890496253411364) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615582834835) (lf 927837191689322542) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107765) (lf 1157540562082611208) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 134153975726196) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889951) (lf 9224434977634488516646) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 270365) (lf 1117010366271782998) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 10805788782) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810649) (lf 13557153902) (lf 1810649) (lf 1810649)) (node (lf 3457325) (lf 9224480056511715786868) (lf 3457325) (lf 3457325))) (node (node (lf 11068532865974057410596) (lf 7600896322462261133356) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8707854109071898132620) (lf 141304023040122) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 8707809041183276679190) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539313))) (node (node (node (lf 774704907479523460) (lf 756694358199435294) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135802505322663) (lf 9298086856935755857978) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577667287) (lf 129751902683244) (lf 16577667287) (lf 16577667287)) (node (lf 16712114361) (lf 9076680879959936892964) (lf 16712114361) (lf 16712114361))) (node (node (lf 84628054252200188107210760) (lf 1080962877555081268) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 134151224262772) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 82472901951510) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 1062964968028782642) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 9371864802941729341456) (lf 95119098552453) (lf 95119098552453)) (node (lf 1477229061658451976) (lf 1107975676205760545) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 133056612303010) (lf 1126034056791670900) (lf 133056612303010) (lf 133056612303010)) (lf 3473729)) (node (node (lf 4228243495) (lf 7822230230848925761582) (lf 4228243495) (lf 4228243495)) (node (lf 7583965263) (lf 141304022384750) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 1098968479367594020) (lf 1974385) (lf 1974385)) (lf 3342715))) (node (node (node (lf 1225023082331373585) (lf 774711505823563816) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 8120639513) (lf 9371927886321861476428) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 137449289384058) (lf 8120901719) (lf 8120901719)) (node (lf 138005018534075) (lf 1107975676206366756) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 837756402579759250) (lf 954865386523361338) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325175) (lf 10805690478) (lf 17114325175) (lf 17114325175)) (node (lf 9298154428528259072156) (lf 90169483345956) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195157) (lf 1126010970671366212) (lf 3195157) (lf 3195157))) (node (node (lf 100617059377319) (lf 9371909843336049639448) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416455883) (lf 141300398063666) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711983273) (lf 909817294748942358) (lf 16711983273) (lf 16711983273)) (lf 3359055)) (node (node (lf 7583703085) (lf 7822347324439237607470) (lf 7583703085) (lf 7583703085)) (node (lf 14027399313) (lf 945833996200853512) (lf 14027399313) (lf 14027399313)) (node (lf 1126035163149394130) (lf 10335666226) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 756694357259911184)))) (node (node (node (node (lf 1122313) (lf 837759151089598488) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 7822257255745224917044) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970819895442) (lf 9224110701968642834440) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2023543) (lf 1108000967389790290) (lf 2023543) (lf 2023543))) (node (node (lf 5704687641) (lf 918828892922937388) (lf 5704687641) (lf 5704687641)) (node (lf 137451705696443) (lf 9372063014101892137072) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626341195859) (lf 115458116829234) (lf 67626341195859) (lf 67626341195859)) (node (lf 139104664527037) (lf 1062960573874798630) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014032031895) (lf 963883580894396494) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105529) (lf 1107967979624341526) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 129751902421042) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 1108015264262176876) (lf 3178789) (lf 3178789))) (node (node (lf 11879653513) (lf 9372026940224896368670) (lf 11879653513) (lf 11879653513)) (node (lf 130306960629963) (lf 141300398407748) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 82470754467862) (lf 68726792233005) (lf 68726792233005)) (lf 3514795))) (node (node (node (lf 900812294652502148) (lf 819744752848519196) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1098981675520925860) (lf 9371846809433940754486) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716114) (lf 111059802112008) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117028513516011702) (lf 9224119724561060380708) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118209782161559) (lf 1080959579020197934) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 88520753512470) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 115458117058642) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061708849987774) (lf 9224480013630762303526) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1319069) (lf 1117012565295038554) (lf 1319069) (lf 1319069)) (node (lf 1026937276964864197) (lf 141303754211446) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1777873) (lf 1062964970310697042) (lf 1777873) (lf 1777873)) (lf 3227955)) (node (node (lf 103915460010125) (lf 9297996777246626889772) (lf 103915460010125) (lf 103915460010125)) (node (lf 1504262754990161999) (lf 141301337931858) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 9298226494919463764140) (lf 1062931982814380054) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342709))) (node (node (node (lf 918828892453707908) (lf 819744752982736926) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1107989974287310998) (lf 8855419042361449857082) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976631447) (lf 137448484077690) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 111061681160228) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576584) (lf 837769597188259894) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 10335928449) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1098960781980893206) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 1099008059235991602) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 6641539518842936737816) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 141298384650278) (lf 1646789) (lf 1646789)) (node (lf 1876133) (lf 84672462077974) (lf 1876133) (lf 1876133)) (lf 3178821)) (node (node (lf 855780697969049742) (lf 7896026214343152943150) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448785) (lf 738667313829806088) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188794928) (lf 882796796765044774) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3473789))) (node (node (node (lf 97316511015053) (lf 837761900606865448) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622839) (lf 9298140911126400680014) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 945846091097194532) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501002938) (lf 882796790993535014) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 981886983952621714) (lf 1116994973108994106) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9371806279240076607646) (lf 135250735906934) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 1062939681543258148) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 9224317900536851087428) (lf 3326231) (lf 3326231))) (node (node (lf 1384489) (lf 6862972507520915324956) (lf 1384489) (lf 1384489)) (node (lf 1053962173398221003) (lf 141301337702450) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16174882985) (lf 9002749780780306956310) (lf 16174882985) (lf 16174882985)) (lf 3227987)) (node (node (lf 11879702701) (lf 8043735274921919152174) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 6051207670890045292552) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 111063829004356) (lf 66528305913909) (lf 66528305913909)) (lf 819744752043212816)))) (node (node (node (node (lf 40134926082057) (lf 954852741401444376) (lf 40134926082057) (lf 40134926082057)) (node (lf 3557187621) (lf 9371783757939645825076) (lf 3557187621) (lf 3557187621)) (node (lf 5704933445) (lf 9076545756577952743432) (lf 5704933445) (lf 5704933445)) (node (lf 8121147479) (lf 135250265948270) (lf 8121147479) (lf 8121147479))) (node (node (lf 151738242203672) (lf 1080958479508570156) (lf 151738242203672) (lf 151738242203672)) (node (lf 137451705688218) (lf 17247879201) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003542139091) (lf 135249326424114) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 8707809049979369701414) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122608365592731) (lf 963886879429279828) (lf 122608365592731) (lf 122608365592731)) (node (lf 9445588753034933305504) (lf 10805788722) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 111063828906052) (lf 778321) (lf 778321)) (node (lf 3326245) (lf 1126035160329830518) (lf 3326245) (lf 3326245))) (node (node (lf 483373) (lf 9372062974519473537064) (lf 483373) (lf 483373)) (node (lf 114912724033677) (lf 1157562556342026308) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 7748515298953851863062) (lf 132507057873101) (lf 132507057873101)) (lf 3342701))) (node (node (node (lf 112709673787525) (lf 927831143905607708) (lf 112709673787525) (lf 112709673787525)) (node (lf 30239992635415) (lf 9372026953419035902006) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 82472902688790) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 1062939679261081636) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118209782210711) (lf 819754099167117364) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 91270270779430) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 1126029658610942060) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 1098986069003108402) (lf 1056889) (lf 1056889))) (node (node (lf 1368227) (lf 1144046257687216240) (lf 1368227) (lf 1368227)) (node (lf 1026937276964839556) (lf 141300801503268) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1712289) (lf 1126015365093998674) (lf 1712289) (lf 1712289)) (lf 3391797)) (node (node (lf 846773498580074636) (lf 9150539918246993887276) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 1157560358258262098) (lf 14966972619) (lf 14966972619)) (node (lf 7584210991) (lf 9224470997635414523926) (lf 7584210991) (lf 7584210991)) (lf 3424633))) (node (node (node (lf 113811198713999) (lf 927831144039825438) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515577) (lf 9372026955618059157562) (lf 1515577) (lf 1515577)) (node (lf 16577716439) (lf 945838394515800086) (lf 16577716439) (lf 16577716439)) (node (lf 69827243499579) (lf 8707809048879858073636) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120407194837147) (lf 981884785264377910) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 141298385403942) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 10335928370) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 1108019656671526962) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 6715425574329711493144) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1777865) (lf 945847192018108454) (lf 1777865) (lf 1777865)) (node (lf 16443547845) (lf 1062934184521990166) (lf 16443547845) (lf 16443547845)) (lf 3342661)) (node (node (lf 104465350049934) (lf 7600896323561772761134) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448525) (lf 945832896689225736) (lf 14027448525) (lf 14027448525)) (node (lf 16174948529) (lf 91269800771622) (lf 16174948529) (lf 16174948529)) (lf 3383707))) (node (node (node (lf 97316510998665) (lf 954855490918711336) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416524441) (lf 9298239993616737894484) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 1125990076192342052) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 91266847490086) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 954873083104755784) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788214909369626001440) (lf 1157516373765963798) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 91268994973734) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 1098986069003452484) (lf 3490073) (lf 3490073))) (node (node (lf 10920724719606218145800) (lf 7822338307344378200092) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 128657491869899) (lf 17247879218) (lf 128657491869899) (lf 128657491869899)) (node (lf 131956697792680) (lf 7231871356900223533078) (lf 131956697792680) (lf 131956697792680)) (lf 3359063)) (node (node (lf 11879686313) (lf 9371909855430677545006) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 9002686722688942260232) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576213) (lf 1098986071553638468) (lf 139104664576213) (lf 139104664576213)) (lf 927831143100301328))))))
set_option maxRecDepth 524288 in
private def p34056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3644b480952009148617d86c30d9228fc3628a430a7a14cc80985930b2226ac51c9011201640241d88045009a252c4be813303ea136415a85210dc6406636890178e0603ea808c6c30d8e290429c831d062e09bc808901581b225a2805c6c30d8e290451d84750d8a290c2f986c9147e404c2c88a390b2626ac17d86b906360c4432187bf0da61b948058fbb1566252c2a981f50c2a14847ff81c8a0171b0c3638a41147611d43628a430be61ae432187bf0da61b943648a3f2026164451c859313560bec29e8533201614841b483b08a4301144a581330a41404e17d836315614046136826f133600bc4b4500f8c8640362f8843ca01707cc0fa899b005a252a804c2fb0d861b2451f86c514860cac51c859106d22ac251ac1f50a430f7403942fb8aa2148436186c714821b2436285390a6616bc51a82fb08ea11e451d8a37065610d2803c1f507ba175a800c2af0d110bee51a86c90d8a14842d785b10d8614cc18e831120020bec802c97d009a042217dc58f0d861b1c52086c9147e1b1452186b90a720c7418b84d9056a1a247fe87d305f609b413786d1133625a43d280d90bae00bc1ec8a36a0031b0c3638a410d8a290c29c85330be217cc21b8a3a9ffb0ad426c86430d123fd63de8fed8faa1f4a7ddc53d063a0c6c0228088946b28d47a7c6c70d9215f2568c71d0ebb1e2c3ae4a358d921b1429085b10d861b1c5208a4311ce0c5c188830915a2153c2f68f97142a17d47fb8a3495a3179c2a745218622148418b85430d8e15243628f4f1fd9148636186c714821b145218ad10a4217c42f98ff5147616242a186c90d8e1b1429e857d0af605347dd85b88a433ff40a0858f0d861b2451f86c514861ae40dd89ab03de0acc0d7872d0e5e1b4436a87a50fae1a2429085d69ffb2b442c485490a86163c36186c70d9228fc3628a430d7214f4299831d062204244be84d9056a1a243e986d10f4a40043058ffd1f7616e451c814d07aa266c801c1f30bad4006188831704612b462a485430d861b1c52086c51486285430685f51fea2b427ffc14d0af93ff63638ffb8d9215ea51ac29714693fe632e8b389fef2f4c1468b829feb150c2c786c30d8e29043648a3f0d8a290c35c85390a663fb40a081bb135616e40f782b3035e0e9c397843d0daa28ec3eb85f309a21a227f6c6c30d8e29043628a43062e0c4411b8a150bea2d367f68b4c9fe73e043de4ff197a215945e54fef8a660c7418881089eab1b0c4738533063a0c5c188810912fa001c7aa8b4d046e28547f6c21f17053d563618539063a0c5c7aa800b1476036404a89689e8317b47a04feb978607445b14fe9851a3d927f3c11501e13f9631a8bc69e831b14361867309723d027f1c45b06913f8604780069fbf08940a54fdd851a08427edc6c30a2a15027ecc1ff029a066a7ebcfab0e993f5609b810481c303840034fd38aae05727e4c5231f921e427e7c5231f9e1aa27e8c5230d5a3f3e7d3878c9f9b0b0409b80e302093efe09b84e11f7d3f2e17f874d1f931b4c3df86408fbb1f743ef87d09f8f04dc15d82e3063d3d761758f5c9e630c4c1818f309f8b155c0af4fc38bca153a7e0c1f703893efe28485409f7b121c21b4fb58a123ee47da4fbb8656138c1d64fb989b6137419f4fb78e960bfa7dac3e106aa15027d4cfa905fd3ece09e813f03353ec62f186349f5f17a43194fad851a084a7aec16f04a5267e35d86bf133d1bd67ae86f49f571b4c3df47958dae1e54291473189aa165c0d783890e621db63cb876c9f531d247d3c7df0fb93e963e586f49f47066c0bac13f02e93e862aa833c9f3f161c2db4f9d83fe0afc0a68abb957a2aec18f4f9b83fe0afc0a681be96a72d4c5aa831e9f3317a42a74f97829a3e5615f822e9f27161c7c8c5510a9d3e3e15f81ff063d034609c80d09f1b161c2a74f8b8e120bfc36b87509f130b8c14a4f879cb6159472b40d78272123c06b4f858272035a7c1c6c90b520fa410185e08d5b1aec3564f818faa1c0a7bfc6c10baa3df617f87a90f561d3a7bdc7d50f493de63bb87cd8f721f323bfc5610a9d1dee3ef877e8edf1e8c3ef876e8d9b1dec2fe86cd0f693dde22c86369eeb1b2436286c3141e282c2c889ec9ed30c6c18481d89eb70c6c1888013002207227abc53d063a0c6c02280848e5317ac7ab46cf8d9e1ca2390c6cf0e413d2600680069e831b143618f491e823da4339471f8d9e1c7a7a0cf411eb53d1e36486c51e8d3dce0088395067d3dc67a287728ddb1f243764f6f8bea17cc7b6c2111ec60ff27b5c78b0ef51de63d087789e833d047b4c5e91e6d3d9e1ab857a9e8f0e4c2d74f419e8e124c7a486c70d8a1b0c33a82851ece08e47a04f679e6e1b1c3618633087e3d942b38bb69ecb0ffc1098f638ef61e2c39d4f6197a210745ce4f478bda3d1a7afc2411ea53d763e587349eb7159c5bf4f598022001a7abc6c70d860c5c18486330c6a11741294f558a7214cc009843c9ea708fc58c4f518e661c5e3e487169e9f08b43064f4d8442084239cc7a10e713d2e3138a0c9e931b1436185330a5615242c58f3d0cee12fc7a3cf431e6d3d163e487569e871b1c36184590c653d0631a8f369e7f06b45a44f3d86220c2414a47278f721c9a79dc5491e73116c20c4f378ad2159c5e64f3583a22c4a799cbb703a22d82798c13f03ad) (ReplayFast.packedGroup 6 0x1b0c29c831d062e0a244a7810d1306015c0a68a230126054a086c53d06360c740438059028216e436186c514ea1b2453886b90a7214cc18b8311008226ec0f7859305662a7455881af0e561cbc36d86d50e161f5c06c81050d1225b4066851b1622043408a899485130164007806b0512053402942898d8614e418e83171446054c113c6c70d8629cc13586c514ea0abc3648a7103ea04cc02c800f0282245435c8533063a0c5c188830908fa024c4c1810514721b4439f87d3044e0a2417f874d0da61efc31f861701c2001c524808b041a095c17c42898d861b1453a86b91356265406e80df149229bc14484cb0d0926ae361891505a626aa51cc6c70d8629cc13586c514ea0abc3648a7103ea04cc48a86b90e960bfc07080071492036c16989948daf14f418e831b005a022202cc6c30aae1b1c3648533063a0c44084898300b215f20a9c0d912d9016636186d7144616e43628a750d9229c429e831d063605340a981951376022402c4a378aae1b2436381890af927b64f68b628daf1b1c3618a7304d61b1453a82af042a155c3648a710a7a0c7418d831706121b5c30685e30afa06540c4808904aa253c17c813303ea0f743108b8716d2159c11e8f7e8daf1b0c3628a750d8e29cc2fa86d693db09544b4c24105f11b5e2ab86c90d8e15f40c48b670ace2f2a2dcc5b90dae1b1436485b50d8e25a40a6815782ae15f22dcc6d70b721b1436189150d8e29cc53a8a2312fa17d44b4855d02be06245e586c306360c240ec8b6703a227b24b4c6c50d9225a42da4a15864a2b440a349ab81c229224bec6c90d8e1b142ac860d0a9216ba36bc6c70d8629cc3628a750dae17d44be8a228daf1b1436485b50b1e1b0c53886b91356260c020894f026607d41ee85d70f5a1b5c374806e93571b0c3628a750d7204bc26c82b513371a243ec86d70e1203ea3d4c6d50f5125f636283170d9216d40dd83110be208da2dcc6c50d9216d42c786c70d8629cc53a86b90a720c7418b831112fa011c4c1800901b2266c4b68a2308fa09bc7fe85f1001e08da2dac5b90a8616d24cdc6c70d8629cc13586c514ea17d42c786b90a720c7418b897d008e260c06c8ffd08fa25b24bec58f0d8e1b0c53986c514ea1ae429c8533063a0c5c18889690016055451180d9021217d4135896d130625ee23e8ffc92d30c6c18881be92970c6c18881c080b303e40d2859300b22b2a3b1c6c90d8e15f4017857a8eaf1b1c36186348c2b1f0c3d587628c1f18542a2860e8d97025c04a897a8b0b15442bd42fb801e001a17cc6c30d9228fc17c8a3707b21b1c52086c5148616144d585930d7207bc2eb87a50da21cb44be82fb178a17d450a82b3062e0c440d78141046d1616361897d0d8e290417c86c514860c5c18886cb0bea285411b86c90d8e055c0a685848e4b1b6439246cb8d861b1c52086cb12d209bc4be86c9147e0be451b847907b20bec3628a430d7214f42998bc50c8616443e18a390daa1d8c4a583510eae0c841d8494b8d861b2c4b482f9146e005c00d8fbb12951b2e361897d05f6266c36588e70a7214cc18e8317087a10dc06a8f5b14770234003499b92fa1b2c36186c9147e1b1c52082fb0d8a290c47385390a660c7418b83111356164c5e285f5142a10f411b80d90aaa00340ca815c92fb1b2436382f920191d5e36186c9147e1b1c52082f9146e11e41ec86b904de190c3df86d30eae04c4372897d0082252c0fa80728eaf1b0c3648a3f0d8e290417c8a3708f21b1452186b91ffa40242c8894b008a28e2365c6c30d8e290417c86c5148628ec2f986cb1f42000400890111ea91b2e36286c314861b1c5208a3b0be61b2451f82f9146e0bec29e8533062e0c443658a39076240445e2859313560114026894b12fa402c136826b0eae266a808c6c90d8e40362a9857a8d9716441918b9485f30bec36186c714821b2451f86c514861b2c51c859105f228ec2f98bc50a422e542a9860b0bce107c5d945218d8e1b1418b83110abe185419f801304590be629083210d861b2451f86cb14720f543628a430b2213543638a410d720c5c18883890ece1dac36886d50f4a1f5c2eb82f903de07cc34489ab133617c42fa8757942a053411b45218a42005c29c86c30d9228fc3628a430d9628e42c882fb0a660c7418b80d9086a25a40668b11011a116c06246cb8d921b1c29c85330eae1b2c195857d0aa610f2365c6c30d9228fc3ab899b0a42005c3628a430a720c7418b86cb0b2626ac7dd894b00324052365c6c50d86290c3638a41147617cc1c082fb178a154c36550058116001a3abd00505f640345e283810ae24044365c34b05f61b1c3628615042a2de410787330d961d5c19283571729404617d90050ae240345e28521002e1b0c473853d0a7214cc18e831706560eac06c843512d2179c066854f16220dc47f1500d8d861b1c52086c5148614e429985f10be628ec195843ca00b148400b82fb0d861b2451f86c5148614f429c85330b2640444d58fbb129640141d8804d12fa402c51d9013201a4022809c521002e1b0c3638a410a720c7418b847d2029402636286c314860ad426c81330d8e290435c9008a0171b143618a43056a136409986c714821ae42f984752013190c80c87bca00b1b0c3648a3f0d8a290c2c989ab0a42005c29c8533063a0c5c188832b1476)) (q (ReplayFast.packedGroup 6 0x2ec00586db846e17c432140bb862e1b0c36386c9152e11bc49f86b90622001c05d82310be218fa28ec31d062e14e406c80170d861b24371812f005e29a41ed807084b71b0c364874b0d8a2a6415a812f0d8e2a5c35c80b5016e265c17c826705b20bfc36186c902ae28b43638539063a0c5c06c825b0806254401485828807011c36486c303e207b44ce8f9b138d096e36486c3005600bc4a881f11339055e38686c30d9204bc3638a97012625c40ab851d08de2a243e280b5016e265c17c82d90225055e36186c90d8e2a5c13586c5153217d43de810f8d72190a05dc6c30d8e1b2454b80b1015e2a2431182f8808f1b0c3648a7312e2055c5168f530176096c36186c9008e265c5398971026224fc299831d062204140708403000e297c3e880e305a61b6c548870b09f2043a201c6c50d861b2454c86c7152e055c51685f5055e096c49f86b901c2001c52f80e31522132c32e868481771b1436186c90d8e055c516825b008e265c5398971127e0c5c18480a3014e029454482f904ae18bc04989890fa6001c04780bb0806157c30647d38a660c74188810482af055c3ddc317062228dc116474d8d8e1b0c7d847418d8e1b1421685e70c151cb617f80cf0e9a1bf63e086fc84b71b0c3648a7312e20c5c188800f0022096c2a986cb845a089a12dc6c30d9214e4299831706223dea023c6c90d8624fc3628a990d8e2a5c18b83110612011c12d82570172001c0078011045a28b42fa8b4d0aa6089a12dc6c30d9229cc4b8893f062e0c4412d80071eb2003c1168403080b17ac7a144038d8e1b1429c8533017610d4307425b8d861b24184852b063a011c0ab8251024e185c3638a9714e625c4137847d02621b1454c86b901b6023c4c480bb09b20ad42f880fb1fe618fa023c6c30d9229cc4b886c7008e18d42f185eb01771b0c36485390a660c5c1888231086e3d6a023c2f90d861b245398971127e14cc18e8317062202ec003800f045a28b47aa86c90d861b1c54b893f0176001c202862315120c4418b800f045a28b40088a7312e21b1454c85390a66024c04b89891502011c02480dd01be10d420180590b6a297c5488677021a19741068ed881771b0c36386c9152e14e4295831d0612096c3118a890176119c047812684b71b0c3648a7312e214e4295825b0116023c58c84671f89096e295831d0612096c09340db8a660c7418880db020910165c386c90d860c5c188800f045a2d4410f8a2c84b7028c0ab81630d861b1c3648a9714e625c4137847d0d8a2a6435c8533063a0c44184825b020a17c44c4863f09b20ad43dd87bd0db61b443a087d3048e1a141678ab082af1b0c36481571f7624fc0038a7312e2096c2f886c7152e09bc23e86b9080a1b443de8642880b1b1436186c915320c440ab8fbb127e001c0458533063a04144c482b509b229cc4b88131202d096e36186c90a7214cc18e8317062202340458231086e04143658a8082af3eec36186c914e625c449f83170622282c003872d02ae08c436486c70d8a1b0c29c852b062e0c242b0825b04a6182c17c80a9151210143ab846682af1b2436386c50d8628b40ab856104b618320abc6c50d861b2454c86c7152e17d40ab472d8d861b243628a990d8e2a5c3968a2d0bea055c5398a0b0d861b244b8872d0d8e1b14520825b8d921b0c29c852b062e0c242f185e704b6119c59b4fc581522a227ddc6c30d9229cc4b886c70a7214cc18d83170622003c0048011033615f42a98f7b887a08dc7adca81012e28b27aac1051ea7024c4c44f358aaa15ea505caff0d921b0c7b48f3514152d8e7eb82fe966f2a2405482f895a3155c2bd4a738f8a29cc36486c30d8e2a5c05880af01162a2417c86390c462cda3a1c7c7048e1b643a14a7394e61b24361893f000d2ac632b829b14bd2a763ef874094e714e418e8317001203623e2c31d062e14e406a46ff8f8a1e5c37f4a7183d2175a537c5f52001055e5c18b67062e0c2458a825302ad161636486c70b09299e291806f0daa1e4a373ca490f191b5636a86e694931f7c3854a418aa6183251fc6c70d8a1b0c2f186330c6a183421f8239042a28e61fd8f63041d288e36386c3135527b65888b79062e0c2412b8bc704860be24ddc6c70d860c5c184825304aa178c4d5c4650c651cfe36386c50a8e1534306410d8d921b14361810d0e7e2a620a2c145132b2b44193498396f22f1c18b830913d925b609e856102bd253e4b9862312dd252e36386c50d862a6c3118a8c8e7f16544e5410d8d921b0c08645b9970e3d4c5b4410d8b22165c4e3405980b216e436186c914e21b1453a810d0b26252c4dd410d8b722de402c8b450d860434396c317062208b2395c36906751b4e194828995a205220abc23f05f1054e36c86ea821b087c51140598d86245402c800f021a3f4c0a9810d0d8e1b240ab41538d86043402c800f122a3f12086c1410d861b1c3628a750d9229c435c810d14ce0f640a989bb02a215ea113c6c70d8a14e4299860d0c1e179c21a415383de164c15981af0bae3dec396410d82821b0c3628a750d9229c40868017005a253c09981f507ba01cc37186d10e5a054c511814d1376164c15981ae82a71b0c086802f12da00b44a786c714e61b1453a85f5044d043636186c714e61b1453a8317062204342f885f50462288a086c059001e) (ReplayFast.packedGroup 6 0x2bd403986da880706fc1d685b4846f089c36286c3063a14e42998317062208dc06c843d145e25d404b8a8480e71b1436186c70d920c7429e831b00e6254c043836315a101ce039836300e6002c0358195006901ce201800f0d8a1b0c0398a6b063a0c5c29c80d912ea089c2998741131a02545428357087901ce36186c5063a0c5c29c80d912ea089c3638a9b008e006c03986d11565100e36186c5063a0c5c29c80d912ea05041138533062204244c6809501262a14517843d06421b1436186c71536011c18b8309154601cc00c8a6b13420cac7ce84028dd70e54028407388fa0f740fa8133003601cc1a886eb0eaa1d923a0c2270d8a1b0c4a2831d0a7214cc18b831101b204144ba8007011e3ef41188a85012e28ba374c5390a6610f2368c2270d8a1b0c29c85330642108c36846db844e1b1436186c7153614e42998317062208dc21e8a2f0bee2a12368c43d15091ae63d685218f2e1ba2197c1f507ba01ba113c2270aa61b14361832f0ec625d2197c227002e17c436286c30d8e2a6c02386b9026209bc23e86430f7e1f04372832f146a254a197c6c7044e40442a986c9005a15f2113c553063a14e418b831101b21b441978227021a1484007822c8a431b0c3628975128a0c7429c853306224014082898d012a2a1451d8434865f1b1436186c715360c7418b853901b225d423e826f0be21ae432186d120221ef43ea876706420cbc290832b14ea011c1ea86c50d86251418e853306224014082898d09ae0e12290c6c50d864044197831d062e14e406c89750da2154c2998311150a0cfc04a898d020a022c36d432f865a0cbc29046d1a0221b1436186c7153617c418e83170a7203644ba826f0d7211f432187bf0f821e9c2a983571e9e1b441a08a7d008e0f3c2a982270d8a1b0c35c8317062208b40c4814d139607bc2ea85c51ed2283a368c6c30d8a0c7418b853901b225d436386d10bc618ca368c6c50d860c5c18482570fa6290a199c5e302ab154c2a7410d82aa0ccc086808b0da2100a39fc45b01851b4636886db8d8e1b1418b83110a3a001c1988013045a183a28ec317062204f4116873e821b0554201810d05f20c5c18486d104ae178c363855f0d8a182c1958ffa83930034395410d82aa08e43a681c90db61b4402c810d0d8a1b2428e86d18a7a14cc1d683b10b121b4236dc55f0e8114762da89ec839308e43a6831d062e14e406a83110a6604240aa85f1008e1b1c361852b08ce07243e987c50b261b6c4c5851d130d1f1636386c31392271428ec6230a391b6e11c874d0a7214ac23385f102aa0c44299831d02120c5c06a81c90fa61b2436386c50d861b6c545809501522a0c58884350f8a16d23e9c6c50d86252c28e8a8c8db71ae44bd41c9808e1b1c36286c30d7225744aa897312ea25bc4a782b309b2099c2c9846f0db61a220aac6c3063a0c5c1998311063606fc29c813d03920554003808b01aa14cc08487d3138e255409786c512ea136415a81c50b1e17c435c899a8fa70ccc188831b037e04f40e48155000e023c04586c70d8a0c5c1848b03161a2674188831b037e2c0c09e81c5039214e429582390e9a119c7af8aff02e63e6c4be87d3044d271e06581c906220c6c0df8333027a0554003808b011e14cc18e8109038a163c2f886c70d8a1b0c35c85390a5603344e382f90e9a02a42338a8d151625ec4c349c783920c4418d81bf02aa1b1c36285390a660c5c18482570bc618343058f9b083610d44a88aaf147e2aa24cec2f904ae265e2f18a3f0836182a4c4c7d90e131e5c384497b84de25ea4b8c5e30a9d25461ac8036929f1b1c361894e8fa71b1c362860f0f8b0cac1a3415582aa004c113451d81522c62199cf3d0665072618d83110ac215640e443338a661b1c36286c30a561f143e984c309821c0c2f388fb0a3a1584306860b080e001c0aa833308051f4e29983110d8a1b0c29e831b0bca19d42c58587075e071420143338a7a14cc1b986d107620ccc3a0451d86220c6c0df80470d8a1b0c53289b90b26147456583730da11f1656c8b270d8e1b1429e853307820de41bf85430a9216241a2860b06560ec23a5c08d0bce3ce207dc6c50d8603ea38ac6c50d8614cc29584c3097e161c2f686748db31b6438a470396720a3459146d18d921b142ac85b084db3df42eb410f829a089a05dc6c50d86283c5028ff913d5011e36486c30a660c741888047017604244c440fb8b0e19e205dc12f0d8a1b0c3648a9909b20ad407d86c30d9202ec4b88093145a0c5c188826d0e061b443de86c30d9202ec4b886c7152e11f4137810e8e6306fc2d840bb8176028c3e246fb856a136434286db9fea18fa28ec311063606fc201c6c90d8a01642da810d159509b62f8823081771b0c36480bb0da21c0c3628a9904b70ad426c8157825e03ea05dc6c50d861b2454c82b5025e011c3638a970d7214f429c8533063a0c6c37d87bd02ae28b405d897108fa09bc0678017012a022454089510032006c4ce8a6904b605040a689c7201e07b4190832b00b20f5c398425b8d720c5c18886da817714e418e831701aa011c36186c70d9214f418e831b0176254404480290056160a05dc6c30d8e1b2454b8157145a100c05d826d0a3a267205dc6c30d92055c516825b15121b0c36486b90f7a1b1c54b846f0a720c7418b831101b2))) (q (q (ReplayFast.packedGroup 6 0x2b262118cb8958f2b24563831e8edf1dbc2ea4fb1883a17f27d4c48b01a93e8610185e09f3b3eac3214f9b87c60d127cbcfa90d5525b621f83488453064c114896c9f1f10fc3e04f7d8aae06541b1857e9ef70fec7afc34b087e0d1a7aec18902e13d6e1ef83c695170da45454f558afe3d4e0fe8aa89e8f116c7f1834707c23d1a7a5c75d06513d1e1a38ab306be12aa7a1c5ed082e105422484aa9e7b19f433982bd0d453cee0b785829e6b09dc32a4b39967201425a6c35b06890976121821284b30974181825896730b140e04b378bda0d6c1af84ab1566105c22a842b0a812c8e1208bfa963b15fc2bd82810ca912ae24f84ab0a812c66008833a962719ec35183010d6d2c0e2af833a95ff10b456cc41515a3000419f4ab38bda1062558c18d049205ca557c3e90bc12aa61f185e09547062c0b84a9b81e204dc07f8540953310841fd4a978bca0552549c57102e52a461218a3c951f090c53b4a8d86a60d1233cc357068919de33c85490ced2a2e0068fa095131c4c17f4a859f561f82541c357068d2a062bf857b050229f6241865494f315542a74a778442083a53ac25514e709d40614a71835a052a537c23902ee05ca535c27304ad297e1488a5e94d3088c1074a6587d6021a52fc293063d295e2768a51859204223dec7bd1fda1a120c1c18302e129363c9873294970e9419f4a439ed61c72520c2c70d4528f610f87d4947310841118a3892a31794346867a8f83107c3e047df84421f5610787cb9ea2052a3e4c41d07f51ece09e87b28f830fec7b883288eff04f42f2877e8f73083c37a80ac8f67003c80247b18ba61ea43c846fb8d7a1bea3d5c2731eb91cae360872a8f4300344a84227899e089a385c6bd0e151e5e35f8a6e8f171b04538478984f23e3a321c6bf0c85190635f86408d531aec35446ab8d761aaa036c13300d918fe35f863e80df04cc03745d78d82175a067c131019d1a1635e86848d131af434446838d7a1a0a343c6bd0d0d174e36085d28e8f1e5c3c447138f2e1c4a39ec7470e791bde3a386f68de71d1c37946df8e8e1b7a378c78b0de11dc63d587708ed71eac3b5472f8f561cba3c0c7c10f011d863e087608f0b1f543c247678faa1d9a3a2c7d50e891e0e3ef87828f371e843d947998f721e6a36ec7cb0db91e4e3e487b08a471e6429147918f26148a3c7c7910a451e363c785228ea31e3429142ff8ea20bfa3a7c74f05fd0446096811080e304cc0384113825a044a4fac58b13e925561ec89548ec7144c3b1494f8d86253a3e2c6c50f89254e09d89528dd7004437540db8272036a51dc2b91f81038615780e0865f04cc1974a358d82401a518c2791fb128be13c8f96811304ec04440838276020a043c13b010d021609d8084820704dc0814107826e041a095c1350255049e09a81268bc31b242f040d982720362069c13901a5035609c80d482e304fc0b84a2d8b123d1a351c6c50d4505ce09f81728d6f1b0c35b46558d8e19520aec13d02b9283e0468f3a82bf04f40af415b827a056a0b0c13d02c1049609a8124825304d409446b58d861ad2359c6c30d651ac636186b08d431b14350469f8d8a1a7a34ec6c50d391f4e09d87d2871304e41c4475589c23f32391c7c10e451d263a482fe8ea70bfc3aa87529417045403241df8116045407b41db83b60c140ef4a0593fa2d924b9c16f0af91efe36286c30f7d25be4b7897512e527fe02386c90d8a27fa4b9c6c50d8625ca4ffca4d0cb629ea4fecb7f04822f324fac6c50d8612ec2f4867293e71b1436189df13ea27cc4ea865b1317262c5b549db896e0dfa4ebc5f313f5274e36286c3096a19ca4c6c70313190c7618e852b061204a4045812a939712ec339497b92f625d436282f912f6196c51e49c78d921b140238a8f0cb6295a4e2c6a70cc126862c88058933b2d945bf823f1625262e5c5823f163916e64c58aff0b72090c5ab499b8116045406449998c0e1b243618a4d0b8629424c6c6c90d8e1b0c4ef89eb13ce27944e9861d0b822f324c5c5b904820914581498793ca196c504494b8d8e1b0c4a589870c3a186c4eb49878d861b1c4a582f90c4627fa4bec11500d125ee36282f91462196451949758cbe1974039497392de29e432d8a7692df1b143618a4b14a21964527495d8d8601cc502865d13d5181e2e685c5008d17fe2ff86070a9d2556360900292a70804042494f8a161ada4a5c9db1e9627f23e9c3f10412021a3e2c2c90d411d961f384dd0a81175636085d48ec704e405a812a8e5707a42e94109826e0422385c2b50d0d1b9e00685550e550e2605b827501b508de240850f07c21502113c32307a60e22082c5230dce044a070c6bd09a217e434440db890a0352039c7c5046e01cc36286c3128a011c18e85330622089c00b8075000e254c3b2813303ea0f74038898d0dc2041407080db01c61f7c532899915261c2c16984f90221089e113831706221b0c36285390db614cc21e8a850d8e2a6c3e985f70ec51f4e36186c5063a0c5c29c80d912ea089c36d8533087a2a1411b894506222acc04a80cd131a2c548028104846f1b6c004800f046d1f1636286c31fde1d944c647bf8bd219d23b2c6db044e1b1436185390a660c5c188843d150a02643b1c231145d1d360e78f7e8e831c5407d407380e61b6e36486c70da30d5c79a4073844e) (ReplayFast.packedGroup 6 0x1b1c36286c30aca03ec08684050eae18cc11c843f16e62e8c7f48659017616ec504410d81f62e1c14680bb0d9216ec4f240fb8d8603ec0868b87051a02ec4f5410d81720c5c1848757144628dc12940fb8cae14cc29580fb080a12f405d895c81f71b0c18b8311170e03ec5a8828d17a208bc1108a1e81f702e436386c50ab2182c18e89bb05f216e408680fb137615647a7431d8d8e02e42ac86c50c160c5c1848175021a095c36580fb8a7214cc3d987150e9610d205cc60f017202ee2e485bf008d02e636d80fb02ea08e405c860f0d921b142a285490b62069405d831d173628dc5b787df16750c762f285e3173e1a9c5ce40bb81f605c40ba80b90d921b142a285490b6216bc2a686c70d8614cc295831706220c240398a0d063a1b5c5cd85e50bce043412b839b0096401414b84bd01751b5e2f885f5145e274218ec6c70d86283403985e3145e26345cd40fb81721b1c36185390a6603ec0398a0d063a10142f186db128d0c7605c831d01f602e436d86d6928f2e6c21989d68daf2d6418b830904aa25a45b740fb81f617a436b860e8e8f15945e846d78ace053e2b28b6881f702e43078317061203ec4dd903704a60d1c0a7856716b1053e2a286c50d9215242d7854d07260cb48028b26821f196c50140fb81721b1407d86d708ca116c0a789dd021e1b6c5cf46d781721b1c361894b0c720c7636d8b9c829f02e430785450d8a1b242a485af08ca053c3538b9d07262eb20a7cb6b17aa09045c5410f8c1e02e42a286c50d9215242d785330a561a9c32c8b9d072612f42dd8a0081f702e430785450d8a1b242a485af0d8e1b0c299852b01f610142f18639021e0c744c585bb1412281c32c814f14022dbc1c984bc8c0f0dbc25e431d97062c5411f8b66829f19647b78b0d047e2d82087c6c90d8e27642e0903513a903ee36485b9133902e608783210d921b142a285490b6216bc2c786c30a7214cc18880b9073640ec0a786570bda10cc07d836f07823d5c084831d13f627e44bc89f7128e133481384f70e8e126a18ec423083e2ef207dc14f0bda40ec05c810f0c1e152407d866f06fd03ee29983210a7210cc18e80fb0976181a317c97713bd181e599841d16550c7636486c313f627e42e089ee829f410c81d85450d8a1b242a485af01720e6c08783210c1e16c42a686c30a7214cc1888309052e40a451786d7029e25ec30b840508660c741a4862f08ca05d44f9860712ee3fdc2e38073131b17d44e849778d921b0c81989ea863b0c4418482970d8e1b141b780071fde0c7407980bb0e06278c4e689e113d2279c4bb826b0bee11d432c86fa92f715342a485ef12f60d1c206800692f728dc1888309052e0c5c12a898d06de0d04003894b011a2f542dc897a931b0c44184829713b62632821c3110a8a1b1436485490b5e02e41cd85b1063606fa81bc62f206e116c2f7503b8172151436286c90a9216bc1cd90290dae16c418d83112076410651b81bea07f0d2c2bd503d8aca2efa81dcadf0c1d1b5e1e080670dae0d127a7d0290d921b1c18d83171f460d8c2bd4a2d977e1a9c5e047418aca2f5205cc3210a8a1b1436485490b5e14f429983ad0b6201140258f4f0a9a001c02681bb0c1e0694295831106121d042f484bd052e02e451683c702560d24079862f0e0605d44cc89f3017640ce2e089e4945b151436486c700ce40d436386c30c7208e45b98a3d167d02e636386c30a7a14ac2328639069202e451647418642151436286c90a9216bc29e8533075a16c4022804b1e9e1534003810f06220c242f7903301160a543a050338a8a1b1436485490b5e14f429983ad0b6201140258f4f0a7214ac18b830904ae119c0ba9033068d3d3e2a680070a7a14ac1848fe1081a02340938349145b018c1e3410f8a8a0c8408786cb862e0c4436549fd833640a2087c5450d8a1b242a485b10642043a4cec5bb13b1043e0878f4e8c1f151436286c90a9216bc2d88ba7145a2e5c4ce860f16fe0e044fe85691799183e5b2860f02e127f620285e90bc62edc5e78bcb083a40ea307cb7f034a0e0436386c513fa2f2c2f285e7179e2edc81d841b0c1e08540a687d5169140ee194875f0eb61cf43bc821312ea0ff24fec1a513f940e611086d293fb2d943ef8a371691267611c817516ca08e436386c313fa267423286388f471e8c7d386ac9edf196c7b75037862e0c2412b5035868215ea819c6c90d8a15142a485b10b5e14f4299831b062e3d3c36d8363075a06ec0cd4adf83a22b7a818c7a90fc51cc636486c506360c4409e854b0e6140be0c381708c0f181c36486c70d86281c2e08a0c8eff161c3bf44038d921b1429e853306360c44201502d8b120e6c1bd4a2d8ab628b2815c5f5179540a62a88f4ea04f07d41ee87ad0bad409626d84c2a04706340b9502183fa178280fc1db03ba07e40b9501d85e204a280dc02f04fe036280cc48708fe0d0a572cae315ca150280bc5ed0972023c20b5015869615fa809c2eb202309d412a500f80d20194806c1fb0111402e0658036a01306247ae817302be09c4803c2eb04ad400e08d81d500d140067f68fb69ffb08e40b94ffb831205ca7bec557032a0d8c7be815d068a080c5544ff985ce0a527f9c5570a9d3f6620d84109faf12e40478ab29fa709146674fcd856e0a527e2c12700d13eee15f81f7063d)) (q (ReplayFast.packedGroup 6 0x3dd42e380fa8b332d742b38ba68537164c4d24299853615c42ab80b905322e9459f81ad174e0a6c0bb85550aa62e3c5d581470e3a1c6c7b58739068e10fc2b28bad080a1f243cc429b8b321e8c03985bb0f4626342a286c90d8e1b143618a7b13320a6c31949998d8a1b243d1898d14f61b1436386c9152a01cc14c8bad0b06186c1a08a868f471e8c14c89a113322ebc3408553175526862cc82990aca2eb24ccc6c30d8a150c2a28675050a19cc24982990d8e18cc31a8405087e08e45d18f6516e526362aa853d053214cc05c83ab0f4616644d08999131926862e38072933317044d0498d8b8e011a3d1c0b905322e923bbc739041d166614c8ba685370d042c1429985361e8c4c687770b320a6436385390a6615542a98b9708662f2c20e89be8f471ddc2cc87a3131a0a6436285390a6615542a98557172e10cc5e58b49083a0fec4e087730bea26624c6c0b90b3226345e147a3817216645e187a3131b06b42ab8b488f47166421f85450d861b1c3198bcd0c3e10fc2cc85450d861b1c3198bcd0c4a27223cecbc7035a2d423bbc59905322eda3a0c7a30ba9166614c898d0e821ddc4d780730b761ddc14c8553177a16644c686c90d8a14e429981ad1686158c2198b93084629fa3bbc7410b3226342a286c70d8615542a987770b261a042cb804717361a9c5e88f8f0c651dde29985530a720a642aa84330aae1d042a286c90d8e1b1436180730d4e159c05d85bb0b8e282453f8a7b1ec218cc31a877713460d0479d47778d8a1b1c3648a95062e0c442fb822f145516663a08299131a166403986810eee26742a286c30d8e1e74319843f0aaa154c3e08b9a8eef154c5de45998f3a1d044c682990eee26ac2dd8599135f154c3408bbc93570a643cf873d0f331b1c36185450c6a08e45bb85530aae083c5de822116851dde3ce8741131a26ac3bb89750cb216743cf86cf0176068a2cdc7990b35268e2a98b668eef151436186c70c6610fc1ff87770f32268c2ce49ab8e82151436186c70f3a18cc21f898d0a860e041be849307fe1ddc3cc89a30b7616624d1c6c70d86151431a82390c6610fc340865b1eca154c5c1479d8e82263414c86570f3a267451686a70d921b1429c85330aa62f443408555173a10cc20e85bb14fd2676023859100e51e762b28bbf0f3a154c5e8479d8d0216743ce875d0aaa2e7420e83288e831d0405c831b062226742aa81c10d861b142a285430e8219cc14c899d12d2154c5cf8bc10d921b0c29c853317a610cc20e89c30b7626f24cec6c30d8a15142a186730e291d0614c85450a861b1436185330a560c44184874109820a5433a4741933a268c3a0499d89260a642a286c70d8618cc31a843f047226745e08b8b07fe1df439e820f0e2a2d542a9822117a526762a1874a931b02e44c68b110a8a1b1c361856513562f1a4c6c0b9133a26324d1c5450a861b1436189ca933b02e4596854505322ecc36386c30c6a27d411c8bc916f20a342a2898b0172084c39d8f6b0aaa154c1fd8b95083a2f124c5c0b90d8e1b0c21f84430c662f1a4bcc0b90d8e1b0c11c82431fc90a662a1860f12f20a6420283c11315266638b814a931b15945e3498b81722bb457d8af90d4e01cc340855315e925e614c83c115e10cd625b837c853702e418d83110aae070214cc5430c1e0c4418489db0532150c4ed860f01720a6c2a189db0c1e1c0c19a495d807e022219ac3350a560c242a189db024e151c05c853d0a660c6c4ae862f03ba01941bf837b076200fc4c5800692bb0fd44bc855712b9262e205834892bb02e45e18b49035a02e436386c306360c440e089b90c3226d2317c9990c5d0a6e2b1855f130e2574188831b01720704184829b0d921b1c36286c3062e1c0c11789af137226cc4da89b7134617048154987872a0dea19ac45b06691ba62ca8593148d0cd604685470a8a105400383350aa602342a286e9082925ee0e0804e92f32f342028bb692ef04fc2a7496981720c6c18b831106122f240d68b5292bb2b2c0d68abc8b0b002c2c2494b821203ba3abc6a7179516160c3815c817302e41a5858481731b6c05c4403844a052205cc95d0702100c5c786c70d9215442be80b90eae05bc51b817708061b143618969034a16c42a48635129525a62018a15167d257636386c90aa215f405c875702de1b1436185af0a9218d4201894b975a15945d347278e4e068a4a3c16f03b11efe2ac854e8eaf3da405c474b86220c243df89f50529183e2f689d28807162436486c50806183a398c3c12059100e2a885890d8a1b242d7839b01720c6c1888309208207621fcc25702e503b61e081dc81731544076858901721b24362854f0b5e0e6c398414f9ed61d7420e83271ebe0fe207dc5bb13e103b618d83170e961d5c4fe86c30d8a02e407d85870cea19cc299852b029e12fc07586db0e96100c3ab8ba70d9214f400480ed0a8e16bc2d8804500c60f1c56f88af0f6722f42e088b6829f1d5c07d8587174e10147a0814e8eaf03ec2c380b9027e3e42076c0ed000d03ee07d8bae8e972e9c07d80b9027a15742a785870e2b159c51b8b6a8daf04f42ae854e8c1f15442d840fb81f62e9a2dcc28d16fd0c7636486c5130d043636289c70b8604344f142f9804a0222087ca350d720cba086c5c3021d03ee32b831106120a5c36d80b90d92) (q (ReplayFast.packedGroup 6 0x162c307874b043901ce110814480b303ec023858b0d8a1b0c18883090ce619d425d8294808f016438a80b90d860c6c18883090176011c03980ed0bc60a5c0868bc3179a2dfc2c9828d0ad20edc4dc410d86220c2402c80ed052e178c05d8073008e1c5405c86c30636159c2b28bc7170e2da42c9828d146e07044dc40ed86220c2414b8715017601cc08680ed1fee1c5405d8073021a03b405c8681051a2de2086c0b903522f0a076c0bb00e6011c05c86c306360c4418480ed178a164c4dc81c1146e07645b381d113d503b636386c30176298c039810d07ea14e429985f3086e295205dc1a306220c2414b871501f60c6c10b80bb0b8e0c7407689fe842f16ec0d1c311061201640d182970bc604341fa871501721b1429c853317862f2c5bf8681051a085c52986db0865085e5e580fb0532106c20e8b971ee62b320d1c1a3179a186410b81a3179a02e45e186c706360c441848297133a26d42b483b7838228dc5b242178e2a16e40d1c0bb0e2a0c4418486a7052e16ec18d831d03b2068c51b853c83470c6c18487150172068c14685bb06220a5c18e81d90d9226844d9410d80b21c5405c8217021a179c2f5852b076e2f0c3538bc68a571d5c5e843b7842e016408685eb0e2a068c1468681076d068e0d18b7e876f0c441848059021a0a5c2f582170d921b1418d831714ba0edc51b81d904aa27a451985c314090ede188830900b2043414b82170bd61c5405c86c5063607044db81ad0a7a1a9c5a4410d842e1c5405c805906220c245d98bb7021a178c5de829716ee0a34295421780b21c5405c8073042e178c2f58bbd0d022eca10bc217043b40f45db421780e6016438a80b90d8e1b0c18b83110612179c14b821716f22f144c1828d146e298c11785f5143d085e02c85e700e61c543408ff083531a045e541a38d4e2e1a086ca2d176d016605c8059021a06a459680b916f2022c0478b1113da2ecc4bc87991316068a0d4c0b900b21c545e1810d16f21b1c36186a7178e18cc31a843f04722cb40478bb30f32068e51c8bc4821b043405c805917861c5414c86c70d8a14e4299831b062e0c441848b79052e0a3431781d9027e001c5658f59001e08b45a286cb043e2f1421e8a1d143617cc50b410d817201645e1871506220c245bc8297051a043405d80fb053204fc2a783750172016438a828d0d8a1b0c59680f715da01844f489eb0cb2278a086c0b9178603ec14c86c50d860c6c18481d91fd627ac45489e90cb2153c1ba810c817b052c52183fc80b3016438a829901721b14361831b06220c2414b80bd0346153c09e81c11126228c32d88a083471c5402c831106120a5c05e829901721b2436386c506362dfc14681a30d022f2c3068217035226ca10bc05901f61c540d1868117962dfc146831106120a5c05e86c30b22085c4dc89ad0cb20dcc4d842178d8e0a64362860d01721b2418d831103533ffc0e041a380b203ec38a8b7f051a0c441848297017a02e436486c5063629744db81c1038a068c52c8375149e0f3c0d441a38d8a1c5414689b70d9229740d18a4707aa06a636286c914ba01cc54f82990d8e15f451b814d1ed22d943068a1d13d207345e58217043a0b7c7bf41a380e613dc24986c5136e1b1c53086c914ba03ec38a838106e201144b7894d079e07d42ce879f0d9e068c30c82df0e8102f607d86c90d8a02f45bf828d035216f452e86e906e20dcc4b78a5909ea1b143648a5d079e1dbc1db45bd81f61b242c98597008e291432c8373138d02f614c854f027a3cfa02cc715053202e436486c506360c4418480bd12ea01642a7813d03820a5c44988f50b2623e202cc715017a124c07d831106121c0c32c804700b20dc414b85bd12dd1c0e38a80bd12ea1b24362831106121c0c14b8a5c8e0716ec03940bd8e2a02f434080730d4e0c4418482970d8e1b0c295828d170e18cc14c86c90d8e16ec2e3903513fd14ae34080730d921b142dd8a5c817b0a6436386c50d8602f4319852a817b0a6436386c5017a14ae3a3860b0c1a106c10a851d85321b2436385670aca2da42be857b0db628dc0bb834b173a2d4429e8144880b1cf410840bd887e1c5436386c30c6a08e405e8b831fd210145de40bd8d8e1b0c31a831106120a5c14c86c50a6614ac18d83170c16106c3dd81d90e52094c05f80bd12d21474260870313c5147629c8533062203bc084851d1eb210d218ec31d008d25a6394829903a23ccc51f8b568f771b1c14c86c50f761832144c289064d1c5614c86c90d8e15f414c86c90d8e15ec1b18bcf0e2a0c6c18b817703360a6436486c70af61b6c51b834b173e2d544b481470e3a1d7419389bb0d962f4a4ddc6db08462e7a4d7c17702bd26ae28282e11f9d268e17086aa934328dc0e0499d8d921b1c3628a610b26296a4ccc43f1471265e04784b901e1263620084be8f93152c2a6867301d619d23e1c07500650a6e14d8a248f47055c19786d50e0d01664ce80588f3b09bc23e86410baa1ea43e1479985321b1c36289968e7306b40a34599847e083a29ec0b90f3903ee5d3859901722e9436285390a660c5c1888a370db62cfc5c780fb0aca2eb420285e90bc62e8c2198b73175e2eac11786810442107451440fb8a7a14cc05c86db07560a6436486c70af615f45d38599174a1b0c2b280bb175a18d4319816f0682) (ReplayFast.packedGroup 6 0x281456a4abf8aa619142bd4abd8aa619142be4abb84de11f47e549a38a0a268a3dec7bd0c852ae631486b68f1f1e3c55bc78108892a7e35f826f08fa3f2254dc6d50e9d2a5605282651512044a543c3950022261c1be8145067529fe0c78173006e160413a852a94f7162c25a860f0822138c531c9d30175298626e895094bf0d141a48a5d869610fc4e54a5b8842107c7264a5984f6122c06c4a5189ca294252acb8504422d3a529c0bf0a26049a527c04d12f110c621784310175292e1c9837c948f06b43e54a45868e0f841a44a43857e08b23dfc5e30f7d28fe16381f7037d28de1be83df06fd28d62c385e50d1619ea1d7c4dd075d28ce0e18896945f00047f34a2d864e1d6c3bc89fc9457146435949db811e276c25b85490831288e0088a4a943f15242a1860b04fa184a50ec39506f128362c58f3c8c5f0f7c2f683110bda2acc317841693fb107c1fe49a788b20d22363c009000d02f624985350a5a27f41fa80bd097e283456289a70d8d286e1ab85550afd269e008830f063204dc09d804f00a20e9c0e0813500c6158c29f8319060e17840ec835712f706242bf46c7827604d409b86c7009e000400780ef050a2dc459e897b17191b1e4fb81a503761b1c59e89a7171927de09d8137061e14fc29a8319075601544fb81c0942f00040284a0d817a2b9a504c1d900c527de09d8137001e014205ec0bd12db281c55a40bd940e04ec09b86eb13fa0fd44b6836f00a2003c02a81a5092627dc56d80bd15c1269e20f80bd843e02f24bdc21f083e3db24b6c96d027604dc18783190b120dcc5048ab500aa014400781c092db25b45068003027a04ec09b830f063240b44bd496d92da269c29689fd07ea14ec2338348934f27f44d383f50a5a14d450d8a17026e04d425d89ed01dd286e0458a17952e13024d3c9a7141b04ec09a80651569269e1bd838113fa04ec09a813709261bac03289a692db0ccc4b649a7941a269c579496d86f60e044fe813b026e124c4b686eb140e0d141a4834b087e0ffc3b98f45064a283629d852d0a7e14d4572496d863e2b045678ab712da0c541878319060e08e411f8abf068a19e40b9834b158605dc0c4841d15760884144496d92da28e2504c13b026a0192503c13b026a28161e080649407159c5af4a0182fa28524fec9fd027604d409b8a01140e28145014a07862a0c3c18c8307158e12dc55c4a03861e0c6450187310381280e09d8135026e280c02a4a05801e0144501c36f00c928064fe8ae9096e2b524ffc21f0f971f2c10849fd964a04d409b830f060e2e844cbc08f132e1b124fdc21f0421256610f89588e7f04d409c808d0e7d27e6322860c93ef14ec296853f0a6a2b9420f8ae893eb055c7ce870493e705dc2c049f18a0a0b8408849ef856a1a124f6c30f060e0a5a4f5c5530c8a16024d4c3e5135127a613c827102e5279e2a28549057e0b0c2db49e5801e06ec0b0498d89b6141c4c649e383aa0a524f0c0ef09c204220e3c3630689070e0e1830d038d277e01b803109020fbc05d49dd83ea0f742ea49d985e2146435b49d784de18fa4eac5190255274e243847f068d274622a8348939b149429883c6836f06e40d980b8836306c40db80b893970fec7b8832693930bbc28886310d6d271e1e0837a9387162c7cc49c1849a05d24dfc00f073606ec02949bd830e002c2ab8f5d02be16144ddc17305d609c402349b98ac6057a4dbc2f50a3204a24dac4df0d4126ce17786b49363062413b8172935b15844b849a983f6017c04249a7883a1b224d0c1fd0b6126766be808b1ba9262e1a283490e97141c3a549838d0217f24bcc4eb021125d60b0827902b925be0058187129925a627180ba929b057415f815e8f771194062479f805203623ccc5150d691e2613f80c080470334011476f8a12143c20c4765896a2aca3abc18f02e11d2e24081a88e8f0aec0728fd48e830e441aa80ba8e530bb405f851302551c561768517078e04ac1f080bf068d1c0e0ff82b901711ba621183268db706242c046cf8de61df2365c13b0272002c0c380308d930ca47b883fc8d8f04ec09a8137061e0c6418381bf03822dc458f8589073601441be800109761b1614b80ee8d870e0402846a78a260492317c47f0c33143c05d460f896a0df22e3c62d1e6916f6046845d0bd610522ddc2cf04c23eda2dcc4d90b2e16860ab89890d0d167605980d48a83144417786310d6514f6248828301b114e610480888a67120424780c48a57124406a451d8ae2153a255c56b0a9e16842f043b781aa03643738439087a023422e85eb09b6106218fc46506910c762ab815a8637151c2be4317874e2c62188c4dd09c6105a184c05700a20804043429f831a0a761258172808f011c7dd4299808e2cda11bc0471e8d08d60238a9a8467011c7a1421d808e12aa10bc04714bd06a602387648347011c11b4145808e3ed2086c0471f7d03ee023878881db011c7e340bb808e150205cc047063d01ce14e8301053d016611a830b0465011e05c80470aca01cc5e1404781f6011c2c5874b1e6e01642f280b90d8e1b1418d831706222f345e88b8716d228dc0e0822f0a7a2d44110851d134e17cc4d4407385321b2436380fb008e162c3a5857b069615f40bb8f37017601642f2856516fe2f2c5b286db146e2e5c5a4841d035a01ca05dc0fb008e))))) (q (q (q (ReplayFast.packedGroup 6 0x160e1a08aa90b052b4e0a48b11044a346a549c3210a8a150c549838f073210f4547834906de1042547c45b08aa02ec57b8af315a62a3c5704a9386f60efc5494b5188922cce1af83468eef0c84307854306520c9c1c0834b068e0d1422d845508922a4c6898cd11a66090c69882250a8e1c6c5a88b6b166617f404f80070eee007c0048bf095270df41dc849d01762bdc2b28aee8c1f151422c8347069229142b6835f0c6e18cc12785150f320f1c3078399096a10f420849b3936633f42b28cf893672b6c67d832108b22a4c1a38b7906be10f427189b319e52e5e379809e8eef083c3ea873b0b2e3d2a38dc1490eee1c6a599c00116d6028459987d497270bcc35a4b8b83fa160a3e3c6d90f8d2d463db873d16a12e0e26f869c96d71bc439d8b51841e344a0dec0ef098506d60de81b50171053e0d68fde81a30a240a78b6b1a760c8421c82251a5a34e42b28d3d15260a7c2a88b8319a62fbc06880cd12c52a963af8a278e3e1cf45c5414f829e34c40a78b6b064210e41128aa5144e1d7c3ad871f0e7a1de43cd81490bf605dc0b9823907f6083c30f8ccf15263472513c2250aa20c9c6898cd106962ddc5498ab1068e195421f8a270d9a35143108a38954b08942a88aa50ebe1d6c38f873d0ef21e6c0a4814b07f617f40bb81a5087e05cc1a382390ad6083c14d8d16954b0894194832706960d1c21f83fb0ee61bb45a8809f0012063c805414f96d60c840a78d490aca3534549829f0aa22e0c68d8bf519ae10e406880cd043e258a369c2211715053e5b58aa5044a053c3af875b1e8a1c7c39e8779029205dc0b9823907f6083c3698cce829f15442a18329064e0e041a5837d06f6124c1dc814f0e3a1ed40a485fb02ee18f40b890210b052a962a18b930ebe1d6c379877907fa0fec249843f06fa0dfc51b83470b320e641df835f01762a945cac0cd044a027a5c9c5510a860ca41c0837d09260ff45c1877316a31bb4112809f16a203345f84a4d949a17f25c7c71d0e762e2e5c581488d9b08841fd86cd0ee61c5c7a2814b0b2e0ca25c5c1771ffa083a369c5430e661dcc1fe849306fa0e0419486d30eb605dc3cd81730bf608e4128861f041e34725c3c55119ed2dae5b58cf2970716641b181c7031e0ee40b881732042171c2c14b6b99f2159467e8a9319ea33ec190843916d52a4e576825115252dae67c856519fa2de421f8b6a96ff063c01b4b7999960d1c2cc835f17ce034c0668963044633ba5b5cadb0a861f041fd83810ee60df41bd8f45077e0ee4193834b068e113c05d84a519b52cee59d832885130a2421186af8d5e342a5b4c5691a951abe2b38d4885131abc14485671a051abe697828985122d8435785671a922bbc2b48d4b08b226cc2cc838117e605f481c8d188d5f342c6848add0a8a159468684590aa2341c4d98381071e0ca43ad879b19fe08842fd85fd0c7a1a043198d0f0d5e29ea4d9c4590a8a150c1be837b0c1e127425483b90176192431989b30c6d2d865b48cec85132d841448b5d8ace34ba144cb5d16d62d842b3828896ef0d7c22883468513352466a822505112dce38e8148851315a46a5846515da16641a5828917e52d765b08b6b16ba2dbe2b38d3896bb150c2b38d4916ba0df41c083290ebe1cf421d8d1896bb15446a0849316ba0ff25b5cb6116d3159c67c4b6199da340c6848b6116cf15946864b619a160c845b08ccd15da33fc1a5843904420c9c3af875b0e3e1e6c2a8856b1fbe17f468381a505352d866828d0b0642150c5b08b6513a610ca5b2c4db09c60df25b0c5511a0e2d842cc8be90146151411280cd12c614f406882750c6d2d8621f83fb16bb1dcc5accf4516a20ca25abc42315e52d562118d4c8c5f12d4307862f06fd2d4e26d80ba8b330d8c1a3443b8442166221cc43b0a5e10e25a8c2250e2e1e4c7ef85971f612d3e1ad80ba96930a34523428982fa0a225a2c39901752d0e2118d3a8d930dec1bf838109261b2259dc49316752cfe1bd898b93160dfa59dc38106f92cde0508fdf166703e40d28056952b04c454a472d82621cb2136c13304d91ec609987b0957704c455d44ab83fa12aa1dbc48b076d26ae09689aa95eb0b3c57a424784c6091a54fc131153d16ee15185ba8e830d4c3a04a9d83d22a72338c2b90ce128ce09e8a328b730acc2dc47c380121f0a57fc55f15fd2bc623e8af08ba70f742e949ef89b227ba525c5891495275e23e89d6965b023479c459d84ea1672307c58b0c1d1b6e2ab86da8e1713643854af98aba2be2529c2ed14a5293e1628a4e93cb15744f24a2b85ea28aa4eac2f513a926f636589bc8b8f120c2e3453987e214e218bc55b062d14ae141852a9657123c80d47c589da1f12593c0070066022c58fc27f01a92c6616384e50d412c562b0822b02b52c4610f8148961b0c14189825295f709440ba4af9801e06ec0ae4af5854609843a74a9d8b8a175237cc313061a08b2123c2df08e202a43138165019e091c54e86f88ce319c414b4af184de1902576c465068d1cb623e826f0e592b9e18c830703b92b962f48f9295bf17b42a7426d83ea0f74136468389961a0a366c2210d9a0fea331c66314f12b562f584590831174e0fa85d2959f26240ab47b183ea0f743d84acd8b120e6c1be4acb94920442561c135026e03cc5928135026e03cc560c13b026a) (ReplayFast.packedGroup 6 0x3341a58b7f186940de066809e97e32fc462650358aca3c3a819c23f205b06b43ef502b88b229ea814c5671da1409e1e283bd0175409622f83c5069129ee1a48a450a8a29ea708c71d162129ee1df8a7a966312ec566498b8876150c2a98e11204a2cc44c58ce6a04b10ec2a9808f1ffe34ea7bacb751ae2262c68a4d4381fe02ea5c7cfeb1e6d2c9e5938034970f0c140e04af381fa015a537c41f1fdd10ee2ab843a8adf12ec1be443b8ade2bcc7c78af3087504362cc8553021910ee2a8856f1d8a40947f7871f0e7a2e1c110843b0292083c5378e96970f15bc7ba4af38ade3ffc5c385511ffe15bc1fa8d171a82154c5798d430442159c5c78d06a04b15bc20e8f74a017395c7ddc5671c5515be2ab856f201638ec0d6841f1fde1c7c7ef8fbaa03f0344620501b8ace382276ece850ace3b72805c5570ade402c2f88fff1fe1402e2b78fff0aa6346a2cdc59b06513ffe2a18fe89ffb2f2425784a3175d3fde08685989fe303446234fe78ace389a7f2ce79179b159c76349918f820ca43af86f30e7a26422b7c5570add2f261bf8ba306f915be5e6841d07ea028c2a28543044602445e48feb14be1cec3da820f04223ec411c8243047e0a1433f86811fce38ac72e8b3d1cb615bc33d86751f920ef42538fda97930fd419085f108720164111841d17923fac1dc83c10e761ed41078fb1047208fc7f28fe719d93f962c7817502e6407c810818b0602070414d4b8f8a863f945c74bcd8aae2f327f4ca0713152f365e68fe91ee13fbe3be875f17793fa620f8fe89fd7107c5df4fe9843e06b47998a3d0e3a1bc47b5809f01520fea5e6cbcd1fd20f042a98cfa9fd3107c2a18fe50e3a3cca7f3c22114e31c745384fe58eba3dac59d4fcf8c6e3f2e17787989f930d7c4e3c44f068d0d8622783609317271c1e0898a9f8f10841fe4fbf9b22022c6f44d9385ce049a6c7cd8f0116379a6abcd93011e02346ab4d719ae23b0a7ddc5531d9135c60478de89aa735c4047808d1aa535c66e4808b1ae135b66b6808b1b893ed66b7808b1b8d37e6047808b1b3d35666fc808d1ab11da61a887610ed13cee2aa8f3a9f3b3c2c0478e0897ab154c5ea4d778aae154c6bb4f7b9ca6023c6e34f718aae3dc26e7c5570aa6373a6afc5511abd3dbe7b7808f011a356a7b7ce050116369a37fcaf10dfe033a7b6cf7b011e3dfa708cf6d011e3dba6afce11011e02346af4f919ed62e3a7c7c5510aae39527bfc5511e113dee2a88e069eeb15442a98f149ee3154c72c4f6f8aa63c327b6c5531c153da60458dda9c2336bc0458e109ec73da40458f629ac7154c6b14d939b26022c6f54f698aa636ca7b2c517024d3d8e2a98e149ec3089476b4d959bda022c6ca4d999b32022c6f847838f061a1a7afc6ed0e653d467a882109eaf08845c74f4f82fe1c943d747838fa21e0c24d4f4b8ebe2cee59d89fc9e8f3b4c71e8fdf035a3b3a7a2c75f1e871c7c7994f41897619ea79fc4bb06fd3cee2a985511df53ce610f8b489e6f087c5c74f33843e29c26b5c0cb01592f2e5e58dc29a9b37bc0458d969797022c6b54a159aea022c6e646cd883a1b32071c03300620d2c0bb8a14809b00041be837b009a0f940438309061a038c5e54cd784a205ca026c00119ae014c02882c5009934c6111809e99af00041be80e300a12fc60688d208f9f1cf43e74bef835a28f25eac5551dd52c7e03a8001163d2f4e2118f22963f1f0c3accb1f0069166e2cd875897a307ec05c4b378002089459b4bcf85e2049a5e6c41f1793150c364404d9faa01345e44bcb9faa010c5e4c4e106f92f1e23f8434978b013c02984eb1fa92f0e1d480ba97831424812410d838e063c0b881730b8e04325dfc75d1ed62ef67bd8326972f03345cb4bb788b60d1a5d9cb9f1a192ebe56980bb07720dea5d6c5690ace352a5d5c081078d2e9e25280ba974b080c104805297470efc5694a65809e299402b4b9f8aca34225cec00117370d8c01b4b8b857e0702068c05901a12de609b813b009d2dae23f843c8eab0adc117460f9ec60fea144c75500ad0346144860f01a12d56040805295e734dc20e8d428c1f0c84547860f15e62d542b28d2e87f30c14189818b07f12d5e1b580348adf15140b98175031615bc0ee8b4585e618d25a1c1ad0fa92bde17180b895e72a3c5ab854316a22744569837d06f612741dc80ba95a70e3c5a249d1877e2742535c17514d605c2549c18f02e52a3e20f8b4294271514509436186c20d1a50cc2bb1fa9284e22489d30829264e3cc86348c330dfc51b86188f1309243c481729323083c054809e931f1494293843c92cb14c429b843c92bf284c4c780a712bd258650c8991014e25824abc957132602944b24a2984ea03524abc0ab0152255a4d9c0d312c51dde178812a8b0734641108d48821b0d045c5858281a3154414480d1064215144d9860f0eee1d7c38f873d16a22a4c569817702e205cc570814b034a04345148a450756138c26e841094532d4479a82eb08b6095c1898583068a071c1ad8a8f010e0c4427589498002013a086c1a515c205c45a8860f0a8a25241a48599148a043402a8a2183f6021a086c10d0822139c21e4949834a2d440b98f3502e20bac22d82570626160c1a281c70ad60d6c547808700aa139c2768a29144228944a48597021d2b86112821f1a35)) (q (ReplayFast.packedGroup 6 0x159467e8ea115b62d7c7e48be7019a027462180f920b13df62bc86348e431b7c3908f7d0875416e27383089ffb2c7c0484f7d94de411c1e083bf0772107c7fe858f000234242b290571efa1bcc0008add1a1a2fa47e480cd013a03e4622905995a60c2282bcccd0116337282ac0010536414e4dd8ae71eb94146298852907ce13041bc4ffd85363ed600089bb1eba0c1c18c8a0703b91b7e21d87211f6a163c14d80010642357c36f8d8101163762307c4430c1e0972365c18902bd061e36581869fbf107c7fe46df9fbe1b7a81fc29b1d351b7e36f8e989fbf0a6c2c780a31d353a760668c188dbf028c2c7829b0dbe3a6e00085848dbf411c20f80a30b1e0a6c0008e7914de1b7c37985651d3a2ca460d80cd013e0854111815f1d3605dc0c8864500462aa481f4fb59cae3ed421d841f0e420fd42c7829b000a00041908e2b1c7629bc37985651cb62d7c7e48c0d019a027c10a82231cb2178c19986451fbe1632827c5e3207926be2bc86328e4310ec39089af0ace4074826c3c1208d412e356904982261b6636c87e6a08f107c52f501d99aa022c67249afa03a10ec4d78720a07b191430849af8ace107c52f83c102da3462390c7210ace36a40458e088e43407481e843a8343033410a809e82db0a6c000823f14de1c8439e8213041e068410a89af02d940f62b3903d1d8e411611f904394de1cf4534503d8ace3b1c2b48567083e297c2c7829b000208fc53786df0e7a083c10a815f02c205dc0ff8f1901463c6c5548b29157e30dc81dc34b004529c6812800106c229c2817c5691d9540ae2f1901f8c8a18ca80ec5671c2e10ec20f8a5f078233e27fec22313213a86665808b19b5385e2b38e5696bf0d8c0c781710afe00d41f89020965306544b7c36312de2e7221dc43b16be2fc221dc56716be10ec2c7829b0002354c594808b0b0a360a5afc43b1c2e2d7c750843b16be3c2c0518091176a34e465b83c1068a0d241ad84811eda117c2b48f269d43028c2c7829b000216147504b5f8876385c7fe80a30b1e0a6c0008567165216145af8d05190e0f041a2834906b612047b6845f0aca3a9258cc64502c2184458c860c9ffb0a6c00085671ee92ca659489bb1bb53f7e308860d0d1a10d27e5c6450b022af47bfc35b0bc13dd65d089bb1d29385e21d8e6108762d046e48e5319ea31dc1e0834506920d6c2408f6d08be385a7b6cad3017638b625283789c2f15947324b2f8ace38b253fc36314fd25be29585808b0b06244dd817302be05744a683070a7e0c541188fa1157a095a0c3c96f205e061c2c2817302be07dc17589e9017110ee047829b000210ec70b8dcd165e26ec6ef85691c3e11641a483c119c9385e21d8f9c966b15a46ef440d881a153a21dce170536023c7b680010aca159c59a843b1376378a7b6c005053618f404780010bd611642a7834900e60f041ba8ac30ace336c66e89bb9eba06240af89bb02b9260e11189829ec715946f94f418ace15946f14e17811e163c14d800106423dec2b38d5f1bb1011e4f480469c27159474e4d998ace32126afc1891abd35de31b86331f960d226b3c7990c65358e17486b69abf057c0ae894d02e605c44f481f7038a0bac4fb81b09a87022c70b4b1f97962c7a5acc58b1ff92c7e58f831e818f031c57d8bcb063e145c80e4adf9aca08fc6f1463d8b162b7a213c42704391886706808f1e1d10ee732808f1ba1109e2138647082219ac305429b8c4210ec14d85511b290a6e310843b1aae107c1fa863d02820c842a98059087236641128b590ee629bc7f583fb0e3e1ed421f8fdf1f620d1c0d2856b0535334e68e85651a312f2e18f80c700c22bea578c71f14dd18f6310843b0aae2f2a310c621043e18f44d2ca6f0cff1cf4108871f033e052a31ec43b1abe18840a0867f0be20164211821f0876150c190858f0c7a022c0468b77165210e40d68b49134a38640e18ffd1edd18f6310821f08763dbc7ff8bf10aca18f40478cd28c7b2d2431e467f88763d8c047808d1ac518f66b38afd1aba40ac6b246218876350c20f8a6f1fd61cf43da8d77044629a42fd82390c7a19fc709808b0e8618845784e138aa2155c6b9467f9c26350c7f587b5083e35dc11185fb0c7a29bc39e8a69047219fc045874315e1384e6a18feb0f6a107c6bb82230bf629bc39e862114d12bc62ab8dd08e87151423286368cff35dc6a182231fd61ed47d8868114de1cf45348211059e0a1420f85fb0de6027c137867f07ea10ec2a285430122384c31085670e862bc2709cda91e8236ea6e7c2f30f3135de21d8dcf011635da6a1c43b0aae354a5f8cbf1011602347094bf19ac2023c6d84bc39e8629ba58fcb1f15f5031e1288465018e2bb258fc25108ca2bb41df901d018f05cc59580c69317159c6d4443b931610ec2ab8b1f1ef6023c7ff8cda8c2b34540478cde869f190430a834e963f394c7ff8cf487430e845e1498b8876262c58f808f19be3ffc6b84b1f8876262c2a18f7494e301d458f805106ba350a4c5c98b14e217c40a0843b06422fc4047901f1ed92fc65f88fff1efd40ce38f873d0da529c64c59033131640ec047858f044229c4378901f0be240f4820c423206d407e2f881411ffe407a81ecc051fee376281dc43b13160884538875d0de2050419085f117e23ffc81cc0011d2a108c04f83270196) (q (ReplayFast.packedGroup 6 0x1e6e10f820f0e7a29ba367c6cb0f36107c19480a305360c840008b8f1f9229fc0698c0d019a1b3c21c80591cb2088c4b149759f92107c194802306420334367843900b2256c10f896b844639a24adc0a3002e03344d946ef843e088c67d46cb8652028c14d86cb0dde2ca460d8567186d1bbe3658d5d0f36107c19480a305360c8400b80cd1f921b3c069843900021bbc0dd89e512ea256c118819f056e25aa377cd9919591b3e7e4841f05360c842f186451e1e35dc10a843f013e1b3c1fd46cb86520a6c00081870d962aac4dd46cb883e0a6c00080cd0d96085404f86ef0de21bb436e873b0ee6083c1fd8239087e05cc1a38177207535761948b0b004635723cdc02305362f0c3cd8d711abb35747894d7185362f0c0118b8f1ca935867af809e8f370ca414d8bc30f36008c0b68e969abf159c6224b5f853600045af4d5d8ace3a5a6a9ca5300c9339e13f8f8499c72ef41a2834906fe0dec22f81a897e310747f74bbd87720efc05d8397094a0df2026c39b009929c68128361074229c25d3c41d17792bce0008a4315e608b2585c0a3207d1e6e14d83210002357a36fc4231e19101679085671d3d0ca61948afd0f363da2194c4050f36008c6d7800517e21efc6d98b0b1aba369c6d886df084608845138b3f0ebe0ee41df832907020df47e48ba697e316246d3498b8ef6111a3cdc4050ef3087c4d2475b8c8a35da2c2cd8501163772202c58517e2262c576834b05360014671854f0bd2178c2028fe90116354c673841f044629bc193873d0eb608443bc879b13fa19747d84d53811633aa202c08b1c1e382c111828d080a29ba671c98b063e022c0118d530b120f046714d538b0a262c045901a9a87159c710498b8b0a262c2b38db0978700142f48f8c9317350c2c2829b000a262c2a785e317863fa42b3901c9787354c537873d1b56088c7ee498b8b0a2f0c2c4898a9aa7159c6dd4bc380462f0a6a1c585000a0a6c01185e90a9e161c5e1c5671b6d16165e1831f011616146ec83c119b92f0e2c28023171736146c08b1b8b122c3e7f48ccc8b0b161457ec08b018d161614d80010b0a354c58589ba8b0b161457e8b0f1fd20a6c000905319952c3e14d8a6f161e0a345e14b0f96362e2a57ec29b00462c3c2c485850536000457e89bb1add2f0e39e821304723fec6b74b8b800226ec6bd4afd860e14d41878137026a14b457e8297097a03ca2c2c29b000a17a42a785870b092c3e0008d73161e26ea2c2c0230536161404580c71bb916160008d730b0a36125b1c48908692d0e1008b8a966b0f0418f4adf96c618fa4b9c09d1d291b7e2b38d828c2b3b1c213c5651d950c9628886b481d303a42b3814f8ad23c6a074ce131d3102762b38f0a804703a4047809d004637bc7b183f508b20d241e0861481d302745e18ed1029e2f0c04e8ed101d23df204ec0230dbe023c4b9809d1e861d7c192842692e7027410f80230536001436f8a27011e023431e875f064a25cc10f81ad169228f41218e24864b0a6c00284590bd60d241a3854f06960dd47ec83268047008c1fa83251ae1109e7a08b351c3d0c96213809d043e008c046808f1ede0c945a18a1f84862b7a192c09d00463d1419249739ac215946b244279ede008c04e821f144e1d7c19283f5035a28f41218620864b023c04e81410536001400084590bd60d241a38a450a9e0d2c19383250836108c1c084111c1631ac5928509084e130c27084df00ae184c50f8a42884f17ac21340e9800a0a6c01189c317861b7c2c786151fd215246a1875f01d225ca6a1c09d0c2a06b42c7814105361c7c7a3814702ee05c40e98fca97e3159c5f846df813a2f0c011829b000a1b7c6a189c31ed23e745f74d43843e40e42b38b491d4d1b7e011809d043e2f0c36f8d431e4e15945a48d3d1e5640f62c58fe89e4f3c9c0d68a909a872fc42b28d431b691b7e04e821f144e1d7c0118bc30536001436f89c3012203a481e4b4f868a0d241a5848108be0c941c08379094a2d3a81ecb491a7d03a650383c1204a0d141a4834b09020c941c08379094a03a405d83ef140940e65a48f289f9f1594741443b9a9a159421d4bc380462f0c82383c114de34642b28d1d000a0a6c4e183c1013a1c7c2c781ad02961ce45704f9d847e090c752414f8ace39ea011c14f00463b0a7bec5651da93c3e322903d0c1a139421a4023829e3e7404e821f1ede163c14d81ad1e6628f42b387190e3a08e41218e950dba1bc43ae81731e1e05dc0c79039186a3c34011834b1f9d053e7b7905d1fca053c7b747399efa0cca0a7ca6f0e3e417404e858f0536344c76385651d96053c82f81770e71417e0b881d31f963b2282ec41f013a087c82e899193220e04537821f00021bcc38f873d0142052c10780f9034a08fc02b8c849ed32fc42b38f691b053dbe82f8f6ea0c3361c0458ddea0bf3efc5e1cbc3013941765c7809c95b7159468e497387822b6c1a283490c5a294c8288069204225ca82cc3c106913f3e52f83449efb152452f864506822c7e7e7863294bf191455f8581040e2aa2390c60b058608b236fc08b163d10ee6f9808b1b35027604e87210dbe10ec20f8a5f07822d82750c56519f937466e8808b1af12b6e0ba8173078240940ea83450d6a3df204ec7210b1e1b7c21d904d14de33e43799047077e0ee420f829b0002) (ReplayFast.packedGroup 6 0x3026f7c5b30b5e0b1c272869e9bc7179c21684149ba311fc30c4dbb89b610045e34db789b611fc28380ba993f327c19e4daf87d215ea6ccc54707c236561f1857a9467244c5198593121d35ce20f88989ae30b9c14b4d5d8b0235662bd82071f6519463288491018a030c6a6c2ed04a933f6039829705ce03c2674c2b70459338e302858099b3144433e4c9f867e1d2c20b4c3b883a272a60dc50f078d305e2a3827904fa16024b4c33d067611fc4b44b1d8a8e2c72607c13d00b12f8e1ad8bc39f3615ea5dec39506752eee45b888d0b2622ea5a3c13f000d26ce20e89ce8def0f043c940ad9366159c09e823f009a001c005800f18a22f8c82c8a6f019a10fc37b80ac936726cc0b185690ace2d847378dcd168e0f047e49025068a0d6c7b68c7a952b0b6454a4aa78aa62a9a5dac3e120a11ec636087b084db1b0413644ab87da12aa4d5c6bb135525c609f8970976337e46ac462f8b1618ba4fcc55313f11d6e2a9875a953b0f3c54e4aff8bce2bfa5afcb5f09622f225d7c21f0e352d8e13d822e96bf2f242528bae969f159c6284b4b8a963fa24d6c13d13592d062f285870ab225da59bc2b905292ca63458672961704f417d4b0186c61602579c3ed1f412bae575855315e526ee2ab89ba95e73fdc2a88aeb838e16641b1818f0a1e16042418466956b04fc2c58a96955b04f47c94aa7838e0d8c52f4a9f8a1e18ea53fc3c1068927e62f189f894e31a2c7cf428980020a222b7c58b0add1e4e2c58f3e8e6711fc31b4441849e07540ba40a1883e088c51c8fdf14d2110439d87330de21d743c980a1013e0c9c2fd84d707a62a7a50ac5811407081c2f049bf9fda1a223e7c58906651d6e2f186450c1501361fa804c8c431a2c2d7443b9936159464f4289959a0e6c0dd828913c90136026843a81631444358404d81361d6c051841f208e29bc04886f30e3e1f3c2b28567137e026c14d80b10c4216241e0804d188d188604d829b064200045b88d131d96188464a89bb204a3f2414f83a115e62cdc4b98ec8937f39e41e08cfe933b16245de47cf9d8e0f0468c475b80463b1482383c11a2d1ce62f1875a8cc33f3c73f462180022dc44dd8e3a8877026c3108fbf013635342c490470ace10ec4ce8afd1f923ff45808bbc8c43026c0118d9482db1f3c330409b82da026c01187390c4215947858d390eeb16247f446218c4216247f48d3c816300040588a7e8e733c842b28f2484bb15a43ba416d84ba05b404d89bf047e15a43cd89bf004639ac11f829b208a29bc738873d0e72084c1468e74937f1de42b48dd0932309cc12a496f85ea1ada3bac5671cdd1bbe309860d16ca2d8a12ec16d013625bc12e841f00460a6c3bc8e351c5e090c2218a3907f638cc3be87390e7a264471b425d971e107c051829b000226fc121844307f61dd43be8fa50e7a097414686ef14fe25d460b46ef971e090c2218a39083e0fec3be873d041e008c5018e690dde161c7f48e589407008c14d80050e7217942a7858b1ca926fe5c780231cd6396c2c48fe919f91ce6002873892df05b404d896e8163063c058859892df25bc5c78a150aca374239cc5871f851c5e20e90331fdd1b2e34586128b0b0efc1a4416d8b0a05b42c287390136107c4df8243088628e41fd877d0e7a0974011829b000a0a3436587170b123fa42a78d0b0bca343a38bcd07207a3aba365c7170d9526fe0518023053626fc2c48fe90dea34324dfc6f51d5916162c285690b0a1ce404d89bf0b123fa4674808b19b126fe01185671e59161639c89bf0b0a16247f490568b0b008c2c249e3883e273e3be8f4a937f0a6c7da873893230a3412e4975819a02b24b7c97512dd1ce639c809b01d125d62b2906092df378c0458d8a832b2ca42cc8195016302c45ce49639e2e1594789473981361ce4045829b000226ec7ae90530a6a0c3c29689e30f7f12fc561473985361bd60009008880b06240ae432984ae3fea04dc7390dea026c19480a3012210142c48fc919c6280c5da44058e721bd4202473992de1bd404d83290146024414d8321000a000439c85890f7e10e402c8fc914fe338c0698aad16822eec066821f0846258a39cc32901361bd44b780050536270c0518091004600045d88e5f043e3cdc378875d14fe2d3c61d8739019a3c8c211809e92df026c000829b06522c2c2c48fe920a51bd637a809b064200144b789750b121efc21c8589000a1efc7f4841f14de1cf438f805903b62d8437789cf042206740a549758dea026c19480050536270c011904707821ce435790451a0d25be04d8329014602444b785891fd23f24671813b137e2ad24b7c6f50652026c011904702da0f0468346f5971e107c04d83290146024414d8321000a000437a85890f7e10e438b80591f9229fc6718aa71696088c4ad47178b123fa482a46f5971e001414d809b13860ca40118b0b16be25d460746cb971e008c14d8001208e0f0457589bb19ed026e19480a305361b2c37a8f7b043e026c74a823f041e1ccc38b8b1102ee05f44b78c3481371b2c14d80231e122f0c78883290dea3dec79b86f1043e2e84051809100020a343e581a51a5a32a48128a71186a033404d80f91f920e8402b49738bc63c3a37ac6cb12e60a6c00081631ee9101601184048d9f1bd410746cb86521b2c367900b083e087c4c849b3847e)))) (q (q (ReplayFast.packedGroup 6 0x244440d82b712a203d4475865d18dd206e09e822d0606097c13d881b08fa1ef432b865d052e23aa571c13d0df12b76425859710792b4e1738fcc958f07d40384ac5861a0c4c1184ac38692291428480ba958304540614aab81e20aec14b42379fc62cb422d823716ee142450b8a45094202ea31cc25108ca0ca61a4834702ea05cc2bc83291b9e18e2543c4ed05923f5253dca711812088c6094a71843e0894614436587be0d9419d4a638a1e0cec1ef8968942f10545e08418941b0d8c01a4a079c320a346f5404b80961052500c8fd0a9d27de2a28b2d08b60dca025c04b193d011e025804693db012c5e84969809625a24efc04b1ec9272e0258e129377012c6e84619809618624cec04b1b6d265e0258f6892bf012c4af496d80962bda4a4c04b14c51efe0258f8c8e97012c5af43a180960e823a0c04b13751cfe025899c8e07012c7b646eb80962cfa362c04b204d19c60258b588cdf012c53d466b80962f22317c04b0c5d168e0258ad28a7f012c5d141b5809606d2218c04b086114ee0258a868363012c0d841b7809606da29ac04b13bd14b6025874a8817012c381440780961d0214cc04b053108de02582368467012c119421d8096087210bc04b042d06a602581a88347012c0d1414580960512202c04b1fb503ee02580fa8177012c05d40b9809602e21b9c04b06921424522841514262d4a11ac3930ab608d2057ca9316fe02bc13a8fa8866316a42bf430f823a403a09dc115133604de061827501b102f62af89708097012c05e813702761bac4b6404b80962b1211ac357066d012e05e801100962de20acc00102b104d622c8a82817b08d409a8137080a02f40784235846a1014198837301360c3a202cac104690c1e2f68f92846b2c9405e83070a7614b409d8135026e14fc29a83ad0096252411a4373971a281c571430786e60c1c2b78ac086e704ec09b804b00aa2b1218ac55914e10c3e18a8b6c860f0c3c1838297017a2b0a198c08f026a04dc25b80f0865317a431b4319883e272a18ac04d16e90bee35b8a0c837b155c20241598662105a0a8c35715d904e62f48aac809705440258459068e056436285a2809727dc0a8804b027a056450b8aad0cde0c3c18c81c51eb2158c09c8e9a82b317ac2f48a16827304d409c8afd08ca030a0a8c5a302b217b44fb804b062a04d418783070272265c14a873f037a2b0c3df82570816101c335817302a2053458482fb12ad05664fb804b062a0c1c0ac832885f72dc41118ba8837b04f4187831905f627b20acc9f70b46012c09e8135026e0c1c0de8373000e03bc07881590ce22aaa2d1c5a3132e285a4fbc9f7140119be18783190cdd285e296830f0a6a0c1c14b84bd1585280609d813506320c1c0ec806315dd0dce296830f0a6a0c1c1b94997826a04dc1878307132d27de18c830703b204ec09a80630ace2b724f6caad03891efe025813d061e0c6436b854f038a158c4fb46c5809604f418783191f260d5c337c9f7038906f6296830f0a6a0c1c045837280970c3c18c81bf009606f409d8137142d06f60258319061e06fc09d8137037a01422d5c19b0afd06f618c830f037e06f409a8137060e16ac36285a28b570c6418781c100063e4a2d1c52d0a6a130c4f6404b80960c6418781bf03820e9c5c64373852a1efa025c321026a04dc187853f0a6a0c1c02583ad06e60dbc56180e3062a0c3c18c8307009a168c0478ac68b472b0c187830705290dce1878319009607142d185350a7e0c841d680bd06fd038e07882948097038c2d58321037627dc1b9804b0cde28024f6c9ed158519be09e866e940304f45008007009a2ba2500c13b026a0c641838a088b570c8407181bb13ee281c57385aa8cdf001c14d8a010a9d0dce187830706e6162c14b8ac28b573d74071c04b07020c3c18c81c10736168c2d585a901c506f62968135026e0c3c29a8307167a19bc2f68297037919be2968135026e14d425f84bd0cde03ba59ec53b0a5a04d4187853f060e2b0c11a829494030c3c1838b5a81c7069459e80e3061e0c1c500813f12ee001c0268ba116b7023c20782951585038e09d813901c52aae337897694032aac59e83150632066c5ad901514013efe13f80da9f6b122c0694fb189c610da7cfc5550b013e7628784669f1b3dec0ba82f101713df63769036935326a401c4f7b82e607e40ba4f75890a122c20a4f6f840a02220a8c14d02a2184a6e1c28d1b853da6298852f0bc226741e34f6588fe139405d4b038b0e2aa23eec2ed018a04923c6c27b01a91e1627e865b0d521f7434246ab886a2c0c21b449b89921e343c2849a8bab175481886aa9ec7145c1a44f479e8a3d1c0034f4b827e094a7a3c80f033a20427a2c817000d3d0e16281be97a30bac5e84f41840206fa79fc56302b93cde42c80069e5b0aec14a49538082254a793cff50c852ee6276810897331ad43194b9197322e442118bb89733107c2108b989e1f0b041164eaf8b12273a74fc4e7086d387e2158e1e8e571ea40e8872a9ac30b740884af784e22bda51dc42104463584534418383a6060a4afc1b71475255e4ab895e9373004c4dc4dd196ca374274cc4dd06de130a738ce711d1210847474e718846107c7514e6b88ce397e24083449c5f018c7b280669c4b09a43a44e1f8bce105a709c2eb03fa02e26fcc45101b2) (ReplayFast.packedGroup 6 0x3d40b684c511a6212c156821f025e2c844d0cf8b02ad24867c4829511b60b940b288b08fa3000c2a383a3067d1c06380816d0a9a151c30982a70a5e0894469883510e623242f980950842108c46888130a7a14ac1418a8b0caa16f475d8ef10fa205a451e47d18a5e14942a3854b034a16dc1d08ca08e030a9c0b687d110e61c0441747d182da05e40bd89210fa2234c04c89268fa304bc0b6852f098a04fc35e82b50d121f443ed877b0ea60b340e78a611342087c11e88c9117e0254409838904ea167451488cb04aa215405184ff08d6185c22349a18a9a151c309813f0a963b5c0ec89f5134129864528099116127d609f8858924305ec0bc816d0a9a151c309813f106a212c4208143055e087c35e80e110622e043ed8753059a073c419885983ee0762380c09910fd125e10f8e78854f05b4153822511a620d415985f102da14bc09f88c90be6025446888130a5614f41418655151616f473842b382da234c2a68005027e152c27184db119a0acc38084db02da20d400282b9092e03c440d8d708567000c2a3813f0a960aca40dc16d11a60ad4262862b8cae1682153c16d0a9a00142a3813f0a9618ac27184db1036087c7408dd51cfa183407a80f10b6e16bc15c82e704060a9a40dc16d098a234c58488348e0319ec46080f50cba3792315c16d0a9a00142a3813f0c263aac6f08e81043e232427c8311074639c227cc16d0a9a151c3098003027e0cfc27784a11ce1125e039854d0006151c09f854b09c6136c33982e9052a0ae4159c0570b6e3222153c64f017105b65b6800502da13742a58c0f0566298415b8ae70a9a19cc174829501e20a9c292875b12dd0ace0028b6d02da137434280f5103615341888ae7054e151c607860b0a5e149426282b31096249c47c89390562055c50384f90e02125c1fb865f149224c44a2862908ce1acc51580a3059a044c43542b396da05b426e8685054e216415988ef0c56248242ccb6d02da13743428839108a18ae32e84f9800a2db40b684dd0d0a03d440d852f0a4a2cfc1d08c6e8567206c159816d09ba153457382a70a8e303c305827d0a4a131409e89f5159e08b418084f90cba196c432893b05a61acc0ab86290c561c0449588df149213fc055811289f304f42a68ae7054e151c607860b04fa27d4567822d0602206c1598b6d02da13743428525098a23cc42c865909f223ec0ab86b30e02185c314862b0ef623c446b83f7015611ac2224acf93ea05b426e85251686197432d8acf12752d0e5b6816d09ba1a1429288f30cb223ec567c2f50d6927d640d82b3181e17c42628ace903705b426e8b6d181e17c457389f5098a2284418889d056a206c34288930cba2b3a4c4c98913dd1a16002868490372b9c0b6854d054e151c607860b04fa152c09e8ce914c11a1615b8cfc82db27d4573816d11422db441882b51036224c153800300ae13bc60785f1098a1a1432b8acf959e27ba342c2b5098a254425281570e121f64342828d19292546637828d18cd05b640d854b0a8e27d457385b700062db402b82a709de05b447c895116b212945a14b59827a06b463a4b43827a2bdc632495196a6129c5a1416d9036152c2a389f515ce16dc0018b6d00ae05b4475895116a6254440d816d16da000c4fa805711d604f45ad8b5892a305b45b682a715ce000c4fa80570a96151c2db84ef0a62129c5a1859312a2243a0b6c54b0a8e27d457385b700062db402b82a709de165c0b684a718d905b62628c0f0be2165c10a82a715ce2db400189f500ae152c2a385b709de124c40d8b710d4a32fc5a98c9902da08425b8c2b30a9a152c33a8b710b2e1a243ec8709197e2dd45a988fa96eb0acc32d815710712dc647589150cb62d645a9481b856e2b9c153813d0a9a151c40d8c0e96db153457382a70a8e303c305827d16bf04f47874b5b835a0a346384b59827a06b463f4b53997e0a3464c4b43827a2bdc6e54b3d967a10745034b3f827a38740d68dd2967b388c1468df095cf04f402c84df09d213b416189f5027a1a34573822c964b2104191883c95ef06b46364ae9805e3eca573c54b06fa0014181829701ea000c02b8c6a93eb04f46078ae709d213b434a89f495cf0afc153854d0a8e04f440dc60b04fa08b2341c5470afd18162a3854b027a070c2d78203037d0a9e40d84db09ce1394271854b16ca000c2a3813d15ce303c2db85af0be2181452182bf04060c0c12f827904f609c40df8051054e2114425880910922ba423e8f270d050a9e2f885310a4a1314002812f164a2cf4489893912821afc23e82a7052a0a5c078865715ed0a9e4728889025e1314002813f027a03d447c8dc71bb20a9c167815702f23e2a59ec5f1098a2c22592c82916130ad456786889037139c271813d0b1e206c4fac9f503852bde24d891b15df01741e3449b89ea0f2c24d4ae98cae197414b883895cf139c271890d13eb000c09e80511686015a486c54b1219206e40d84e51142138c44b854b0a8e16dc2988591113e254657185e0903704f402c881b0a96151c27284e30b6e000c2738057121b2d94655481b8c0a17c427284e30006139c02b84c5027a2b74158881b1282243415b822d04be09ec414847d13e9243626d84e70a962d9400280f518d5206e27184e509ce2b7415886050be2152c001805709b613140028597121a)) (q (ReplayFast.packedGroup 6 0x3bea3a6c8c90006151c2f988d10af20cf421184211de11cae0018547067e015c651842319791c661598021039e05b4035800309c6136c34d870100ae243234dc8cd11a61534002854b118219ec07a865d1c390ace0358021039e151c2a5869b09c6136c2db82b30e030ae43a642b382da01ac01081cf0a961a6c26d88cd11a6153400288c10cf603d432e8d4305651a6e01081cf02da01ac469817b0a9a151c09f854b027a184c3e888c90d3607fc38081bf054e0c0438c85af118a15d42bb88d1118607642f98323114a3a3c0e88efe8e3305b42a68005062213741cb81468e0305b4464852f0a4a0e84070c0e10db91a6e0b6806b1192008434d86dd812a204a153c13d03fe0a9a34dc16d00d605ec59588c30a5e09fc06c80290fea0f6c00b88c90a8e00840e788d3056a13142a585b1111e15d40d388d100e217cc4df86e287ab04f4153c2b9037d051e2a680050a96230433d80f5167a37da035c021039e05b42a685470a9601ac0a385af09c60e5c30987da828f000c0b68021039e05ec2a68547028e206c271860d05020a9c02b805103fe3ecc03a821f1a2d0a9e10f8c9881c309fc001805700a207fc0148fb280d700840e7817b02da15340018547040e01ac070827f1f6600a42ba860d043e089404c892709c6014464e40e18042073c0358093105101ae0bd82070042073c0b6854d0a8e15d42bb860d00d6241407087d70ed60a9c48884e301322492153c4c507a60e1a070c2ad098a03843858689124a195c11084e309b624dc32e88f713ea0ae4530406b898a000c2fa806b08f211f423a881911fe09fc2718fb300520144145c21f193900860bd816d098a20d4010828b109615d42bb8849107611e4035428b82f60084145816d106a001400184df09d2169c02b889714c203d44a88838851705b441a84c50aea15dc424883b08f201ac425869b0d32206a035c26b0f2e17d4793402182da20d40bd852f0a4a153400285470a9604f4010884b00d616bc2d884e309ba0e5c1d081ff0c2621040df85f9057203d4705406b82da20d4010884b055e211c262814709c6136c41e806b108a0f54180830d05161e947f686870d1219741108839057227d2145c13f0f16076441941478a9a151c309881a80d7211c41e83d502da20d4010884b055e05ec262854d0006151c09f854b103617c4309860d0d12136c14087d700d619ec33982e9081602e402b81f910661cac644406b89b62984514402182da20d40bd854d000a000c2a3854b09be1394274841706fa210419f88970042206c34c8a6101ea37dc10f841f1d9d00862a3800309ca13a419f816d000a137c2a5837d106a05dc09e869b0d2a16cc53081a503fe03d40df8df700a22c940a3806b10761c6401686dd004229ea0bdc16d0a9a00140018547027e152c09e817b09be1394274841706fa0cfc0e78835108220bc41e8897028609a441882c714c203d441c8dd9054605e414585a7108e1b0413682a70fd61ea4100874f03821a545c845a7858e04f42d3862b84060702153c3d50bad0a2e143828a839f13940b680050a9a137c20b852f0e02232446681cf060a0c34189862b0d220a9c14a866901e2235404a881301aa167405a88bf119618ec31383f71e490a9e26f816d09ca23242a3800309d20cfc00280f5054d18ae26f816d09ca23242a3800309d20cfc002854b06fa153420b8a6101ea18ac460470189be225c38082bd14c11c0600284df01ea1c0244bc68d0d22206e10f8f608e0313a42a584df06fa1c0434a87db843e08947644701843e37b20e7c54700061394274833f02da00142a584df06fa153420b88c9039e03d446082a70c5737dc20f8a06854f1a343488e1b084637ea0e7c16d09ca232400180050a9a137c20b84e9027a0af4530868d0d22070402b8cbd084232d20bdc16d0006151c2a582a70e022d9427184db134218ac469883510e60ad4097817902f6206c0e78a61057216dc02b8caa839f05b446986bd098a153409f854b0cae19cc34382e90fb61d4c0e781d91149206e0b68835061a1d3640d8a608c57268438084db09c6152c15384c50a8e2b3c0bc817b02862b9c2db88a11062225c157812f113a1d34186862a913b2274450854d0a96228c3398659043e3b623a6c2af0a620ba409f85e103b2227c44683d503a21d32573c54d0006152c15c860514c2014432b867304020ba410f84c5027e2b9c42586bd055e1a1c7f681d9106607440e78b7b1f6d2b9e09782ad02ae1c247c087d90e1604fc0ec88bb03a2073c5be8fb6959f222441782af043e27d415c862b8c5629860028cfc93eb000c2a3854b0b6e015c64c49a18e02136c153816d0a9a00142a5867b01ea2684439888910ee298444149a1800a136c07a854b0a9a19ec271816d0006151c4d085b700ae27d40a188a111262274530c65d043e37d24facb531181268626d817902f6268400280f50a96153433d8b6502da27d4469821f1bd127d60bd8179000a136c07a816d098a1af4514812f056a27d446088cd0cba1c2c6fa87db050e1d4a4fac6bd02f605e410f82250d121f6c3a981cf051627d4454428b851637d2514c4db0a962d940b688351072211410f865d1d9926862a5854d0cf605b426282cd14521af44d0883510722114157821f044a19745c490010d11268635e84c5025e0ad44d04a29800a) (q (ReplayFast.packedGroup 6 0x226417f85cf039e04f40b680030b3a15342a38613004206bc4208093103e14bc2c781c30c56288c1858cfb1c9a03642cd80750d850bfe09e816d0a9a151c3098021035e249c49182ff1132128c2c785910386197648583991cb1128e010854d02da151c30981af027a152c73485af07530e5c72c42ff8a8e152c09e81a50b2616c473441af82da16742a685470c26073c01084c5027a1a6432e8a2309f2249c42082af05fe13bc1cc814702ae1c1c39783a914c20ae444c84a31246164c0f781ae894714bc2a6816d0a8e184c09e80210d32167432e8a2309f2073c49385f5124a0bfc2778399028e0ea4530830b0572226415784c51082055c38287230aea15cc43f88ff04d207ac0c08017003e036440f43a9839e04f4010869902da000c2ce854d0a8e184c32e8a2309f2249c15784c51082128c0ab87090fb20bfc2778399028e0ea432b82910d0e1a6c491862b009e0824557462b827a18aa34dc593113201143d18800894700842ce82ff0cba13bc1cc813d1b8d0bfe0b6813d00421a642a685470c26197451184f9039e0bfc477869b07ae128c1118e3a8d3700840e784a5044604f471d42ff80061a6432e859d09ba015c0b6869b027a00842a685470c26288c27c81cf124e17d44928841025e0abc35e84c50a960ae40bd85af0aea21fc1348921094e055c14b8709059a0b9417f81cd11611a6e0e78021027e04f41118e268d33073c010854d000a105c250849f00e60f5c47c85f911dd0f5e09e83d68d1b31f432ec1cf004204f41118c708b3b152c27084eb06fa15340b685470c26073c010813d1c76088c72c41cf839e00840b6854d000a000c2a3854b027a13a426f84e509da0cfc1be8417119213e41d2c68d0d320d466e38a6101e9073e010816d0a9a00140018547027a073c30988c906a213ac270833f082e13e21a8c16d039e23242a685470c260084001813d06a219741d28fb9093e13e21d2c1cf06a2197432b816d000a20d4464854d0a8e184c4698021027a233420b84ef09f20e9404a88130b3a03c4632459d804205b4297813f027a167434d88bf04be0a0c46885f308ea1bec71982411c811a6e010816d0a5e04f406a80b511960fdc63b465d82da0014464854d0a8e184c010813d00e6197420b8a6109f20c2c0b6883511921b742978a8b01b1197601080030a8e04f47dc84a109f10d460b68003039e23242a685470c26008409e88c106a23ee427c849f09420f5e6e183d689f3296c72484231cc50f5e09e8dd286a305b446088d300421534002854b027a233407a867b0cba374a0e7c02102da1534002854b027a136c27381cf11820f5c07a867b051a374a0e7c16d09ce20d427184db11a6151c2a581cf0b1e1c042db41cf82da139c27188c50042000c09e817b111e015c2cb8c7882f7000c09e81c30572073a0a3c005027a03d46e3402182da153400280030a9604f4010858f02f61a6c37781ad111e070c0a384db09c6139c5b280510402070415c88c101ea19ec1468e0e828f04f4010858f0d3605b437781ad111e070c46984c50a9a00142a386131192288c1a888c509ba0c442758045073220d43fa82b5028e0ae40e082030f46233a1a8c547027a00842c7869b02da1bbc0d6888f0386288c46488d302f6131409f83810b22233c10181c105420b1415c883511820a340ab87050e121d843ec89ef0be623442ba857310e6230c191847307a60d440be84f91bad1bbe34d80210b1e05b42a5813d09d2137c070837d03862d64447469b843e05ee010858f027a1a6c0bd84e909ca13b407081c3035a0aca34dc0210b1e05b42a68547027a1a6c27484e30c2623240d6888f03860e641d28eb908463b2234dc0210b1e05b409e869b01c2070c0d6888e8d3705b446280210b1e000c2a3813d11a616442cb88cf111e080c0e181c106160b1415c883500a20f5c26d8fb9119204f4010858f02da223c0e1852f012a204c06c80750056230c1918d1087af2304469854d000a152c46680f50cf619746fa40e1800604f4276805700a20b1c07042b391320264418417b844a00842c7816d0a5e14942a680050a8e04f40bd84e30622184c7698ec9035a0e442d18ebf038635ca0bdc2250042163c0b685310a4a153400280030a8e152c09e82b307ae014402b820103820ae40bd8613086210ac37784db01ea37a20bdc2250a963b241be84a502f50f5e0b6854d0a8e152c27384e10c260df476442b3844a05b429885250a9a151c2a58c9d0c2610c421586ef1929073e02880e184020702035ce770ace3af2010c16d0a9a001400185470a9604f401084e709d613842768613067e105c1be806b0b5e16dc1018f4301fe038446481cf1c2a107c77541cf804213ac0b684e709c213b42a685470c26152c03585b7027a16bc1018f430082038446287f507ae000c19f813f000a105c4648e7111a617cc468857510e605e40be80710dc61d9c113857311850386112854b06fa03820bdc21f1be1038610f8ec880d700842a684e70a8e05b427686131036008427584e10a9a139c00284170a8e000c19f816d09da184c464806b083e2f4a035cef108423bea010c16d027a05ec01081cf00d60acc38c88c90e9a07fc0e181c105721a6c26e80e08e9b05b40358719119200142a685470042073c30982b311a605ec39583110e9a3c8c65e841f1446) (ReplayFast.packedGroup 6 0x7ce1228b23180105fe423828304ee09f4140864f0e421cbc091825f06160c4c181817e830307cc0f5889e82ff008409f813d03b21c1c402817f02ca22dc0f983cf0df6060439187a70bae163c35181c117751bee0b288a5027a1e0c0a181bf01261bea0bfc13d117e238445381f3153a1ebc3928181028622440df80930e09048e39787210c9e000c09f813d050209f413b828304be0c4c1818123117e23643b580370ae623840f9817f0e461e9c54e81d9114d048e4238b4d0042194c05d864b0e5e000c140827705060c4c5cd8122920b22bc48c85c31239233600280031e8d091e010813f086639c440f89291162091c48f484b800a030428980c48247001409f808718321f6c5fc81230181211e4668846848b04fc3ed82451855211e13b87211e620a0c140800300621cbc327813d04fa211c45f8bf517ce08845f54847827a29ec423480591b2059445747078e0e2052397cb4d0e42008414082770506194c05d884b0e5e205440e87e9003a20642b98825119a3cc43838804919b04fc1898303112f07640334805827e3cc442287ff8b8a3422397cb4d0042194c05d884b0e42001409f8277050600643d287f70ffe15cc40283490a22144c397880701821fb479885c1014a21140b28d8690ff117c1a442af85460abc47c484b86262d3400b808706921cbe09f831306061cba423c13f114a019c0b28be8908b204400c87f28ed7306460e8221180d1c863278021000604fc09e828104fa09dc1418313060621cc390864b108a21f43b58529108e14d40ec86b710e2222c2e68c1110fe309a3b5c281108a192c327884b0e420a0c406827d10e609dc43a8021000a152c09e80bb119a15cc48280c511021dac41f86271116142c1bf8896920b221443e880d10ea001409f813d0a22144c44580c1109e17040528d971b0e090441f48cd800604f401b8a7a908b212c13e828110e6193c2a3827705062314422484b8e4209f414088730c9e000c13b82830906123401b884a918b0f8444ec3e30afd225e6d58d6f0442364243fc2211879212e4068005027a03143b587d197ee2fec1108bfe8b07221443e813f027a222c2e081d900ce160c67c472185020a0c40687210a8e0d6c2bf887907e21f42423c529101a21d4002813d06060314440876b107e189c35b888a8e43194c13e828110e60a0c13b864f108a0d24329864f0c960a04141827704fa21cc422887d004202ec4068875000a04fc18983030a261444060884f1116029439088790ae622142e08db91b2e09046c34721802e151c09f834b003615fc3f787210fa5211601080bb0a9a101454f880d10ea0084002813d0176101428b850f111603043a788811083189c41fcd9b1af208846de483987ca0f843f7801b10f11f7643d88850006151c2a5805310de16cc2ca8be08fb7090c11f8c1e8fb3007440c47d78702000c2a3854b027a06940a1859700a616dc63c47d180361fba3d2c019003e1fea3cbc5110ce511de23b847b11fd1b7641a86dd11911e2e09f828d18411e0e438814311191dae43a80a911011d3e3a788dd014a218a3a7c0a70152215a3a6c09701262102397c5130e430764034471980be3cc2384c30303b11c1e406816510211c164488041106d1bee446804110650a1e14385050df51c0609f89908df70a3436cc1130db21aa2377c6c103e61d22361c4ff0a0a24ca34dc5f704d618fa34cc13d04591a4617190108d1b001403982e515551a2611f88a68d0f04fc0ed465d85ca0762315c6d90d59166e2a680050b35173e1ad80ba8b3b00841a384510d89166e2438481082913d6002813f0186404c06444ed8a9a001420a8507082d13162a6800508aa0d242848418894704fc1ebcd8b0ace36e20a5c99502950ea604c809710110e961f2805085670acc44743879282249c2fb88d286a315342a3813d00b209ec39042ff8a8e0f9c6d7421b83fe3eca0e7c7dd0251055e002811d01e201a407784b305ca051e15e829681c325ac71f40218a960384271814702ae000c273805716ca008409e8c74835f23ec2e688a882db28ac17a845d024d055e2a580e116ca139c27284e309b6073c2988525098a1534002800302f60ae4530858f0c0a195c339805105d20a54078816d15de055c41f884b09ea0abc3c1415781c2139427181cf098a0ab40ab87070e121dac3ec870b1226246c1e5838682db038427384e509b6073c2628939108a0abc2d041478a9603845b284e709b600840a340e18042153400280030a8e152c09e816d09d2137c276833f06fa105c0d784f90436226416382ff0d2203840e142ff800a04f41a8421b82da13a409e8021000613b40d781a500ae1a320d7c00502da137c2a584e906fa13b4010813d074905b60e7802102da15342a3813d0c26167410d81af05660bfc27c8a230fa2070a17fc1cf000a16742a680210436026420b84a1093e01cc1eb8838835f086c0d7816d000a15342a386130042152c09e81a505fe39a42db87d1062213e217fc1cf027a05b4002859d0a9a151c3098021035e086c04c8add18fa0c4451184f88437008409e854d02da151c30981af124e086c17f8e690b2e197463e42ff8436069409e816d0a9a151c3098021035e152c1d485b68437073c09e816d0b3a15342a38613004206bc4938e410436131417f86890fb21c240ab884085ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251c4c080ed1f66015c4bf8029194a0e0c48783d90ba50e0e191838312520b7c4584981832e14f2485c02111fe0c342ef8295096602ea47fc0210a96085c2f08aa90a520dec25f48fd827a222c49488a3171a23523d8cb370572039430281b502f51ea648a82e12092268a2e9c90b10ba2f4448a438387a60c8c48f880110c2248c494846d026613fc4c489810fc60e0c3d485d289a723f444a88ff0ff6216c41d89011206134c27f846b0b2a1ec25fac2f305ca19d251ac50d05ce03ac09446cb8a22358a13ec68b0ab2179430586cb04fa28d23ffc1650ffd1dfe33d850b0ce909f615f827d0efd2f4e171825497a311cc4d5410b821610fc3a780ab10292f3e26e84bf0a520eb251ac5870ab21a2c2d885e50c161b2c13e8bd1165228d417482b7179d2f462ac85e50b0e153c010868b0c161b2c13e8bd10bca161c2ac83150d1616c41f4860b0a16211a5e8c675056e1dfe3bf822c979f176c05c4a4d949a08425b6cb6d095a02ea125c24f049602e2332c2230515198e3328662979311641df8bc18df60d1a5d3c75d1ed62e9a5d4c5eb083109ee13d8fa88513003c09e8289000d251e0fc82eb128d2e8e25b833506f215241df83b9082e1064503847f09ce02ea59ec357167929b60328bcf00cd26164c28da5083e36ca4c2c4210846367a303c7e10f02111a297c5270a5e181a4c0c4fd174525fe4c2897f09a2134c4c0497f930a25fc26c8a6c930b133c26a84d713091e560998794974313a45d04ba38d763f42301c2c30c052e862d283aa932b23544638855114a0b744ca4b9b812602544644b918d763e5a562cac502b52e360a184f885170a2c63e495d804a25724dac66d1369180e13e8603045d262617086a884b7262412d4b8986f612bc37d439f8a5a141c008839f12d12e06009874096ff0fa405d4b7d871602ea365c5e50ab21b2a5bdc6450a862afc2c0820703352ca62f2858716512c8e23285eb164616f25bcc3b9151925261df83b912912dd631b863505d20c925b8c31314fa150c38282070b012db620c841716b7115421480ba8df31be44b64b4787c20fbc0324b43867a2afc1f48430967f0eec1bd4b3d8aaa0d1c5318344964b0d1c7ce8344964729140468237165a274424e89488eef145c030877682b3157c21685e7066e056419e4b2185760422584c3c10cf128861f28a2095df04f47f94ae7889202ea023c17302be05c4023815c95bb3e946b549c183aa2702568c7d3010e2b3e1f585b2958f030422980d88c9f0d24546864e95570004552c459153f106454ec4150e8b0d24522850909b625222ddc21f1da6107c75f428f854608342dd8745051d253e172840a924f0c944a78927089e19c24b6c2b712d92a1628483df01752a06246865494bf16047bf857c94b7143c4b443658aaa00342cc8a8b0392071c23f84e30a1e0d9405d4a3f8c8a154c2f18b1f0682297a517c6450bc6413c272860c8e67122439946e7954a1ba21b4c20f1ebe40da057c369001a2a2c0578b46874f0e9c3734a298bd6105c20a849d089602ea4bcc0f701e20aec4bc4a2180be28820ebc1f903360c0c0eb4a2384e20954180822e943b270412682f10181281e078880301e927d61868313045d26ee2a284b7137610624f7c45908b636b24ddc5450a8612dc4dd841686e715141b9841893bb0d245228404937f12d420b47d985ea1f6233bca871faa138433b480589fa2012397c4fd0e5d26e60e28aad037d268601580d692ab01744ea401d92aa00747a749958a0a1734825499184fe066a4b5c4f705b618743548a850c812546241834692830c0418681dc92733f040fb830103b924de1ab867915062ddc28783b9086202ec1c88336924f14241e3492185e61aca48cc42906720d0448c491b8b5e28fc2d9433986720cdc0008545082d246620884130a8a2b42489c5551ece286c1408a7d1505244624080ba8f230af405c46e58a1612f235cc9dd0d721c8a17ec6e50daa1bf43c882fd019d243614080b8918b155419b48478c9a02ea420c5a50bc1201630d86a88d37180432a447588ea1a6a3c7c3f709e61e3a141c28309223e12401c2e702551f6628c81268fa328bc80247af89c61e9e1f380ba8f4b138c19583e7017611545e3476b89220a0c32a472f8c4e1aa2392c62914f91c8e1ee8ac68b6b0e042cb83230b6a0ce46514721856e0b9405c4719802605c40b989b91e7e011e17580468e0b150c540464f9ee6267450e424787ca3dba122ca3708b60efc2098b651291048e13e82770506193c3908123048a14a429385170a2a143c42582470e32153431d87050e9e202c05588208e0b04f438287230032204c415884110411c8e09e8807100621043fa4705802e008418987048e33005c0108313102a00643fb87058d8a021a123c2450a4e193c13b81230a2a1534287863b000a142420c82831096145c390802100060a0413e8705006200dc1b487190ae610cc123881511be239c46e88a711c2236c3a785c307ee36c2123c54d0c7604f412381650e0e229445e88b30e9e2102382c13f027a1c140f9876b12ae2fe2382c13d102a22fc3a787d08df712341f080ba8ca7227405d4245824600842a382810ca6231405d417f8f4a1f643f441238e5e2d343278021000604f4140827d04ee0a0c329864b0176212c091817f0ae600dc0f98a7b117d) (ReplayFast.packedGroup 6 0x213c2d389910052219c0fa87ec85070084561426b800a000c79b813f04b2215c09e8d9b041a21543048058825f03e4430886d0d76218c27e80990a9a0014001813f0a96195c05184f50192030c429823904ea122c16f82d30cea19f479b869b092621a430d846f100a1f843f38fab0f0211140978e8303a23b6a097c13f027a0ff43be873d041e09ac151863f14aa08843a981cd1c6903e6436886301321534002813f0a96106c20a812f01f219f443283f70506096416aca7305a50a0e4318005027e032442b86271daa3a9411f8db4825f21b443180990a9a00142a5867510d604bc09182d30192215c31382830be217e41c188548507106c2a68547027a0a0c674861285a704fc5e9412f90d6106c431854d000a151c09f860b10d217cc30d812f05061a4406442839dbe04fc75982591b7a08fc42b412f800a04fc061880b04b21d3c6de40f9800a153420d841510c621b404c8003027e195c3368f3705aa03e4434861b100a1f847d5847510aa04bc061880b04b21d3c4eb84211b6904be20d835081f321b400280030cda3cdc4318099027e04f4091812f0c4e03e442b412f827a180c42a8005000619b479b8099025e032442b820d1b361d3c40581818b320a0a097c005000619b479b813d0246026409f80f984b2095427a80c306020c14429876b0d1607040ce88508133153400280030cae185c31d8faf024602641a480f910c621b427e86bb025e218423581810cda3cdc16a86a90fca19242848021150a02ec42e83c907ca133c3ca87ec830311ac43684fd0a9a152c32b867d10ca0b8c26383f71e9612640518ab70f0d04be1a480991f5e00840028601091204bc5d48436825f122430080210006151c2848a850df602ec19d896481f30d2404c8faf0246153431d86170042001432b812f05d63d2c05180c309220ebc16980f9150a0edc0c08928876f001406181230c020eda07cc6170a9a18ec7d7812301320d24097800505d63d2c0618491075e0b4c05180210cae2ea40c080f8875f0bac7a580a3004215342a58657079202ec284867d057a27b44e58181127e0f7440342d38a9a18ec7d78123025e0bac7a580a3025a026430b854b0cae0b4c33e82bd13960604499893b127e11ac26386c10f1d0b4e002854d1f5e18ec091812f05d63d2c061849101461b0c09683490132185c01086570cda142454280bb07c60604269893311f624fc267846b05a61b0408242dd827e0eec0ed412f9f5e048c2a6863b05ba0b8c7a580a3025d0b767d78349004215342a5867d0a122f020d4c1770d0504be361834901323ebc30b80210cae0d1c24686fb098a060449988bd05ba044c3878781088e11ac07cc9290c0210da076c17d1a1102667d781230a9a18ec30b8021000a152c32b86750ce60b8c7a580a3018612440768a85013209a40d4812f079a03e44838931075e21aa1e6c82d108604bc41d83af931211b4303426981ca3cb2097c51b04d103e604c80210a9615343398faf000a18ec091867505c63d2c061849101da2a1430b865701f213640d4812f04d3147c27e850104d22402097cfaf0a96153433a86730c760b8c00281231e96030c24880ed00422a1407c81a909b204bc04c86bb0146185c32b818110c6217c1e6885a8353008454281a9096612bc14a8b37061a0f9c01080030a8e04fc2a585730b6207641d783ab00d20cac5458a64813300842a5854d0ce63ebc002863b024619d41718f4b018612440768a850146185c499886d128a247427f812d0d7a160c14a82b70576235442684d9079a24241f3821d013224a4195901f08650f3623683cd07b1160e35e8021096603940d480bb109a24241e484d908da0f664c5875081db153431d8faf0246152c33a82e31e96028c33986170cae1ec4076830d052a039426983d90302228c42685b91289134e42e891503031b0c17086d881db06042a3854b1f5e048c2a686750ce618ec17187b10b6e00147a580c30922185c0108003027e195c076896d03b2015c26988ff0a7a142405d86fb07920cec322843312fe160c2da85d3140116d600185bd01c2232446988c30b6a223a2decbbb0b2e170c44f45978b2a165c49e40e1827a206c07045839252213404c88d489a7153431d854b0cea0b8c7d7812309a63d2a29ec9050f6617342e2893e84d3245c42f82691239134e2de80050186048c32283b684d311b44d541818a963ebc091854d0cea18ec17180051e96030c0c085bd04d20eda1c1c13d0ea906062a3854b1f5e048c2a686750c760b8c0028f4b01861244010800303020cfc21b82698a9a407a0c0c54d203e195c7d7854b0a9a19d431d82e302463d2c05186730f620e0c3d485470b6e001406184910c2e008409f84331216251c18682a1056e0aec14881d90a7a09a42bf8b89005612fc278850903022654428886b0fae213a134c491024615e43cf84d2830304b429e8491004210cc30b85470a96195c2bf88fd171200ac17084bf0a1226542c1826903022e424a3c491024600842a38295017212cc4c080bb0afe0dac29e47a990ba1b0c3d443838a9a407c1c143d990a221ac2dc882c87070d2c00185470676152c7d781230a9a19d431d82e3000a3d2c0618491004210f47d780050a9a18ec091854b0cea0b8c7a580c30922000c2a3834b067619cc3d885b70c2e195c20a890b0afe)) (q (ReplayFast.packedGroup 6 0x3ecc18581231ff2209c40b86bf00de1b5457a4181861a07e47fc88cc8127202c0018033100e02642898021027e04f412d8123090602ec1588093102a1fa4404881304c20ab428f81a5056a05fc4068575033607e4412830d10220b5c13686dd0b2618040c0451f8126202c12d82b1027a203c28f81c30f921a2c2e940939016096c1588099100e024c28f87c90b4219142e9c123000600cc2a385d30b4e1b0a2e9c003006604f444a888f0ba629ea2d0c0990906048c09e86550d361a2c0e18831012a226228fc09909ab144c41e42b18132048c289813d0c0608b43e483011571024e2898021090602ec1e48123000600cc3d98093118622fc41a87f50fc20994147caa10561024e0018033051e0ad400d80930fd50ad609e8bdb043e2f5a147c0931075096e40580030066201c32b885110ae0ad43f6827904b6206441d80931185096e403880b0cae214442b82b5000600cc3f6827904b6209c424809311a1096e403880b000600cc32b885110ae0ad43f6825f04f21534103830b1372189428f87b30d7e11e426a85a10fd2204c0f6828f102e03ac411896b105618fc12d85f51051168600d87eb01261fd228fc815106e024c45f44d58a3e2f6c23c86bf0f6613543f4880907b60ac228fc13f17b1135611f82410dfd0ad600180330f6604f4443887510f220343f7882f0d7e09bc00d83db056221bc15a81c2856304fc15881ed00e22f6428f8bda856b163c2d385a9111221ec26a82b50b41215e405854713e5214640584d8909b06044ef483f88023ef20f4c1e903ea1fca41ec2f5157120e609f8cbb105b159c644461b96b2186a12dc82904b62022405c0990a26008424085ce900f02642898021027e02fc39482ed161a201c0d1848101760fbc44b4807813202fc09f825905da094c13988058c5a1e0223ec87d133e11f20c0c0210006151c4b281810d451fc61de83448fdb151c6ac47e1802e007c00d88730fea08147d947dd91b2229c2e688e68133291401080990faf2ccc05d47b3826604c43f447b18592165a054c61101511ea609f8d4c81333d8c04c479f8b4a0c6a3a6c1090dbb1d3436e4795843e39b23c7c54d0a8e1a2c30643a98b4a15ea054c005018a153431b83a901521d3440940a98f1e04f4054883f173620d21d4c91f0752232a3c7c8bf0f0f025c46d4593904a203c2c988288f03151c2c0474d87521d3440f476b8c660962332c4870b010a2e332828b044a31c23aac13d16c51cbe2bf854d0a96102c0ff8675058e02e237ec13d06022e1a36cc13d18f606b465d46c3843615fa310c5470a961882360c54d0a96037c06e867c87fb04fc1fe449b87c2000c1f28035093620321fec06103b50f661fe83d9125d0ff61fe89330c3a2372348c2ed0e01140609f82f10a01126e1ef88390fb911f644387ef101a21ec441847d093519b601081088c7f0014333866901e91896418888f0126203a2dac3ef0af5126e099849a8b2f15342a580df0b6916462cb85908c3704fc09e8c8918f205f45f0460987ce15fa303c1ff0d05174e3f8801b101d171609f813d040a00a40cd45bd8246151c1868fb30afd16e609f81fd03b116d606e867a8b23227c2c888a0851f0b3c14745838daa01ba28fc23d1535146e0be86b88157229c05588528a0307e40ec4475827e11d466644f5827e04f46c38d7502fa2ff21f6c00307e20fb401a44d98a8e15ea269c8750156213a266c06307ca01a2262c4cd099220f2259c5470a960f7c1f185ae89330d443084099813200841a3835f13b911d60e88cd488d704fc0ec81db03f60192085c10b0e9e202a1d7c5470b020fb418d412f827e33fc0e88d18819f35541208d648133026409780cf075d0f3645e861b117105e647d861b11ed033e067812f013205e4312813f04b20ff41ec854d0a9604f4473824104860f3446a8603050619ca1e6c13d027e087c6b4439d91aa186c4684181873a0cea067c3cd025e033c04c8021027e05e412c834706920ff41ec86fb03020efc0858d9087fb186c31188e687b3250c31388e282f302642a680050a9605e21e6c12f01320ebe2a680050a960ebc0bcc17901910ebe499854d027e152c09e825911ba187449783470506048c24686730d361664301891f1f0a232c04b882085070d1c246828285ab04fc7e98cfe84f7008450c4179818609d4169867d000a0b54061412f819e0264002827b025e09ac3618178825f033c36186570132001411c80c9094602ac097893285ab0d1c247828284f715342a5867d068e0d7c141426b85aa03220bcc13f0cae0964473812f93121f9438989f081f3087455940cf813204fc09e865710c621b407c8861025e096442b82db0c4e1cbc3f086fd04d60ebc0bc880b0e9e11c413280cf1b1635e40be821f109e215413c8ce882f3026443680f910c204bc13583af10c6195c09f825910ae0b6c39787e70c4e1aec13d8855079a04fc12c885704c204f458b8d8b1af208643a981cd034e05e44298851109e09fc4a743cd90c604fc12c88570c4e04f411f83b7843e38d21d7c863027e096442b86271b361d3c405848b004229141a480bb077e3b2a135c8630cae21b404c813f025e096442b82db0e5e1f9c31380f910c21aec2a680050006152c09e86751e6e09ac3a7880b04f621541518261041a2e147418e430ea607840d3817910a2) (ReplayFast.packedGroup 6 0x264010826d06f612cc05d844f0d6d09b600e800501de026401084bf0d6e008422585d90175013e09e81c3003a026421f854d000a000c2a3854b0b5e188448d82c704da26e4031830503fe013c28785070a2219f429e8683052a0d2c0788a5109da0cfc6a48d25187634e2087c063027e04f40768cf8809f0264010804f017601f6241848109b1013e09e81c30c4215342a585470b5e0b1c4dc89f503fe0c1400e891b04da018c010804f166e041c03e810f027e04f466e8be502fa336a087c7ef10f622144398877105e0a8c26b87a280fb000c5ab404f879204f40e1854d0a96151c2d782c7137207fc0f0801d123609b404c80210cae15bc0278683034614f403e836b00c604fc09e8e5701db03b45f9407d8a7a213c3f7888b1346160c3f1404f803a0014334866701ed007600e807d0132043c02780030042144c07d8082809f007408780990a26008402780bb01f70fbc1a2404f821e013c03e88070132144c010854d000614dc23f8483090a0b3c25c80df0612045c13e80fa8613144c73589d50c6909f602782cf01be0264242847f027a000c2a38481067a043c3c980210a6e0eac13e82e780b21b72167c0990902120c29b810f00fa013c51a8513004215342a3854b0d4e04a44db844d060a19d425f837b108215ea087c07d003a0264289802107ca02ec08784510d4d043e04c8513003a01f41f2804f09760f1a027c10f00420264289801d009e0f9405d82cf0d8211444aa410f80420264289801d00fa013c1f280bb059e00142288a06810702ec2428082809f0b3c00e80990a2600842a3810f0f920bd402780bb07de0fc4158404f80fa0b3c08787c905ea026400285130b2e013c503410f80fa0b9c00e82f501321d8c16785130042000c18487d3041214d40cc810e871710842118eba86130b9c03e89d5003a0bd404c85130042151c4b78ab908a616d405d42e78a960b3c04c85130042153433e82e7017600741f883ef0a8e0c2410b8315824615ea184c54707e20fbc102857e85cf007403e854b0a9a19f417380990ec6144c01080030a6e0c24041c0850106081429a4309859e1b04001807d0132152c2a6867d05ce1d8c23f84810a26151c29b896906fe008418a80fb8612015c29a80fb0db90c5604c8481090614dc2a38ba10af50b3e03e80990a2615342a58129136e0b9c33e407d8132007402e8e5f00f90afe7ea86dc80df0c2c03742b581261b72136c13d058e3d0203ec01d0132144c01080bb07de0fc403e807b04d90ac655c857a821f001405c82170f6203d200ec10f0132144c010801d090a02ec40585471785043e04c801d016a14aa036c06d021e1b8c4818923121e1d9c11342078fea043c467401d8132144c2a6854b027a007415a82b10c062b4c10342b59016000c019801d03e3151c60b8d5c809f114c35b401d803a202c04c8513004215342a3804f059207c436082b509aa184435182bf0176144c227896e856b00740f886c1009e0b2440580990a2600844ef82b50d460afc0918724857f151c2ec857a856b026400e8513009e277c164880b004218040848003056a0bfc02942b58a8e169c2bd41f1803a2a1c027c01d10160264289854d0a8e152c2cb804f03e2183413d8207907a19d20f8c59703e1060623f818083e3026423f80210a9a000c2a3854b0206286421e867b073e0cea027c00300660264010854d0a8e04fc2a5813d0c263f5450c830d061619d40cd81f0803b202c00180330132144c0108547027a0074028804f040e080c2d483e9038202ec185848304361602103c607040d0ab609186c2812715342a3813d0c16016200ec13d003a024c02c418188022634219838b0675024e00e880b000600cc0c08547027a024c3018580812702642898093003a2b4c4058003006606042a685470a9619d433d82f50d062ae4305899d131a0a3e1f183e906f5081e001828e803b081c00e800310160a3e019826d8a8e04fc09e84d9024616aa103c0030126202c04c8513004215342a3854b0dba11fc05d83e307d20dec19d86ab131a10f4103860d0d1e3fe433e87d9136e11744ec8066840f02642a58513004211fc05d83e907c60dec4c6854d0c0219ec33982e715710076049880b0132144c0108547060a04a400e820703fa019c1f1825b8176120c2c0401d81260c347fc80990a260c140938313003a069440580210a9a152c12d84d9157219d435182638c021b7212dc0990a8e152c0bf85b10b6621340018099004215342a3854b067a07dc241872514fa02ec33e845d071a2f3a0fbc003006601be2a38d5c803b202c2a3801d00de07fc101857e803b00744058003006620c431281810a8e04f402c809519c622620bfc0990042151c2a5868b04fa0c542d8847f16fd01be405800300660264289854d027e152c09e81c302fe26e41ea830106161a4c0cd867500de07c6392878080df026455c878e803b024c405800300661ecc403854d027e04f432b881510321fa4404806f101e070c2c7817f10260984156801d13720f541858693102e066c41482cf101a1af438581f1200100760f081ff03ee080c4068707003a20920bfc13d057e2b8c0df406f90321fa41ed8809000600cc3d9806f030220340bf8263051d060609f813d04f22b8c0cd406f8fd207b40d2881907b6000c01987b310260ad40bf880d0302))) (q (q (ReplayFast.packedGroup 6 0x68c2a3833b0a1e152c09e805916d61b7424280bb02ce0f8c16e88c90b661cac5ac82b282cf04f414540e1820e008404c802d008a143c014801d027a038405d847f090a0b9a070c5470a9604f41f184cd0b663144088888d116e22b42ca80e10381044609f81d11889041e0228021013200b40d18029003a151c2a5811102ce091c0f58063020e1fb47d987250aea0c1418682690b661a8a083c0990a1e00840d185470616048c083857b0ade0f8c1e341eb827e04f40fc87090335059e04c81110006008401681a30a96151c014804502ce0f94019827f07c614dc58e80db08ca02620b3c50f034602ec2418485006608142bd85e114ae16da088c099005a143c01081a30a8e044424186528223008404c802d03461e02081c50f054d011604c802d0042068c00e80050006151c1ef8a5b0222011408183ad06de25e2022c111013200b4287802107be02ec24284830346000c2a380430066357400e813f06060c4c504804482230264016850f00420f7c05d848508fe04f417340458132143c010854d1eb60ab41b7839b05f500b6014801d013200842a680050a8e04fc2a5813d005a076c235806506020c0c17282f317ea08bc027867d0d46044405d899d008a12e47ea802104fa02ea088c3f1159d00b6014801d02ce00b44468853115e229c3f982d90a060f440f6808184760442016c167005a00740348029040e080c0f5829101021d544638855111e1fd428181e307a2358411dc5830e210206034820704060014001813f0182020446c88bf070609e42e5803101da21d20f5c069040e080c00280ef03d6098411d80c101010986460819d111d08ee160875482cf02640108167009e069a0f5c891033a235a0b3c01d00d200b4002813f052208ec12f812304f609843aa8279018207ac040887511b2172c0b38d08810301a40978475027e020411f85cb1a1107ae00e8069000a030414a8029111a214c45788a703d622e440885030d7e06ac54a4295827e04f46768cef040e1a24665427b803a01a409f813d16c208ec091802d003a01a40148203111a214c45788a703d622e43c182ab0a061afc13f8a951021080e09782210405098600e8069005222944638855117e223c4688207025a0b6428181e30d7e358452481ab0e9108ee016801d00d200a409f8383042e0814104823b04c2080c1038221119e231c45f87ff10e5081e09f813d040e33e2101c13f04063522130c88d10a622bc45388a510e222dc09682d90a0609841558acb0ddd08ee09e8cef025e1e0c45241eb805222340f081eb03de085c43888b703321f4a0d3c17b068900b600e806919be00b400e80690052339413d8295111a214c45788a70a060b6409682a5027e04f466e8cdb15ae044411d81a715110a5609f81d119b909ee45485cb11d9086e0b588d6840301a466f41c180b222920bdc48107de02ea027c0990a9a152c2838cd8805b0074014802d009e01a4001813f04f6015c6af408180d222bc42f881d014a11d2027c02d01320084027851100fa14f415e85a50d45013e01680990042013c05d847f090a01e414a830307060afa03cc2b705761b72027c3e90a7a0ba455c82fe808b120c2428635018239aa016c01d00d23392014c01d013200842a680050a9604f402781c1040201140208029034612041f780bb0a0e144403e867d01e2169c163817b052a188418182e51f2a01a4043802b005a1b7401087a1087900a602781c100f2020400180450a8e0cec0208099004215342a5813d043615fc2bd8029090602ec283851100fa19f4301817b0d1610f436e421b809e070403c80810082026401085a700fa02ec23f8483090a0ad203cc2cf00f2086c14983030b7101e602781c1059e1a1c03c80990042151c2bf85810b4e120c03e80ba859f0704167804f0382010400e80990042151c26680690a1e02ec2418581090a11fc09f8a310db90b3e2a387d304d90a4e2a383150435070602780990006151c0e085270906121424080330b0215ec10d85a71f060c0c02882691f921ada103c1d119d9080e0e88d0a8383026410185a70a8e008410381a30af604f4163857f03fe070434585c702461c94001804f0a1e02ec1ef8051036a1b1400e8021027e076c17b82931431081e10182c70b4e0074010813f027a01940ed82cf0a7a33e46848d19040e1bf40e08a41062607fc55e82551a9609043fb88e10a3621d2103c01d027e01940ed82030b4e0b3c29e8d19027a33e42c7868b1a92088402c8206859f080c2d380990042151c28880bb059e0fcc2bd85ad0dfa2ae2167c021013214442e742b196d23422101c04f0042000c09e807d0176080c1f48ba500a20b142ec81c08407008403e80bb009e02642a382b10dfa0b3c10182ff02462ae439742cf809e01f415886fd0132000c09e8051058a07040ff826915720c6a134c54d0a9619cc13486748563151c2a583a10b5d080e04c848104050ab61ef82a7889e02ea0dfc969075901f604c854d0a96141c3cb404f80fa013c09e81c30b5a080c0df8547066106fe09e81c3009e16b42d480990a9a151c2a582a703fe1dfc33a81bf06020ac2136c2ad09b1080e04c80210a9a152c1f3852d0f2e02ea03ec13d0386013c2d4807d0131013e09e81c3009e169c101860507aa3d0c180826c84fb121436e426d8a96153433a867b0efe) (ReplayFast.packedGroup 6 0x80c10342f387c6126a067c2f3019d0c560478ba2861f12344a8413b811604ea184c529061d0bee292899685e7028c50f40e38836038a173c555126d08de046823682db14640b642d9890e1e92167c2e512bd0b0e2ab86f481c30b8407042bf87d2210213ec52f04f90ad61f3895c8567154c51742ad8bda26fa155c08b15810a960088bbc852b142474c41878016061a0cac55703290a462a9904e851f0af44da428b8bd62aaa13ec4dd150909ee04789ba84c302344fb423b890e1eba104c6450bc6154c30582c3209d07be31b85110c690786115869713f1076604580c282ff070c0ff8b3882f7000459e411186762d0c55f86450a52280c7cf410784863a4207dc483017502661f5900c8103087c67c4075800600b608380328053010c1d8401d813200a400e802d0a4e05fc2418547090214dc037ca150af500760ec8099004207bc00e404f8a8e227200ec06f005a00a400e8099010201d42838511009e2ca407d806905ca11aa07dc13f027a076c446853d19f206b46a0407580de07640168029003a02640108547017605fc304854700ea2d1c2bf40758a960dec010813f03b60d141ae817b00e9020603781d9005a00a400e8021027e152c04080bb02fe0fc41f683e900ca0dec0ed8074810301bc016801d013214a427885070a222ca481085e110a622bc45e81e104120b843f983d1010101f662181ad189d01d6001805310e2186c446406f803a072c130806903b20264010854b01f602ec283851100fa01bc30c811104760264288802d0a0e2ca4037807d000617841828ba5177201d2088c02d165200740e58069004215342a3813d075604441958d2f0a7a2abc189857304eb08b430841118006151c19e86010b0103ee00e81cb04c201a40ec80290a8e03ec1f4860881f7000c2a5837b022203ec029426183b2026401081ef8a8e068c287865283b300b400e80990042152c0ec81cb03de14a428785070a2201a430c8b29140608ee29e8d2e83df07640e5801d013200842a580bb099a07bc11d8619097616fc672423b803a07640e5802101761334014800304c20f941ef823a84c300740ec81cb004202ec26680290132000c1a2817b07ce08ee0298111822234ba0f7c01d03b2008405d802d005205fc0f78261047615dc7cd423b8006227c5a683e5047509860e584cd04e907be01480210176076400e80990a9618640f78a8504d107be0e584cd0006152c1bd83e500a6044462841d9805a00a404c80210a9607640f78619095e02ec0bf8261051e22da130c0210176152c30c888d000609844578a8507ca22b402985951071098601080bb0a960ecc134837a83df00740ec88530052223401680990cae098429484f10a1e141c28888af165222f41708a03116e14f40f783cf0ba9098601481d9005a007401080bb02fe09841f783e506890986266826104eb3d6c134c3e70689098644680030477014c36c813f16b220b20ecc01d004204fc0ed81f903b20b9402780bb168e1fc20fbc88f101e025c44c40e381c60e1c2f988d083e3048c53e4181882e39aa071c5f9070d01d600e8099000a141c071406f80fa0af4027404587c61362016c0990042151c01685c700de09cc03a804500fa02ec2408580808b01bc189813f060607640168273061602642e38029003a00842a3854b0d4601142c081a300d2071c5684167918e173445240e381c6013a022c06f06160084351802d04e602642e3879f003a01bc189813f06060764031802d04e609d4001803100ea02644e480450b8e00842a386570b02068c24080bb0a0e11f40b38845040e080c07685c911a9059e09f8bf30ace2fa203ac06f005a09cc04c85c7075d01be04c802d139201142e38029004204fc0378305061a2c3412a8463016e114c22e80bb00ea1a8c13484370db901d62a3854b0bba0bfc2d9406f80de00842a5854d005a02e417186750d4619f402780450132171c014801d0006151c0b38677021212ec0c085b300a60fc40bd85811f6601d41e381c683db088c3ca41818a8e07b20b3c021000a000c2a380ef0302059a0f6c52d0751060641f81811339059e1c486dc81c31414089406f805a02642e3801d00421534002813f0a960c047a5825508c602dc229845d0176038415e82c90cfa03bc25f816700dd038609f802d0602095404c8f4b08c6008422980bb08ba02dc2e3854d0a9619cc33a8291097e03840b3c3eb07ce07da070c13f005a095404c8f4b08c6008422980bb016e171c2a5806f86f6068c1f281f6808b02642a6813f0a9604f44fa8271144625b41178631058619d2016c0290132000c2a5802d0a1e0114070805300ae0f9403783c70ade0df404c80211faa2a1c180892704d101be04c802d0a1e00840018029008a038402983e50176121424181a30f8601bc0708021013200b40d1850f000600a4022805307ca02ec24287c30906059c0f8802d000600a402280e100a6041c00e80990a1e00841f280bb090a120c23f80570346151c19d813d1faa405c08186b703c707040f184f9044a16ea0f1c8991162218446d881f124a24a415581e305b2187435f8aba838300140608855117e232440980a51309059e0708021013200b40d1850f000600a4022805307ca02ec24287c30906151c1818d5c820f04fc02f81da81c30264014802d008a041c07080030042)) (q (ReplayFast.packedGroup 6 0xf8424d45c9898200142a68a9c8163007403985b11bd202c42a5837f003a00842a6813f1fd20efc1a3812f03b61bec45a88a9163e197c35888bc816337a42a58a370b6200740398021027e3fa42b580b1025e076c45e88b50cbe22a22dfc02109c116ee00e80210a12130a11dc23b068916d6175846a8b63007409f8edc839f073c06145af809a008c04d8ece8b5b116c0468136895317ac51484a9082d16ae17486b48b27157c2168aff03460cda2c2c5891bdd0fa61dd83e889c7074468142f986a60be2214c1d11a090cd61f88066862b12dc19a8379141e0c521aac22306350d0e00080d3067503e62148b5b01f22db450b834286a710941aa833d14260cda17cc35316f2164c1ae83bf05f10d4e19c85430a922b642128429068e0d4c2c280ba826f04dc06444dd89ba138c20945a58832104c2f3898e8b43017401945978bd62f2458f459580b20b2a19cc59508aa11241c883b906822d6c1ae83388b2b2a3422a844907220d741bc459396f20d741bb45838392004400383950a96151c010837b03460a92294c1c91eb10c461ae80bb06f2168c188808f0a5d0ec629285290a4e141c287866b07610c561e08314834f069c536440d81a61032298c5310a6e10dc2b8c353066e0f7c546456d9e7a1b2c589456b88be0a9a29dc3570aaa01ba19ec00101a60cf20acc35702b114d64ba821f0d9d14be5368089201a0c147e2451f803a2a5a1c8c39116f9146e1c6858907da146c1bd451d8b121cfc1bd451b87720d72183c01d060d140e22c86ca89f308d45bc899d14950be648c80ba83f740144be806503f60be2279c4510175138652287d686bb12a41ae438d872e0e3405d44d99c06135e1468de6876302ec1d8850706ed13561a2834908c21e9a265c22b017112fe2e3827715020d1a257c5e50d1e183224ec33d1f620cea0ffc1ff1219126e5b284870175052e20f814a88c7118c23ec5690ace330a231cc8f0aca322a1b9c0d306e5117625c8ad4888f08845a4437388b20dca21ec513016a049a219c2e50f21100e01283ef01110ea618283a887e728ac07780f709c21b920e4c0d300020e547b982a507e60de40e489d306a60f041df905b01750fce069853b06ea193a1f6ca3706fa0e5c05d43e9878602ea1f3c29b01a600041a2887f080e02ec7dc837881a7155406943d186aa11241a343cf894a02ea1d4c2051c5d0e7e1d4840285370d544e341258d4e3d8c092421d84822eba0bfc17f0069034e1cf80d301160872069c29b01a637f21d9c43f15310e0e10f8f511621087614d80d31b45067e2b38e2881a7067c10e829b01a6159c2a98e8e81a70ecc2b385f10536034c2ab85511afe38a4745808b07050ece14d82390ace159474880d31afe1d0c2b68aec821b154408643af8ace3bca1d5c5671b450e862108eea873f034c10e436f8ace340210ec29b00d6067e0cf829b043a034c75e421d833e0a6c10e808b1bf908760cf829b1b45067e2a985510aae0a6c0cf821d1b1e2ec410f83f500b2289c21c877d0f6e0dbc0458b05160e36846d284211f8e0fec2fd85fd09e610fc23784cb0aca0d1c223856b0ef628942e8875086df0a6c0488afd0aca380210ec19f01a6154c2a885570536379c75f8059011e08941c58ff7087215946118ec11f92256a0cfc557053635b40698e38820f159469440d386de0e7c0478553053615142a18005020e15b428e8363075e034c21f8459074229dc39a8fa50755034e14d836f073e041c1b1856d06be028c06985570aa6016410e819f18663c141d0821f019a187c4b3419f843a0d2414d836f073e041c1b185450ada00142a1851d075e0d7c05180d30aae154c02c808f04421f7c1d9825912ae145c6c9819f14210ece2a2829b06de041c2b680050a8614741d7839f06c61f7c0d2821d0692023c051800102e605c41758a2104ae0c2c5e28c68843b0d2414d836f073e041c1b185450ada00142a1851d075e0d7c05180d306b6155c2a98059011e154400086370c660bbc4ee8515076605c45108799043a104411d84e700a237fc57b87de8767154c14d83b3079e30cc066817d12b10f3e14d82210e3605f460143b38536375a1d7c239047e090c0b98f771d21041e1b7808f05360d1c22c810704863802083c36f073e0a6c2a98347087e116408383a1011e29dc39a8fa505360eae4ba8c02874330cc78280cd0486087c3dc410786de0d1c22c839f0aa6154414d8ff7074208fc083439f8aae023c14d8dc486df154c2ab829b07563934111829b0756155c1b7823f1c52090c7278fc90aa2154c7fb8c0b073e393421080590872256a1d5c39f06de090c11f82390aa60a6c2a183ab1e0a3f246ff8ca70e962f521d5c29b0a860eac7488fc91bae320c3a58e86875708840b981770ae20d1c21f814907531c747b58a98873f0a6c6908fff1dc90dbe2a9855105360dbc1cf8ef1205a3bd21cfc36f05360e7a1d0c599043e2ebc21f820f02ee1cd456e8b9c873f154c2a8839f17de3cec40d8c2f08420da21cfcbef1e7626642cc4383a05a37fa1b7c5530aae0a6c1b78c0b1c9a13e4111836886df0a6c2a985570aa23fdc714829b06d7159c725435d893a02ea19fcdf90191064e0f08193032202e2198c4010d550cae12880c886370a343408a4c85fb04c417e4245811a0912154c2a90f09081e2a989728407) (q (ReplayFast.packedGroup 6 0x12e0b388d48033135c16e801880630f8c19a401980f60d2403d8283003a00842a68019006218ec6e785150f320bd426684a9017500c600e80730032235c053807b11e20a0c00280c311f6189c01883c30a2e03246d64031803a01cc03d88f10032235c06188fb09fa1aec05980310506008437d88e908da012c1f480bb0b760f241f283e307be23cc3fc88f511d604cc0fa84c914cd012e00e807311ae01ec0258005027e124406280ce8187145435840b3803a0b3416d879911f500c600e8073003223dc018881700f623c446b862304ce11bc141804b0042001405980c900c2017445487f90266038409081e701860fa408188c0824314b4100410389160d42070c13f027a38d40e88e6e81871afc110821915bd02ce00e807300f623c400c88d70c46029c2514031803a01cc03d88f111ae188c0538005027e032c06283d68033029c00e807300f623c4141804b000a000c09f813d0186018402e82ed024222a43fc87990166079c47d8f450d760b7c07082550e02048c1388877006223dc0bc88c100321cb410c8c1481c30074039807b11e2000c00280c3024202cc7a284710506018445482ed0f3223ec16f84fd00ba1fe40f38517014e00842a68617163e1bec47483db003601c437082fd1f4e1dec354844507ea125426088f28187029c00e807300f623c414180210a9a00140018f3709fe040c3cc88fb05c2038438987e50262185c58f86ad02463d2c061849107d2159c1004131800a04fc53a825882070074039807b11e200140018f3709fe029c1418547027e0b34180830305de0bac08988a900c6292438987e50206096406185c50262123c0a9c4910b0104c614180210d89040e47d86bb11e213fc096801d0042153409e8617163e1ab42e188f50aea40ac43b822f0d3e079446082af1c49029e00e807300f60a0c02580210a9a04fc05184d7047e235c12c8121014e040c58f84910d89048609f82590a9a1f6417686330246094a081c5b500d101ee025801d00e600842a58103115201ec293850f0a0e144c30c846b05d6235c090823f0401048603d85070a4e152c010861904020074039807b0a2223ec00280030a263cdc07087130fca1c443b8850f020622a4235830511da04842e088f505d6235c170850711e613c402582410d52196447c82bf11d60f2c1da4121803a01cc08188a900f6143c289846b05d6235c28888fb000a000c79b82e10a0e149c2a580210c3213c4025813f0802377c3f2823f0e26038203dc01d00e6040c45482830042151c09880bb02420fc41f7807b03d615fa090c01d00e6054c476810311522e4c47d8283000a000c53680650ff2048428080b50b7221dc7a288f50032170435c4153804204c405d83c9003a01cc08188a9172623ec35d8283000a000c1f481a307ca0f8c1ef83fd098623a43fc88f511d63cdc479813303ea13242828153102e299c19784790dc223dc524812301c2028c06d4153826611ec00d852302a61c8a098c01d00e6040c454848509061204016801d00e6040c4548b93026211442a684830c6a07dc7354131803a01cc08188a905d6294c0b5846a82070a0c010813f039604c452980690346040c2ce8258820704c414181cb14a601a42668021020505ae2418021034604fc0b5825304e61e020b5c4830042068c2a384530e021602098c1cb0506007403980210262205c242816b0356144c21e80bb05ea06ba0d5c02100d2133428780ba82d70074039821a8263007403988d705ae072c141804b00421534002813d019604c4132816b0182212c090832511f61aec22880bb077606bc261824102ca23cc43b84f70a5a18d46e381d1039a1ab43f38753054206ac0ff88928a5b074478d416b803a01cc46b804b02d608fc26b41af803a01cc47d81cb027e377c0d785c311da0f8c47a43bb8a962cfc1dd83eb00cd135e141854b1fd208020b5c13f02d63552053c0050006029c7a244a98a9a192431b449b8e9e042c41040a791e2029c79b42ff8a2a0f1a16ec56705b90a0e00e8073027e1a1c14188a905fe3372214c13f085234e220ac54d000a1dba1bfc54b06fe141c1a44401809604fc35682411bb10bfe0e88ce485bb012c00e828d1c410a0e025801d051a33aa100c13f1bb107de2cd83448097012c0978b4b1bd105b60fb81cb033a2334058c8ef012e2302025c04b016208040b6404b803a01cc02580b102da008428384c1115237a416e8ae682db02c4141801d00e6012c45480b11bd200842a680050692142416e84c10176166c7ba802c8097012c1a4804b02da02c46f485b1003a00842a680050a8e142414a84c1082a0bfc45e865b11761004244860101762e0c1f185848803012c459816d0a9a18cc1e68df285ff00740588de90a1200142a680210982105424d82dd01763dd4244802c809702c46f485b1003a00842a680050006151c28384c10802012c26b82ff052a068c2e582dd01763dd4241802d8006151c2c0802d03d50bfe05882019bd2152c1bd852d068905b60588de90b620074010854d000a000c2a3854b0a1613042e484010096135c2e6837b02da2484254862905fd05b62d8854d0162008400e850b098200142a380030b92100402584d70b9a05b410045cd8042007428584c108020a546e781a30b9722b44588323115517260588021003a142c2e4449b8a96) (ReplayFast.packedGroup 6 0x8424780d70176040c018402f80360f8401081a300f621d42bc80b307b2128c02e80bb0a2e00c424d8103005e035a02ec0210036068c03d88750af202cc1ec84a311ce013c4718527091e029c40a810b0256017403087f7114e079c2bb88e10b860f743ce40b387c200740108515080a029c359407b803600840d1807b0a2e16fa03dc04f0042006c0d18019003a001405985090a2a00c407882bb052e0c1403d84a307b2189c2bc888a80f7126c03d84d28167013c00d83e10042068c00e86fb0176123c08584a307b2188c3598887014f04fc09e8303060a02ca027c01b0042068c00e854d014e24cc28a86fb009d02ce1b6819a814f008400d81a311ba007409f86a5014e02cc44080c307b21bec2b98517006224b434688b302ca170c6c382431cfd030e010801b034602cc44080a70a9a1a9431d88dd07c2007409f80e10186123c05d80310a2e040c34689a11166018c0b28d0c81c324ac00c801d000a04f407a868514c2232c15c82bd113624c40a186591ce902ce05380210036068c35280b30af20f64061848f005e339a061c92b0a9a1a9431d88dd003a04fc06188f10cbe3b8c75b823f1b81030e49584f70a9a1a9431d88dd05b6006400e813f01ba126c34688631b16044c45981d10c5502ce1f08019003a0084002813f027a03d453080f102060c3428b819b06da02ea053c0210036068c35283e10a121bec05d83d9091e121c410891f014e025442140a78a9a1a9431d801901ca037c478849b10c60a1c6cd40979f52236a041c22706461da203ccecb0a5a1a2203ac54702a5013e31b86b08037006c1a3403180320014284851701ed006e01085470a1e006c12d804f00373efc00d401f8a96151c2d985911465006e053801f0a8e000c2878019003a0084002813f027a006c05d83e307be0f9401981d7052615ec02981231f460c14186812b052e00da00dc47f090614dc00f80030a1e04f400d87ed006601d4018880302560c0411686dd12a6015e0b688cd1162025c4524031803a143c22785470906006c3f686b10042000c00f85370066020c0cb807508fe029c531854d000a04f40188057060208b430880790e8e254c20b81e280f311fc36e40578032007400280030172102c15d80f100ae112413e40318032001407782f700f1006e227847f08d214dc053801f0a8e000c531850f003a0c0c1898f3104f204ac3598199010e0484018801b08fe151c241854d0c22080c22481c0803722ac408801b0fe5029e2a3850f004204fc12c862d0af60f8c153401f80320014001813f027a007c12c8b0d0c5a00b407080b304e6066c7a585a10f86029a059c13f003e201412c40a7860200de4f080f6803f007c2a3850f00420ef405d8483006e3572018c13f03e600c460c407981fa02e201bc50f077a007c01b8301004202ec24287c3027a08b401080bb08fe12143a640378042143c1de80bb090a000c01b801f032e11fc05c80790042143c1de80bb090a000c2d08019000a03dc01a801d0042152c7f484bc803f143c00c8021000a000c1858103003e0ef405d84850b421f0c4a5401f8166048c053801f104e205408188170606143c00e80210a9a151c35983bd105602ec30e847f103e1e0413c88130c2208342fb8ede803f048c2a3801f0b0102ce0918303003a15344c94031827e07cc3ed8bf8803f040c091830b0606007c0e5850f003a00842a6854704f215ec0188799017618d4234847f0c221a7c059812103e6030c06681d11b2d0486010830b003a151c091854d0c221a7c081825f11c6235c45f88e711b6239415185f70cb613443de40c3803a02c406188bf11aa234c11f82410cb63702061c20d0f0d02ce05880b3003a04fc3c5828d019a3632059c13f1d3a35f2016c10305c63d2a00fc01f005a2d2c287801d004212f401ac4490d8900b60308019000a048407b401f803e0074010813f006a00b445380a710221b141de856b0906030c45c88bd0c3a362c0668c1e814f00840534035804200d4053c4850d8900d600f850f0006151c2d087c3099a06ac52d847f0042000c2a3813f0a963fa40df85cb1d0d007e00f80170166143c00e8003006a22a445580a71022168423d81ab10a6120c23f88b9116209bc2d588bd13e21c3c7d587610c86108c1a64103803a04ca053c50f003200740108485017606ac1f183df07ca046c07580dd116e1fcc14b88b51066131415087a2806b000c02f80331f7e00d200fc3bd005a143c00e80210a9602ec24281031fd2112405384bd024222ac40888a703e6007c00d88710fe608147d9813386060c2c14b4121803a018434641038042143c05d8483005a02cc00e854d0c6a373c5ba88a8805b007409f82590c5a366401682e3052e0c2c7a5402d820604fc58682590c5a038400e85410a1e008405d846908fe0484016813f04b2185c45588b910221fcc13783db00360d3a090c019000a017c02e8089115622f442988b101de010c4f888ad0b961c341e984cf0ece0e12081c13f04b218b40708617003a150400c80050006168401b803301ee1eac1f2899d1172204445e885308ee09bc4f887c70c81038628780210a8e1214067cd95017502ce14280a78a1e006400e8021000a000c09f854b1fd21b141de84490ad612f4242825901ee018402e85a11156204445387f3003607ca03dc27f15d1))))) (q (q (q (ReplayFast.packedGroup 6 0x15342a3813d13be09d2038c4810f0100c6010801d06021a7c00d80190062047c02880ba8063008400e83010d3e1a8400d8019000a00c402880bb00e201d407780f7177212b41d3843480eb0c0c0388fa900420074180869f00a21a8400c800505c6032422b8507086a03c41d38bb880e3008400e83010d3e15342a3849880a315342a3848b093100c61828303004204fc09e819b006202ec247807480630c0c29380d880370084029848d0176005c00d801f8a260d2200dc01f0042007435080530af215cc09180170032001400d8297017203bc5dc846b036a00c4105401b80a60144010848d017601b400d860109da15cc00b813f060a01c4053804503b614f40a78d08814f020c0108053091a02ec2b9801d003e1a8400b8019010e0224018815681070d8c02940718032007400282e907e501b600b837e80a7005c1a240518c8a006a022c0170032047403240318a8e152c02180410b65007e00d80190042001416482bd01de03d42868846803704f43018019003a0084002869f05920af407780f50a1a02ec24884890db9005e010804500620144067806d003600c400b8051008a04f400f8603003a00842a3854b07c60f7c2d982630d39006e01880170006014400f80cf003a00842a385a7058e1a7c00d80bb07ca00cc136401b808a006c002813f0906191c328401f80a2033c01880450042007c02984b300d9014e02880cf00620114010813d0386014c036c9510175014e028800307be0e9200fc0530966007a029c051019e00c400b80450246006c00c8021000a02ec24181d9018a19243d4401f8062005c022812300360064002800307c60f7c1f280530066007c0d482f301863ecc0ec80c1060a18b4380405180da00c400b8003004201442878045090602ec1f2803307c616f2036c031002e000c01080510a1e011424180bb07ca00cc1ef83e30a8e0424136805280a30d1c018c0450042068c01886fa802f0114248801b0032007401080050006151c2a583470a1e02d405d83e307be0f9400b805101de01b425985b3057a02aa036c01b068e02d400c8005002e03c4077804509220a3c00180210a1e02ec1ef8547008a006c2a6833101aa184c57681f0802f00840228491068e143c05d83df07c600642a3854b00e2005c07e82c505920b0400f85b301ad005e010804509220d1c28780bb07ca0f7c0918003027a005c336805302fe036200bc021008a12441a3850f01760f8c1ef80b30b1e0f941e4812301b2005c03687fb10021ff4239808280e300840228491068e143c05d83e507be0f8c1e4801b016a151c0018a630246028c00c801d0a9a04fc09e82bb01ca1a6414b868d059a0c141748aed08b629f42bf8991002e2f1c30986a10b1e01c4491893f120624d44338473098e1aec27b812d020900c601880a70576033a06bc01d027a31e464c8b53043e2302038c1e90bae1eb4290876d00e21fec40082270ff9035600183df07ca01441f180450246006c00c8005027a180c1168a4309660adc00f80c301dd033e00d8019000a046428480f08187045462740b387be0f8c022801d0a8e152c25986011bdd029e00d8019003a001408c803101920b8c14b409581c60254464404f84e61fb2022c045003611440278346808b006c2a3804f004200640228119019d01160278021014e040c01880450175029e02780210a8e029c01880ce814f013c0108547014e143c06740b1860a0c3414b40ab87aa0c1414b40a7803600742a6800501922c7c169404f80360064010854d000a068c1f0804f080a02ec319811904d600c2027c01b003200840d1848f03b2045c0028533003a153409f804f04e22c7c12a4097803a0adc14b404f8042068c002801b0a66006424782ab03b2045c04b801d0a9a013c0818d6705a5025e00e854d027e373c798863304a9013e2a384870a9a184400d80190042068c24781d9022e00142998239055600743cc86330f520c2c34f802d805a013c04ac0e3070e17d4492404f8a9a18cc2a3861100ba00bc02783cd116501760588816809f067468d801d027a0a3451e8e72805f007476f828d1e5d00b646588c1119222941ce88d511a6038c16884d10551006e00e80210a9a04fc00d81a3005e096401680310df62c7a017c0210036068c2a6802f0c7618dc28a86fa805f006c01081a3003a01740178527091a1ac41ec402f80ba013c00d83e10042068c00e840501760f642848517082a00c4091868d005e110c08580ab01ae00ac0318428805f008400d83e1080a068c02e83d90ae602ec0188517003a1424346802f009e025447088e7114e170c2cc84f4812b00c428b801d0a121a3409f8627117a05946c383bf078a138a02ec04f003600840d1805d0df6145c251852b02150176010801b0346017429384e080bb0174017801b07c200840d1813f0176145c04a849b02d2362a04ac02100360f8405d80310206035202ec04f00360f8400e802100ba025405d85090a2e105401880a711be1a34081802b00c6025c1fb8d3c812b0db400d405d805e013c00d83e10042068c00c801d00ba205405380bb090e166c46d80b3021628ac47380a911ae030c46f80df012a20da061c65f07ee3caa054c019003a15342a380eb01ba1a1405440b3827e04f46c58d7902fa3002053c0210036068c28b807b8936128a02ec01b07c2) (ReplayFast.packedGroup 6 0x23454e4021805e00c40c4802f00621c646fb80211c1600c40178ffb047201746f44021805e0084018805783123fec14f8075049e015a018cdc700e2008403d8e0b005e02bc6028031150618e421f8d5b044a2a642108f7d0ee501ee038802f004201e632285e30aaa2a0c03c8be3053e117c0c580830862082203cc6791506143c1ab855f02e2286c2c08f5307c6211c21883a3066d01c66e38df7004201c403c8e0a80e337dc03d8071005e178c0188645053e37a403a818b0106082420d8bbf1c21020e12580b9168a05d203dc071005e05dc03ac171157a19142a981fd14bd01c603a817700f6382c01880711bd101ee018802f0ab237a45a086450e722f8c2b582b30d2a08543ad867f08363fba03cc031005e2e9c38e873b0da637a203ac031005e05cc11c879b1bd101c620e8221177e2dca036c0030bc619141998b7b1f3e0c0c139827903de18d44fc86630d690176821803080af07840c980b90bb62af2029cfc9040d01460018154809708241168290806b00d41a240319bd200c46e3804b1bee013e0098b3c8097000c0188dc70aae38140258d5b203637640c381891ff63d743a08c0504720bac145825704e209dc18e86db0afa12ac2f38e0b044600ca025c2370bd60082018ce0500621164010c0211c1900c67028599180a00c41108a831bee00847068b231ab601046ec834706961b9a021c75f0dd101060be823f0e3500ce21183688063381470580311bee05ec6f140319c0a382c2f3802f153e008c7038b411c121ce42b28e0c805f406c6ec402d88360682015c5eb154900862b28e08803f000c3e7401d893e387a00dc0030d8d00663ac8032802f122c2438032800b116c04684128007000c00b8b4c8007005c1a480210006121405d84610006001400c8021090a02ec289850701ee040c06d4003802e04fc09e80030246006c00f801d038e066a00ec01d0161007e0298003010615cc010848d0176006c00b8019003a001409f834910fe118428985070a22096434680f10a7a01a415d8297060a021c0878cd5109e21d4052880c8037001400c802b01ee005c010801b003e02ea00dc01b000500ae0108003014e141c07d401b802e12341a240038032008409f800300560bb400d825304e600b408e80bb00e2029a016c13f04b2153439489d50c65006e00e800300560bb400c81190a9a02fc5cc80210032000c08c80bb005602fc08a8239003600742a38a2b0d221ea4343810304e21994016402b8006006401080050056046427980c4805700bc001802b0032037c053899d0db900be01080030056143405d801b13a6024a015c0030036006400e80210a9a00142a3813d005e0164305802b0176121c018868501e900c660b8b5e8057006408f8097005500be001801b0042153400285470c1a00bc29385190a2610641ec802b086e02a2017c00300620bc401080bb005e00742a68635064a18da018c54d000600840188041017600bc39986dc8083153428c851303de0f6403640318006006406e802b0006006406e801b0a8e15343068017004202ec01786350e6627540338043027a0b140208f40805f005c01883488007006400e80210a9a001400180f101ee1a3408182bb16be0a5c17482e30c6a0304017806d017600c403d402f802e01a405a812f01aa030a001c01b002e006400e80210a9a151c2a5813d014e141c4ce80450176182c02c802f0dba03940018453089a12f41bd8a4f00860bac3808780808704f402c8056800704f42a3854d0036029c4ce860b00b2000c01080450a0e02ec01786dd002e007409f854b04b22c343c0844b0f56013c25e806900660dec0218084805f006c053899d0042141c05d804b000a03042a3854d0c1604f402c8095002e006400e854b0dba039402e802f089612f41bd8a4f1726015a017c13d00b200bc0288569027e01e2025c13d0a8e15343058059012a007409f86350096017403a8eb500f30a3474040758ad200ba028c01d027a3b846df80791ce5012e09e80590032039436e40458a0e2442018c0170a9a001423f81808057001400c80f70a26029a00dc01d003600c435a85190a16012a00dc0170042006c05385131cbe02ea00dc0310036008401580bb00420074002801900ea03bc164869f008a120402940458be2005c00e854d000a000c09f8633026203241ec8051093637046cd8d8b051a23dc40b88f111ae3cdc47689d709f608f43e381128057008400e8005003200c403a80ef05921a7c3e2804b003615342a385270a0e12b431980b3026203241ec878d0c223ed45288fa9086a0c5c01580451e6201b203ac01d028d012e00c801d000a03c407b82c9052d00c600d8021006201d405580bb019e012a06ac0b505aa090c23a40b38032153409f81d90c66096405940cf8032001428582e901ed012e1828303060200642a68005027e012c17180f70a0e07643b5404b802e00642a68005027e04f442581ef0166141c07b8433045a01a403680b5025e030c12082431ad2361c10f804a8187005c034813d117e1f7404040b5917a22e430e88a680f3090c10f88be80db01b400b813f027a3c6c6d6804b00f20edc74140b38a9a07bc425806d09360f646d640ab93a6008400e83010d3e0c0c00d854d0a8e04f413a407580ea029e00b834880eb008400c811f003a0c0434f83030036)) (q (ReplayFast.packedGroup 6 0xf4402e81450aaa0d5c541867900e22f8c018806f08120e8c48c400580be00e2001c0b101020494130808d08b6000c0058b77005e29145db89d106ba073c0028a591656057a058c0d70162042206bc00301ae05e2092c4b7141e05a2082c3ab1afd035e1458741000502c604084b7062a023c05889db09ba252420940b18102023c18a84b70892115450384eb01760ee41344081810202c469940818006035c04040b18006155c22c85eb051604140c581930c66057c4a6864b0461021e4f2817f15f102062b48d028007000c02181350005010e19c82f9068e0d241df840680570ee45a6400380060a2c6698003008634bc015802f19a900ae021800305160ac4001804301460004697802b19c9010e001804305163a82021c0430006159414580010c5e2d446a889d10a363ce46a2404380060a2c0cd402f8002116c0178a45176e3f8c2a483bf02d212dc0c0835c805704bc011c27b062a12dc54f8977082e11541b8823a8007000c0438d188007010c5b080430346021c015808d1a1234940408cd5004601046a08bf30b12000c2cc402b9a1200ac5d640878086068c05880d306de008c2b38d070b12159468685eb010d02c6021802b0ace2d9a021c1a3008602c468c4107950215f2058c00701a634440118d170b1225dc2f58ada8087010c003808f011a3322021c1a3008633e467880b101a6008c67b858912ee17ac75040b180563a82021c1a30086349400380d3004602046a08a270b121d7c0018977068e179c1a586e91a91010e05181a30162001c069808f024a010c08384590bd635dc4d3859712ee14ac1ba8073082210ac02c8ae1051a2582083c1a3000e034c08380230aca35142c489770dd62d4420783bf02c9010e0698d2b0046087c6a38589000625dc1a385e70696289c0218d4e83573c742b28f1883533ba4072c5651dd902c605881a2812f12d42c585ed12ee0dcc069866f055a1154098809713be03941dc83768347001c047802083433ba40118f12825704ac681419d9a5e066e2b28d328333021418982051f521e820cbc2231c6504260848cdc832b116c2cc41938bd611640c589af068d041622c818b2055036608280d8831711641a48a4505fd060624781ce82ff09e44f3823081af002c5a88ffb0e820a2c0bc80d71fc505e67fd818902e20bac1fc81dc82db003c054400b832a002c0034075968201d20abc5e302ad047e190811e82d707e41d44169848a3f8a01ac17b006901b603c806c82cf10945ad41658b120fb2014c4eb005105662ab897a8107050404141578aae2c62088c553022104fe2f3813f153e035622480d482ab244c29d8aa906261952097c08f00562d442a285e7028a2f8c06e808f000e04bc22a84ad0b4904be05d812f0029054e0838d2480e30174053891300e216320a7c5651d1904f675685651d5104d609a813c829325044e541458caa3cd4811413f811e04fa0a1c5651b1504fe2508e1e827b2a0c33c8455139a3d6c1e383e30b26244a097c08f0a4a03fc2508a06825b0ef454640c5818a39aa041c08302f604bc04180eb025a0082099cec500463ae2097c08302f603ac041804d023104864f58af31579047e1c5841f1da5035622a80d481070484075812b025e020c099821f1fae04f4020845d023d04f62b489ee8267117481740839fae071c1b1808282430484075809301f5031608a80c482430484075809c824304cc090812f025603ac6168eb9043e05f410e8baf00823bb411c8d9d08ca266a090c779024104ce075801b01f5007600e82990061020e1de85ed00621164119849f1c3e139409880830e0904c633986cb0cf504be0758020825b023c07cc0f91dc904ae0758b5c825319fc7f741238ad2159c76d412181d62f3207cc04d01363b0a01ac3070bda155409a8357006a10b4212891301f2177c5548678823f15a461c41198ace3ba2087c55b066d002600481c70b3228342878baa8023004459e40fb8ace32b2075d03d01622dbc08c8793078203ac08781190ade0e541b580eb023e03ec0568cca81f733bc075c1190f260f0408781190ade0e5408f80fb0ade0e542c5804d0036147c090817d01d504861fa8a7117d602b433f8985139d047e0878b770ce1046681e81088227162c28f410fa07a2d3a085c555016502d604580b48213159c6724105860604a2081c5670ad23c02075c3f515c22a3c075814881f7159c69240f780220e544c3837d0aaa051419d40eb8e3e273a072c76501ca1154224838c81cb0ab43b285ed096a162c56a845501c902c62c5851f096a17b418380b1014e034c3b282ad07622b54072c56d09ca19ec281867281072dc458140758bd201d43228553031612bc04140e383a62a8a06dc0db1c0103860c787571fee0d8c0e385531ea903760c78b0081b715946fe40518bce014206bc7150b59035605d835b006101b61b2835700d9033e32285e3063e119458f400380061032064c0030a51031600181fa8187000c3e840b580063d22059c0031f3102c6001863c815f000c4e140ab80062c9a054c0031fc1029e0018a78814b000c8024097800617fa04ac0030665024e0018f58800f000c00340878006153a03dc00315c901c60018a7902f60d5c2aa859f0bb20d4c07c833680bb0d5c2aa842d02b219e414a8336806b15c41194031806a0d1a017c45b165a) (q (ReplayFast.packedGroup 6 0x10fc1e0834506960c643ba800700922c246f34049887e0d141a58319043e012426c8a471bf5012621f8345065a0de42498f9107fd00c61e0834520b2001c018902500ba0f041a29059090200ac0028703002901160068e57000e0f0482c8345087e0d2c6e6803100ba0c647254031a0b20f041a28481000e00748018025008a00c453584670076016c25880f0808b0f041a290590092011206ed0351e15009e083857e802f009c00b40d79e063ce477c40d59da23c8479c8f28818702dc6dd902a816b3bc477b8f391d7501be29b864906ce01ba058c11b00c229aa04cc06900ca02641bc40ab822a077c59080f0812f15540968357150602160378483164901d61e08365019214ba02ecb79065a38b42b5403186920c24735400d80060174004800d0b163fa404280090062166455a85c71525017602e807519dd0216042812a80eb017400680751f7602160758cec80eb01d402e80b080f32cc41df8ab50056162c3388399061e3f241af84e10ada1514037407580ba00342aa835719e62de40548077015e14ec1878b2480bb00fc006903d1f7500fe006903d1c76003481e803f181a40f402e8e52805b0a7c05b802d00e90176723841f14de1bcc2b28e5b0c720a7c6b780cd206e34c410a80751cb100fe006903d0185005e08a825106561e24563400d8006005c0068cda802f0034010800d1b92005c00683c11b8a0d1404b9058802f00345848020801b00fc679807901560034677819f0136006c621400d96f2003405a83590192001c19e834301a6005c02e8085093a081424587a0815701e47f380d5015633c404d8007002a2ddc3a58ea1019e0c7c2328439077e14fc1ba84e1026e03fc08b80f5028e13ba06ac0c9188501de5bc8a8300ee19e203cc07901c2071c018830f0e7d01e6677807901633a8431c80ab99e23a847e48be719ea332c066841f14de1bcc81b8d31042a081c67d407981522de41ab817b150619e429d83bf014a0c3c23380bb072201e425288c51d3e281a054c4f914961d1411a40a596f22a0c03bc2e702a22ddc27c81548093022c0038b7906920d142288461065a38b405d403f81aa01247dd83c1038e0f0401f834520b20d2c21f80dc807f00fc04d819e807f02941e08007002a01dc0cf8b2f051a0f04055841f0c1e02a41a2803f204a3f241ad83ce814b0f047338e451ca238dc056809b1af6001c03b8014809303540248e531c7639747238009051a026c20f8c0d0162163c0528d6f0c1e033472d902508821ad406b83fb087e0ca411c8a3b2056396206bce3b0ee61bb46988f8f01023962052ce5d1c760a340048e470c72029472d8493138a3de44fe40b1883e397472a858d177e1ed42b280b11cb639647b88970809301243ba80e080931dd406b804881bb38f418c8e3881af0f041a4843f068a0d2c24080dd0632159406b8e6481bb0f041a483450902159472780d7a04a00ac3814045822a02945a384a50089012600a80070b5e31ca01fc04d083e1b241bc854907020e3c01f80490f82019407a843f023a16ac31986490e05035658480c382f6024c63a40c18a4e143c28b8136816f0a7c02540a5814a005408a81df01860aec01d829705ca018a013c25115f6335c05b8f7b004e287408a81dc816f094466b8027018101de052811500d2282c01d80770cba03ba058c421130502ae2b38d688153159c71a4097883e2972047c357062d02067e4829f0006178c39c8645040e18d45f1822d05821be42b5820909b603d2028c5651a79002600480551fc9002600583650012385c0288779001201440408eed0b320d8c21f84651b3a08fc5d78a3902ee27ac77540818ad20022028c0031dca026c00d8ca88013000c040800900a2023a004c0030012023e743809b00363212028c08f00a2396a047cb8f00a23bb2004c617001102060018e95000600146964017802e02aa02ec00d06b210bc00c83eb0331015600480518b322a4c3168030803b000c505834900ca04747354009801200162cc8363038e00145494009800616641b181c715d62a4c0c78757016e00244d44003803a116c00190590042014400e845b00060aac1a3848f027501460ca801c808705f4588401d803a1164001828b015241640104035820203d2017c1d302d605c2002c18f0eae0e24002401d80aa00740744023843e065a00ec003003a010c1e8812d006a00ba00ec055003a3b1c02a801d1b5201545a8801d0046051401880511dd201741218f1a80bb30dc78c8cad02da07b4019405180aa0082018c10d01b9008e02a805100410076001801d0046010c1e8812d005f0d5c5418679005e00c40b38051118a0e8c0aa4023804601565a8800307823fa482c802b038e152422a83108047008c2b28dac8073037c02a402380ba008c213805d004600e45a8855100a2051406e808102da159465840818046023c2b28e5b1872020478e408f80460392040c2211eae1bc48204051811e04fc001403980ba008c00e858d00a22d441fc81450072008c2b28e5b1e3a3c7c2238f1680e33c1c77e84471e09008e04780031fd21524011405d80ba000c02fc775004101760018b5101c200841e08fe9005627442a48310803b025c2f68003060e2d441fc8021011e3f5c25c9017003a03540a284e709ca03d409882170a86063452f40398aae062452f402f8006) (ReplayFast.packedGroup 6 0x159c6628089197502062ab80990006027c2b380ab001602040818ef31dfe3be4057842104460c6c78140ab8006159c0b18463194a004c037409f814a027c053c051161502962b38c9a813f000c2b38ebd0026155c2b381231d7a01be0378357093902662b380fb001e027c0018007014a026477440a59d720134761409f81f6003c59e409b81a62c2a04cc049000d025e2f48aee8113088c211831a80c7003c03140858b121b5a040c00f0ac63dcc5bc8583072a0a947de905920b501661e08059000d019e1e08a0500ce0bc442c407d86ae044203ac46500ea2bb203cc58b1fd2147c629407396ee01ca03ac35f027501ce28e873f072e1352038c38f16a901b62b38cd480c706c40ae405d8afa2bcc2c0402f861600ba02dc04501d90056045801480b32de41f34051800616ba00bc01700490126001809a808b05040124005800a009201fc1a720b100360068e30806b272c0134031843e052a012c03d004a344c0018d151a32311c06480311a22006c5f5841f1fde1bcc01a8ccf0aca40dc68e821500a62b8201ac63915b500960018035051a00946968d390092087c79c83830f9634dc2b28177034a16242a8839b1a7a05cc0b885b3053e0522012c025189600440284025804a00d401f8b8f01920a346928ce11e7227ec69187370b122b343e6874b09263f244e28d28807f00ac1468c5100b201142b28c55003e1ce403e856b007e1f2a02cc0a91e72313a01ac0251a6a000c69f8c5701922e3c6954025806a009455a8d12804b00d46898cd3015e00947f88d1080ab0e4c2b7403d801a33e201ac003007a34b4679803500a32e3c68f4035806a01b40ce403d800600f40128d21156a000c69c804901a202bc02840498006313201ec04919b600f46214049804a2ad42c580450ce22b8451389e31f92054a022cc490e2e314a01ec56f0f2612ec03c40358006155454186790a62306a018cd15009a3442016c17b006100965bc80030b16029c2aa8357150619e405285e90152021200bc0030009005608a80ee800b001400a807b000a40f406e8005002a01ec00b8025000a005481e8b410c2a1c5c0d54017800a005403d8005207a1854016817b002d00b6002903d0351005e002903d004a00545a08093195e0884513877d07662a0a00ac035000a40f47848005207a005c01a8ee5002a00a45e58da7001230d476180cd043e3ccc38e86f1013e108c0168f0c806b001481e8025006a00f45c78ec4807b005c002903d1dce00d6002903d002e00545e58025007a01346ce804d001204cc616821f1e66033438e86f1005a00d201ec005002a40f4220902501c60a7c7e480b9004200bc270856b0d8a2d3201ac3a1013d005600a803500090056002903d12c6001481e8055000a40f400b8015009a03940d04015800a40f430a803d035a001481e80170042001c00a804515222e3c7764045971e367201ec005207a3e1a01dc00d1cdd00d681e80dc802f05ec0968017204a0a6c05d80350009005e1b28016806b110481e80e3053e02e4010802f894e085c01a4017812604b407183570cf214ec2aa8097155215fc140801702de018419f4025800a40f40068e56802f04b40b88f6f02ea2a0c368862d00c60094529401581c6045455889c1042e02e407780fd0029001600b8005005e00ec01e877501f100f62d780b4807738f404d8e48805300347304005800a008400b800507820d145da90590eea00bc0268029007615ac01e8de71bf6111c5a48dff007f0854159403d809a380a01dc017005e001402680da805301346e24005805e005c0268005001200a475c804d011600ec7778009009a0a346ce8c2d043e084439d86f1206e106c21080b71dd500ee02681a8805300fc7254005802e00a4002902507820d1482c848120061dd401580e3053e15ac38180b9094a070c04c810106f2039c16c84e9016e1652014c017009a00bc01883c1068a4164240843f20063fa42a487750116034c535801d08ce016c1f7852509622f1c1bc802901e60a5c15b830b057a095c309817302ee00f401d80d6807b0e7c75f403b8aca01c2018c00d1c9500be0bd8016804b00bc08a8024805f05d453582ed004b01a4031824702e1005e0228031002e01cc02480210882031c81281270d6a001c1e09059140a00bc1a281a7004a0fbc15a808900ea0de401d803d0186137c14f8059059602e2024c00d002e011406e87751c32159476a8f391e49005e022801700633c2c730877501a9005e0038045001a00c40048f111d8630d410f828d04221cec3788ca90126037477290250882005c35a8da700ba1b7c81b4045808a0124010405d8aa60202022c00700ba005c0248045015602c40048c251d72364420f80bd06960c64193843f0ebe1ce43798b951d9102f67e48009184a0d1c1a2843f0d8a0fec3b986ed206e085411282b31d9102c60498c9481570124003805d002e110481286b5008a2e3c055821f001230b46ce8eef051a084439d86f1206e10845ea80811dd502ae812812d053602ec055821f051a084439d8f6b1e720d5c1a3843f07f62a6420d80b10b1a02f478a40b18746043a055c093196501760248615009201145c781a9008a087c024809319663ce414682110e763dac1ab8093068e0d1421f83ff07f6124c20d8963021e0e8c4bc80ab01610126018804520b2)))) (q (q (ReplayFast.packedGroup 6 0x2bcc03e8fa080df155c02989b115e61b6a000c001018100de00080368037000400d4063800204da02cc00101e9014e0c28058809b2c2400f404980022c2a00cc019192100fe0018052805b01a4047401980023a140018ea701262c2c74987791c6d00060008b3d00f60064024804d00aa01ec00c8049009a3a1a00cc069007e020c11f802d00c62ebc51e8177034a159c02483f50106028c048817b009a034c000806f0102040c6188ca51f9216640e38363003201c403f856b05f615fa037c049009a00246184063807e087c0208082805b0124026802c807f05ec02483f500020214031803e8093000c037804900ea39ec0348e3c809301bc04380491cf5021e81480498092021a03ac04900de01d2043c141000a01d603a817b075d020e041808d011605ec04b8087075d025e04b8083011a022c0bd803f00923a22045c001167a020c0458021009a02ac2b380a5020502ae04b8083009a022c6eb40978002020c0468062800f001c6be408382f6020c043c04d0092355a041c10500f70004001806280eb05ec744406f80f60012031c7410009015664180551c52053c7488e7700221cc400f40559cee320c02a814f1d22000c0318e7080ab053c7488c8300aa018c009405580aa0a24743405580aa3a4c1aa8e8a80ab023c746858b0aca025c748402f80aa00bc03785870aa202cc330406f80aa00bc2a88587002e01bc059843a80ab020c03480eb0aa2161c2b480b31cb500fe73d804d1ced00be011802f011d00d6001801d06120d141a483ef018900be01180258eea007a011c003000a00fc03d8003000a04e42ae8b4100462c2c0c48ffb004a12fc37b81830afa2f8c1d685a9005e019c01a403f8006001409c855d1682161c01f80670b6e1a4c01a403f800600145568b41010e04e40d281b3037200ec1618ffb004a3d743a08239097e072c36d8403003a018401b828504261c9c39b403b8116000c00281b9007600fc0b9818500e9008e02a804f002e008c0474099802e0032011c3210b0e008a02cc9b10af9004e758808f015637840098eb50dee007a009ce8100260fd402c4013811e3a0464680131c6602a4008809880b3004c7198e8f1d460a3473889fb1e721cf47558eaf011d004e055808f0132007c056801300b102b6747804d16163232055c0031d4502560d68c88811f321404a8e87011e39e40558e2b002203a2055c095009e3a1a04fc215172d02560018e95009a027c04a8e2a813f000c74a8e79092e269204acb0b190901f629b86550db500d60c48ffb006a3d72037c00f037606f2012c025031201bc0b940758f7e0cfa037c0250aba05c417581dd03662b1200fcd03003e01d4680401f803e02a4683401f803e004c01e80951a1e3ce467f401f8aaa007c0548003173e01bc686401f973e343400f807c812b31142c5807501ee340203ac0031a0a013467f809f176602ac39d809500ea10744d986f3015a00f40058be9044634c45349037019608e43dd8ccc815b3d341468fc91a1e19c462240ab9766027c0018d050156025403a40ab9ed61d7420e8b3a813f34245b385891a0e162c6878cff1e72022401e807500c6311203dc0010e8101d603a80250d5d01d60348d0b17021abc69380031a7601340128b0b18a5019e0c289e902b501460348d751c9602b4730403f849200fa025c06901d500fe12681b68077000c002855d030d00c62b4803a8047020c034856704ba042c7254007804600c46c0803f1b12001c0898d8c800f35fc6668775000e361201fcd811afe00fc0448b1b1b0900fe6c08d871b1a162c2b280971b1500c66b4804b1b1a00fc6c280311b01012e79c8b8a807f361c03d814280633ce46c6858b161d001e0018d83009a3ce46b48007001e3162011c17b01263162008c0510022008c6ee80751a0d008e0a881ad15da0d2c001802300ea34040188d048047337418f83c1004100460088ddd1a0e00e474b4011802200fc05580390282027c743804b00ce3fbc011867e80cf000c0a08053009608540944039a04a41641e0844f068a1c0c2d183ef168e0de403380388157340468181410156342c0688447015e343a055c1131e72343a01fccdd004240940019059078210fc227803f0b460de426d84df0eb6375c6ed86cd1bc1014600483610036032433880511d163a4c2238aa71d1d012e001841b1ce20a4402586450aa609e41898a5e813f000c74a40998aca3aca042c56719363b1c0648ebd1a32000c8268ed081030f040e38679186100ee034803a80db107c564406980d201b4058809e80db01b404c809f001e02ac031810280d30264036809f0246018e005800300c60c14144800f0ac2178c3228081010a02bc03e8a3f02ae033c0a6806914ca1f143ad84e7203210d2034c003000e01a408d80908163012458540ab8392001a04fc099013e162403689ad0eea2eb204fc09f08f902966928b351b45027e052809f00da158404c8567015e000c65b80ad019e318204fc06d0ace3294009807c810b0bac5a240818ac204840ae4063801e08a42b081b100c605840c884ca80db026404082890aba058c0588289014a021400180a90bde002c3ba856700063494024806d063e11941df807316ee073c06c81368103155c040809f0132012458580aa80db01b40568b6e8157058c05580b1815e118a055c5671982) (ReplayFast.packedGroup 5 0xa741858303137a006c7ae805f005e00d414b8061006d00766a9834880370c4c18581c5030a27a418e40118006325a006c0050012002c3a0800f19250026006800900d500360028011000a107c0168069001a007a008c00300d20042002c099000602140028008800f001c6ea8c81011e39fc2b2804500723a0a008c0071cf5003653f8a5d20b1002e0018009000a26f40c485571ff605c43a082eb001e002c006806704ae2ddc008801906b640340008349017e0194625400180020d041e3806100c500660018005031205c41a28f5302b100460018009000a3fec005818902e20bac2ab800d00ce095c3a0800f137a00ac80680110027416405f8a048023000c0068009000a1d040078ffb047206240b887190aae24e4624815b042a083c39d8feb18990036001800d001600240028741001e00443ba8c3f00e63102008c003000a1d040078ffb137a06246258c5d0042060c01d8b7700de04ec01a8b150b8e0d0436d400d8006002c00480050e82003c7fd818902e20bac4de85570146401c1fc830b00ce014c0ee87750a720084004801d00461ddc03d400b800600340058009000a1d040078ffb0472062438c89bd0022088c650803317bd00460018057000a1d040078cb8801b000c0048057000a1d0400781890e32003420f8421194d0036001800b0c2e00240028741001e3fec11c81890e3226f4006822301420da45ee400d8006002402b80050e82003c0c48ffb04721c640068a6f194d003639e8fad195e01e4663400b800600240028ffb04721d04007863900ae002c62e8c3f18c6266482c400b8006317a004c00700160044009800900322bc400640198022004c2b380691cad004e00183210ace01a43bc803d00a22cd401840118006159c034801100963ca40148f39051a3c8465b83830eea006c02d401180060272005c0070ace01a400581190096392c7818f39194a3be43988d24801b159c0218c368017001c2b4856700d20d941ab800b150629fc78d843f08ca36a461b8e57047e14d2005c0070ad2159c005815100ee3c6a005c00700d200f42b3821f06ae0d942aa800b054a02a466a8bf3047e01c2005c069007a33440208bec800f01340038055011d001e0038025011d001e03f8019000e006c146800b00fa0032003c0030022321c008807f0032013420f8bd91912118c0448013019e00fc537809f000d004603f8019002204f479c80490019004600880a7001901fe047903d003d0136026808e80af000c02b8004808b011400f407d812a27fa03dc297006d01d60e981d5017101c63ea8041012901be124824d0171019e0378066804f01bc2ab8189004e)) (q (ReplayFast.packedGroup 2 0x2fc2009c0150025006600587751849004600d801300b2124c001800b023e28b400840138016319a000c189063a155c0078f5d03aa06dc02e8075058a0124167874101c626f400f8257004e0054326801908060d6c00e80130001007e316800b20b2325200dc34b0031003e0c2801b001e026c023401b830a) (q (ReplayFast.packedGroup 1 0x400280490016311a000c009000a00347fd800300020854024800f137a3d7407180750e420b0411580110032004c036800b18b6327464b90370de6) (ReplayFast.packedGroup 0 0x16021400180070001000e00b81410003000402780048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34056 : (runProg 6 (evenMask 217) (s34056,get4 s34056 0) p34056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h21 h50 h51 h57 h67 h74 h85 h89 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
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
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s34056 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1241 96),Z5577,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,Z6777,Z2110,Z2110⟩,⟨Z2984,(R Z7451 u13 13),Z2984,Z2984⟩⟩,⟨⟨Z392,Z4290,Z392,Z392⟩,⟨(R u96 Z1457 96),Z5849,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R (R Z6960 u6 6) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3163,(R Z7585 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z707,Z4566,Z707,Z707⟩,⟨(R u96 Z1643 96),(R Z6250 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),(R Z7097 u7 7),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,(R Z7764 u119 119),Z3451,Z3451⟩⟩,⟨⟨(R Z1015 u52 52),Z5163,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1924,(R Z6521 u89 89),Z1924,Z1924⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7324 u37 37),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4098,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1316,Z5618,Z1316,Z1316⟩,⟨(R u10 Z2146 10),Z6817,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R u51 Z3008 51),(R (R Z7485 u13 13) u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4362,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1519,(R Z5955 u6 6),Z1519,Z1519⟩,⟨Z2328,(R Z6994 u6 6),Z2328,Z2328⟩,⟨Z3208,(R Z7614 u119 119),Z3208,Z3208⟩⟩,⟨⟨Z767,Z4654,Z767,Z767⟩,⟨Z1712,(R (R Z6307 u13 13) u89 89),Z1712,Z1712⟩,⟨(R u48 Z2462 48),(R Z7130 u7 7),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3506,(R Z7823 u119 119),Z3506,Z3506⟩⟩,⟨⟨(R u21 (R u5 Z1056 5) 21),Z5417,(R u21 (R u5 Z1056 5) 21),(R u21 (R u5 Z1056 5) 21)⟩,⟨Z1966,(R Z6602 u37 37),Z1966,Z1966⟩,⟨Z2764,Z7357,Z2764,Z2764⟩,Z3823⟩⟩,⟨⟨⟨Z287,Z4162,Z287,Z287⟩,⟨Z1375,Z5706,Z1375,Z1375⟩,⟨Z2202,(R (R (R Z6886 u6 6) u7 7) u13 13),Z2202,Z2202⟩,⟨(R Z3077 u52 52),(R Z7519 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z559 u67 67),Z4426,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z6058 u6 6) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2344,(R (R Z7031 u6 6) u119 119),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7695 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z883,Z4722,Z883,Z883⟩,⟨(R u99 Z1796 99),Z6374,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2487 112),(R (R Z7163 u7 7) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3572⟩,⟨⟨(R Z1143 u85 85),Z5492,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u99 Z2016 99),Z6652,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2795,Z7397,Z2795,Z2795⟩,Z3861⟩⟩,⟨⟨⟨Z346,Z4226,Z346,Z346⟩,⟨(R u32 Z1414 32),Z5750,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u99 Z2233 99),(R (R Z6928 u6 6) u119 119),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7548 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z650,Z4498,Z650,Z650⟩,⟨(R u32 Z1582 32),(R (R Z6126 u7 7) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R (R Z7072 u7 7) u13 13),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,(R Z7731 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z934,Z4980,Z934,Z934⟩,⟨(R u99 Z1853 99),Z6424,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2557 113),(R (R Z7303 u13 13) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3654⟩,⟨⟨Z1201,Z5535,Z1201,Z1201⟩,⟨(R u112 Z2061 112),(R Z6726 u6 6),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u119 119),(R Z7420 u13 13),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4050,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1247 96),Z5582,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2121,(R Z6795 u89 89),Z2121,Z2121⟩,⟨Z2991,(R (R (R Z7464 u13 13) u37 37) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z405,Z4306,Z405,Z405⟩,⟨Z1479,Z5859,Z1479,Z1479⟩,⟨(R u112 Z2280 112),(R Z6966 u6 6),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3184,Z7590,Z3184,Z3184⟩⟩,⟨⟨(R Z723 u74 74),Z4586,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1647 96),(R Z6262 u37 37),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R (R Z7103 u7 7) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R Z7798 u37 37),Z3456,Z3456⟩⟩,⟨⟨(R u116 Z1019 116),Z5189,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1950 u6 6),(R Z6529 u89 89),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2713 113),Z7329,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3739⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,⟨Z1348,Z5636,Z1348,Z1348⟩,⟨Z2167,(R Z6836 u89 89),Z2167,Z2167⟩,⟨Z3031,Z7491,Z3031,Z3031⟩⟩,⟨⟨Z522,Z4378,Z522,Z522⟩,⟨(R u32 Z1523 32),(R Z5988 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,(R (R Z7009 u6 6) u37 37),Z2332,Z2332⟩,⟨Z3234,(R Z7623 u119 119),Z3234,Z3234⟩⟩,⟨⟨Z774,Z4670,Z774,Z774⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6322 u13 13),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7135 u7 7),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3525,(R Z7829 u119 119),Z3525,Z3525⟩⟩,⟨⟨(R u21 Z1099 21),Z5441,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1970,(R Z6618 u37 37),Z1970,Z1970⟩,⟨Z2776,(R (R Z7373 u37 37) u119 119),Z2776,Z2776⟩,Z3829⟩⟩,⟨⟨⟨Z291,Z4178,Z291,Z291⟩,⟨Z1394,Z5724,Z1394,Z1394⟩,⟨(R u99 Z2217 99),(R (R Z6891 u6 6) u7 7),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u116 Z3086 116),Z7524,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z564 u67 67),Z4442,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),(R Z6076 u6 6),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R (R Z7053 u7 7) u13 13),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7709 u37 37) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4831,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z6388 u119 119),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2515 113),(R (R Z7167 u7 7) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨Z1147,Z5507,Z1147,Z1147⟩,⟨Z2030,Z6688,Z2030,Z2030⟩,⟨(R u51 Z2805 51),(R Z7404 u13 13),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4242,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1424 32),Z5785,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2242,(R (R Z6936 u6 6) u13 13),Z2242,Z2242⟩,⟨Z3135,Z7558,Z3135,Z3135⟩⟩,⟨⟨Z657,Z4514,Z657,Z657⟩,⟨(R u96 Z1602 96),(R Z6142 u7 7),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R (R Z7080 u7 7) u13 13),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,(R (R Z7744 u37 37) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R u51 Z945 51),Z5001,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u116 Z1860 116),Z6444,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7307,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3674⟩,⟨⟨(R u32 Z1210 32),Z5540,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R Z6735 u7 7),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),(R (R (R Z7436 u13 13) u37 37) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5587,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2130 u97 97),(R Z6802 u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2996,(R Z7469 u13 13),Z2996,Z2996⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4322,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1502,Z5865,Z1502,Z1502⟩,⟨(R u112 Z2287 112),(R Z6970 u6 6),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3192,Z7595,Z3192,Z3192⟩⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z4610,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨(R u96 Z1651 96),Z6276,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R (R Z7118 u7 7) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3464,(R Z7802 u37 37),Z3464,Z3464⟩⟩,⟨⟨(R u116 Z1028 116),Z5236,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1955,Z6541,Z1955,Z1955⟩,⟨Z2748,(R (R Z7345 u37 37) u89 89),Z2748,Z2748⟩,Z3760⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4130,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5658,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2179,(R Z6844 u119 119),Z2179,Z2179⟩,⟨Z3044,(R Z7497 u119 119),Z3044,Z3044⟩⟩,⟨⟨Z542,Z4394,Z542,Z542⟩,⟨(R u32 Z1533 32),Z6012,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,(R (R Z7014 u6 6) u37 37),Z2336,Z2336⟩,⟨(R Z3258 u119 119),(R Z7627 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4686,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1756,(R Z6338 u13 13),Z1756,Z1756⟩,⟨(R u112 Z2478 112),(R (R Z7149 u7 7) u37 37),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3533⟩,⟨⟨Z1133,Z5459,Z1133,Z1133⟩,⟨Z1976,Z6634,Z1976,Z1976⟩,⟨Z2782,(R Z7379 u119 119),Z2782,Z2782⟩,Z3842⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4194,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1406,Z5731,Z1406,Z1406⟩,⟨(R u99 Z2224 99),(R (R (R Z6897 u6 6) u7 7) u119 119),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3094,Z7530,Z3094,Z3094⟩⟩,⟨⟨(R Z612 u74 74),Z4458,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1574 32),(R Z6092 u6 6),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R (R Z7060 u7 7) u37 37),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,(R (R Z7714 u89 89) u119 119),Z3331,Z3331⟩⟩,⟨⟨Z922,Z4900,Z922,Z922⟩,⟨(R Z1844 u52 52),Z6396,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7172 u7 7),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3618⟩,⟨⟨(R u21 Z1161 21),Z5520,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2039 48),Z6704,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2843,(R Z7409 u13 13),Z2843,Z2843⟩,Z3873⟩⟩,⟨⟨⟨(R Z378 u7 7),Z4258,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u96 Z1440 96),Z5813,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),(R (R Z6948 u6 6) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3151,Z7564,Z3151,Z3151⟩⟩,⟨⟨(R Z666 u69 69),Z4530,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1606 96),(R (R Z6156 u7 7) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R Z7085 u7 7),Z2401,Z2401⟩,⟨Z3418,Z7749,Z3418,Z3418⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5053,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1900,(R (R Z6502 u37 37) u89 89),Z1900,Z1900⟩,⟨(R u116 Z2670 116),Z7313,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3684⟩,⟨⟨(R u32 Z1218 32),Z5562,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),(R Z6743 u7 7),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2946,(R (R Z7441 u13 13) u89 89),Z2946,Z2946⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨Z158,Z4082,Z158,Z158⟩,⟨Z1312,Z5602,Z1312,Z1312⟩,⟨(R Z2135 u97 97),(R Z6807 u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u51 Z3004 51),(R Z7473 u13 13),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u10 Z478 10),Z4342,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1515 u89 89),Z5871,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2318 u13 13),(R (R Z6987 u6 6) u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3203,(R (R Z7608 u37 37) u119 119),Z3203,Z3203⟩⟩,⟨⟨Z763,Z4634,Z763,Z763⟩,⟨(R u96 Z1655 96),Z6288,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7124 u7 7) u89 89) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3489,(R (R Z7812 u37 37) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u116 Z1035 116),Z5312,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1959,Z6557,Z1959,Z1959⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7350 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3764⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4146,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨(R Z2186 u74 74),(R Z6861 u37 37),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3050 u115 115),(R Z7512 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z550,Z4410,Z550,Z550⟩,⟨(R u96 Z1547 96),(R (R Z6042 u6 6) u13 13),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,(R Z7019 u6 6),Z2340,Z2340⟩,⟨Z3264,(R (R Z7689 u37 37) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4702,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1760 u97 97),(R Z6348 u13 13),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z7154 u7 7) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3559⟩,⟨⟨Z1139,Z5463,Z1139,Z1139⟩,⟨(R u99 Z2004 99),Z6641,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2786,(R Z7393 u119 119),Z2786,Z2786⟩,Z3854⟩⟩,⟨⟨⟨Z299,Z4210,Z299,Z299⟩,⟨(R Z1410 u89 89),Z5745,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u99 Z2229 99),(R Z6919 u6 6),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3108,(R Z7543 u37 37),Z3108,Z3108⟩⟩,⟨⟨(R Z617 u74 74),Z4482,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),(R (R Z6112 u7 7) u13 13),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z7066 u7 7),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,(R Z7726 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z928,Z4939,Z928,Z928⟩,⟨(R u99 Z1848 99),Z6412,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2553 113),(R Z7297 u13 13),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5528,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2047 48),(R Z6718 u6 6),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z2878 116),(R (R Z7415 u13 13) u37 37),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z3878⟩⟩,⟨⟨⟨Z383,Z4274,Z383,Z383⟩,⟨(R u96 Z1450 96),Z5831,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R Z6954 u6 6),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3155,(R (R Z7580 u37 37) u89 89),Z3155,Z3155⟩⟩,⟨⟨Z671,Z4546,Z671,Z671⟩,⟨(R u32 Z1633 32),(R Z6164 u7 7),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R (R Z7091 u7 7) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3432,(R Z7759 u119 119),Z3432,Z3432⟩⟩,⟨⟨Z990,Z5108,Z990,Z990⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6516 u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 Z2674 116),Z7318,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3703⟩,⟨⟨(R u96 Z1232 96),Z5568,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6766,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2965,(R Z7446 u13 13),Z2965,Z2965⟩,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1242 96),Z5579,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2112,(R Z6783 u13 13),Z2112,Z2112⟩,⟨Z2985,(R Z7452 u13 13),Z2985,Z2985⟩⟩,⟨⟨Z401,Z4294,Z401,Z401⟩,⟨(R u96 Z1458 96),Z5851,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),(R Z6961 u6 6),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3179,(R Z7586 u89 89),Z3179,Z3179⟩⟩,⟨⟨(R Z719 u74 74),Z4574,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1644 96),(R Z6252 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R (R Z7099 u7 7) u37 37),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,(R Z7765 u119 119),Z3452,Z3452⟩⟩,⟨⟨Z1016,Z5164,Z1016,Z1016⟩,⟨Z1941,(R Z6524 u89 89),Z1941,Z1941⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7325,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4102,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u10 Z1317 10),Z5624,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u10 Z2156 10),(R Z6829 u89 89),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3009,(R Z7487 u13 13),Z3009,Z3009⟩⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨(R u32 Z1520 32),(R Z5956 u6 6),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2329,(R Z6996 u6 6),Z2329,Z2329⟩,⟨Z3210,Z7615,Z3210,Z3210⟩⟩,⟨⟨Z768,Z4658,Z768,Z768⟩,⟨Z1723,(R (R Z6308 u13 13) u89 89),Z1723,Z1723⟩,⟨(R u48 Z2471 48),(R Z7132 u7 7),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3510,Z7824,Z3510,Z3510⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5432,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1967,(R Z6604 u37 37),Z1967,Z1967⟩,⟨Z2770,(R Z7358 u119 119),Z2770,Z2770⟩,Z3826⟩⟩,⟨⟨⟨Z288,Z4166,Z288,Z288⟩,⟨Z1376,Z5707,Z1376,Z1376⟩,⟨Z2205,(R (R Z6887 u6 6) u7 7),Z2205,Z2205⟩,⟨(R Z3078 u52 52),(R Z7520 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z560 u67 67),Z4430,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1558 96),(R Z6062 u6 6),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2345,(R (R Z7032 u6 6) u119 119),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7705 u37 37) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z894,Z4726,Z894,Z894⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6376,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u113 Z2507 113),(R Z7164 u7 7),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3579⟩,⟨⟨(R Z1144 u85 85),Z5493,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2018,(R Z6676 u119 119),Z2018,Z2018⟩,⟨Z2796,(R (R Z7400 u13 13) u89 89),Z2796,Z2796⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4230,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1418 32),Z5751,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2234,(R Z6929 u6 6),Z2234,Z2234⟩,⟨Z3132,Z7549,Z3132,Z3132⟩⟩,⟨⟨Z651,Z4502,Z651,Z651⟩,⟨(R u96 Z1599 96),(R Z6130 u7 7),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R (R Z7077 u7 7) u13 13),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R Z7732 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z936,Z4984,Z936,Z936⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6432,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u113 Z2558 113),(R Z7304 u13 13),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3656⟩,⟨⟨(R u32 Z1203 32),Z5537,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R (R Z6727 u6 6) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2921 113),(R Z7421 u13 13),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4054,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1250,Z5583,Z1250,Z1250⟩,⟨Z2122,Z6796,Z2122,Z2122⟩,⟨Z2993,(R (R Z7465 u13 13) u37 37),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z443 65),Z4310,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1481 21),Z5861,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2281 112),(R (R Z6967 u6 6) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3189,Z7592,Z3189,Z3189⟩⟩,⟨⟨Z724,Z4594,Z724,Z724⟩,⟨(R u96 Z1648 96),Z6266,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R Z7104 u7 7),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,(R (R Z7799 u37 37) u119 119),Z3460,Z3460⟩⟩,⟨⟨(R u116 Z1022 116),Z5191,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1951,(R Z6532 u89 89),Z1951,Z1951⟩,⟨(R u113 Z2724 113),Z7330,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3756⟩⟩,⟨⟨⟨Z185,Z4118,Z185,Z185⟩,⟨Z1351,Z5648,Z1351,Z1351⟩,⟨Z2168,(R Z6837 u89 89),Z2168,Z2168⟩,⟨Z3032,(R Z7493 u37 37),Z3032,Z3032⟩⟩,⟨⟨Z531,Z4382,Z531,Z531⟩,⟨(R u32 Z1530 32),(R Z5998 u37 37),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R (R Z7011 u6 6) u37 37),Z2333,Z2333⟩,⟨Z3235,Z7624,Z3235,Z3235⟩⟩,⟨⟨Z775,Z4674,Z775,Z775⟩,⟨Z1749,(R Z6324 u13 13),Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R Z7136 u7 7),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3527,Z7832,Z3527,Z3527⟩⟩,⟨⟨(R u21 Z1100 21),Z5453,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1971,(R Z6620 u37 37),Z1971,Z1971⟩,⟨Z2779,(R Z7374 u37 37),Z2779,Z2779⟩,Z3830⟩⟩,⟨⟨⟨Z292,Z4182,Z292,Z292⟩,⟨Z1395,Z5727,Z1395,Z1395⟩,⟨Z2218,(R (R (R Z6893 u6 6) u7 7) u37 37),Z2218,Z2218⟩,⟨(R u116 Z3087 116),(R Z7527 u119 119),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z565,Z4446,Z565,Z565⟩,⟨Z1570,(R Z6084 u6 6),Z1570,Z1570⟩,⟨(R u48 Z2351 48),(R Z7054 u7 7),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R (R Z7710 u37 37) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4848,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z6390,Z1818,Z1818⟩,⟨(R u113 Z2517 113),(R (R Z7168 u7 7) u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩,⟨⟨Z1148,Z5508,Z1148,Z1148⟩,⟨(R u48 Z2032 48),(R Z6692 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z2806 51),(R Z7406 u13 13),(R u51 Z2806 51),(R u51 Z2806 51)⟩,Z3868⟩⟩,⟨⟨⟨Z353,Z4246,Z353,Z353⟩,⟨(R u32 Z1426 32),Z5788,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R (R (R Z6938 u6 6) u13 13) u37 37),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3139,Z7559,Z3139,Z3139⟩⟩,⟨⟨Z660,Z4518,Z660,Z660⟩,⟨(R u96 Z1603 96),(R Z6150 u7 7),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R (R Z7081 u7 7) u13 13),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R Z7745 u37 37),Z3399,Z3399⟩⟩,⟨⟨(R u51 Z954 51),Z5005,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u116 Z1863 116),Z6448,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2666 116),(R Z7309 u89 89),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3675⟩,⟨⟨(R u32 Z1212 32),Z5541,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),(R (R Z6737 u7 7) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),(R (R Z7437 u13 13) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5592,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2131 u97 97),Z6803,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2997,(R (R Z7470 u13 13) u119 119),Z2997,Z2997⟩⟩,⟨⟨(R u10 Z471 10),Z4326,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1508,Z5868,Z1508,Z1508⟩,⟨Z2295,(R (R Z6982 u6 6) u89 89),Z2295,Z2295⟩,⟨Z3193,Z7596,Z3193,Z3193⟩⟩,⟨⟨(R Z749 u7 7),Z4614,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1652 96),(R Z6280 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7120 u7 7) u37 37) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,(R (R Z7808 u37 37) u119 119),Z3465,Z3465⟩⟩,⟨⟨(R u116 Z1030 116),Z5241,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1956,Z6544,Z1956,Z1956⟩,⟨Z2749,(R Z7346 u89 89),Z2749,Z2749⟩,Z3761⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4134,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5661,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2183,Z6845,Z2183,Z2183⟩,⟨(R Z3046 u115 115),Z7498,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z544,Z4398,Z544,Z544⟩,⟨(R u32 Z1534 32),Z6020,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,(R (R Z7015 u6 6) u37 37),Z2337,Z2337⟩,⟨Z3260,Z7630,Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4690,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1757,(R Z6340 u13 13),Z1757,Z1757⟩,⟨(R u112 Z2479 112),(R (R Z7150 u7 7) u37 37),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3553⟩,⟨⟨Z1134,Z5460,Z1134,Z1134⟩,⟨Z1977,Z6636,Z1977,Z1977⟩,⟨Z2783,Z7380,Z2783,Z2783⟩,Z3847⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4198,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1407 u89 89),Z5736,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2225,(R (R Z6898 u6 6) u7 7),Z2225,Z2225⟩,⟨(R u116 Z3098 116),(R Z7539 u37 37),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z613 u74 74),Z4462,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1575 32),(R Z6106 u7 7),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R Z7061 u7 7),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,(R Z7715 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z923,Z4903,Z923,Z923⟩,⟨(R u99 Z1845 99),Z6398,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7293 u13 13),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3619⟩,⟨⟨Z1180,Z5521,Z1180,Z1180⟩,⟨(R u48 Z2041 48),Z6708,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2864,(R Z7410 u13 13),Z2864,Z2864⟩,Z3874⟩⟩,⟨⟨⟨(R Z379 u6 6),Z4262,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1444 96),Z5815,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),(R Z6949 u6 6),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3152,Z7565,Z3152,Z3152⟩⟩,⟨⟨(R Z668 u69 69),Z4534,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1607 96),(R Z6158 u7 7),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R (R Z7087 u7 7) u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3420,(R Z7750 u119 119),Z3420,Z3420⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5055,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1905,(R (R Z6504 u37 37) u89 89),Z1905,Z1905⟩,⟨(R u116 Z2671 116),Z7315,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3697⟩,⟨⟨(R u32 Z1219 32),Z5564,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2079,(R (R Z6744 u7 7) u119 119),Z2079,Z2079⟩,⟨Z2958,(R (R Z7442 u13 13) u89 89),Z2958,Z2958⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨Z159,Z4086,Z159,Z159⟩,⟨(R u10 Z1313 10),Z5605,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2136,(R Z6810 u37 37),Z2136,Z2136⟩,⟨Z3005,(R Z7480 u13 13),Z3005,Z3005⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4346,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R Z1516 u85 85),Z5872,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R (R Z2319 u13 13) u37 37),(R (R (R Z6988 u6 6) u89 89) u119 119),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3204,(R Z7609 u37 37),Z3204,Z3204⟩⟩,⟨⟨Z764,Z4642,Z764,Z764⟩,⟨(R u96 Z1656 96),Z6290,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R (R Z7125 u7 7) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3493,(R (R Z7813 u37 37) u119 119),Z3493,Z3493⟩⟩,⟨⟨Z1036,Z5362,Z1036,Z1036⟩,⟨Z1960,Z6560,Z1960,Z1960⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7351 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3813⟩⟩,⟨⟨⟨Z284,Z4150,Z284,Z284⟩,⟨Z1362,Z5692,Z1362,Z1362⟩,⟨(R Z2187 u74 74),Z6864,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3051 u115 115),(R (R Z7514 u37 37) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z551,Z4414,Z551,Z551⟩,⟨(R u96 Z1548 96),(R Z6046 u6 6),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,(R (R Z7027 u6 6) u119 119),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7690 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4706,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1761 u97 97),Z6364,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2483 112),(R Z7155 u7 7),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3560⟩,⟨⟨Z1140,Z5480,Z1140,Z1140⟩,⟨Z2007,Z6642,Z2007,Z2007⟩,⟨(R u51 Z2792 51),(R Z7394 u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3858⟩⟩,⟨⟨⟨Z334,Z4214,Z334,Z334⟩,⟨Z1411,Z5747,Z1411,Z1411⟩,⟨(R u99 Z2230 99),(R (R Z6921 u6 6) u89 89),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3109,(R Z7544 u37 37),Z3109,Z3109⟩⟩,⟨⟨Z645,Z4486,Z645,Z645⟩,⟨(R u32 Z1579 32),(R Z6114 u7 7),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R (R Z7068 u7 7) u13 13),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3341,(R (R Z7728 u89 89) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z931,Z4959,Z931,Z931⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z6418 u37 37),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u113 Z2554 113),(R (R Z7299 u13 13) u37 37),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3637⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5529,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2048 48),(R (R Z6720 u6 6) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z2879 116),(R Z7416 u13 13),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z3879⟩⟩,⟨⟨⟨Z386,Z4278,Z386,Z386⟩,⟨(R u96 Z1451 96),Z5833,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),(R (R Z6955 u6 6) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3156,(R Z7581 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z4550,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u32 Z1636 32),(R Z6168 u7 7),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),(R Z7092 u7 7),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3433,Z7760,Z3433,Z3433⟩⟩,⟨⟨Z991,Z5126,Z991,Z991⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6517 u89 89) u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7319,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3704⟩,⟨⟨(R u96 Z1235 96),Z5571,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6768 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7448 u13 13),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1244 96),Z5580,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2113,(R (R Z6785 u13 13) u37 37),Z2113,Z2113⟩,⟨Z2988,(R (R Z7461 u13 13) u37 37),Z2988,Z2988⟩⟩,⟨⟨Z403,Z4298,Z403,Z403⟩,⟨Z1466,Z5852,Z1466,Z1466⟩,⟨(R u112 Z2275 112),(R (R Z6963 u6 6) u37 37),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,(R Z7587 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R Z720 u74 74),Z4578,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1645 96),Z6253,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),(R Z7100 u7 7),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,Z7766,Z3454,Z3454⟩⟩,⟨⟨Z1017,Z5176,Z1017,Z1017⟩,⟨(R (R Z1946 u6 6) u37 37),(R Z6525 u89 89),(R (R Z1946 u6 6) u37 37),(R (R Z1946 u6 6) u37 37)⟩,⟨(R u116 Z2680 116),Z7327,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3735⟩⟩,⟨⟨⟨Z180,Z4106,Z180,Z180⟩,⟨(R u10 Z1327 10),Z5634,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2164,(R (R Z6831 u37 37) u89 89),Z2164,Z2164⟩,⟨(R u51 Z3016 51),(R Z7488 u13 13),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z518,Z4370,Z518,Z518⟩,⟨(R u32 Z1521 32),(R Z5958 u7 7),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2330,(R (R Z6997 u6 6) u119 119),Z2330,Z2330⟩,⟨Z3211,Z7616,Z3211,Z3211⟩⟩,⟨⟨Z772,Z4662,Z772,Z772⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6318 u13 13) u37 37),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R (R Z7133 u7 7) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3515,Z7825,Z3515,Z3515⟩⟩,⟨⟨Z1095,Z5436,Z1095,Z1095⟩,⟨Z1968,(R Z6612 u37 37),Z1968,Z1968⟩,⟨Z2774,Z7359,Z2774,Z2774⟩,Z3827⟩⟩,⟨⟨⟨Z289,Z4170,Z289,Z289⟩,⟨Z1380,Z5721,Z1380,Z1380⟩,⟨Z2212,(R (R Z6888 u6 6) u7 7),Z2212,Z2212⟩,⟨(R u116 Z3080 116),(R Z7521 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z562 u67 67),Z4434,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1559 96),(R (R Z6070 u6 6) u37 37),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2348,(R (R Z7033 u6 6) u119 119),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7707 u37 37) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4730,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6384,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2508 113),(R Z7165 u7 7),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩,⟨⟨(R Z1145 u85 85),Z5498,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u99 Z2021 99),Z6680,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2797,(R Z7401 u13 13),Z2797,Z2797⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4234,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1419 32),Z5752,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u99 Z2235 99),(R (R Z6932 u6 6) u13 13),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3133,Z7550,Z3133,Z3133⟩⟩,⟨⟨Z654,Z4506,Z654,Z654⟩,⟨(R u96 Z1600 96),(R Z6132 u7 7),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7078 u7 7) u13 13) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R Z7741 u37 37),Z3394,Z3394⟩⟩,⟨⟨Z941,Z4985,Z941,Z941⟩,⟨(R u116 Z1856 116),(R Z6436 u119 119),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7305 u13 13),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3660⟩,⟨⟨(R u32 Z1206 32),Z5538,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),(R (R Z6733 u7 7) u13 13),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2924 113),(R Z7422 u13 13),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1255,Z5585,Z1255,Z1255⟩,⟨Z2125,(R Z6798 u37 37),Z2125,Z2125⟩,⟨Z2994,(R (R Z7466 u13 13) u37 37),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1484 21),Z5862,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2285 112),(R Z6968 u6 6),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3190,(R Z7593 u119 119),Z3190,Z3190⟩⟩,⟨⟨(R (R Z746 u7 7) u13 13),Z4602,(R (R Z746 u7 7) u13 13),(R (R Z746 u7 7) u13 13)⟩,⟨(R u96 Z1649 96),Z6268,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R Z7105 u7 7),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,(R Z7800 u37 37),Z3462,Z3462⟩⟩,⟨⟨(R u116 Z1024 116),Z5192,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1953,(R Z6538 u37 37),Z1953,Z1953⟩,⟨(R (R Z2731 u85 85) u119 119),Z7331,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3758⟩⟩,⟨⟨⟨Z186,Z4122,Z186,Z186⟩,⟨(R (R Z1354 u74 74) u89 89),Z5649,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2170,(R Z6840 u37 37),Z2170,Z2170⟩,⟨Z3035,Z7494,Z3035,Z3035⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4386,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z6002,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,(R (R (R Z7012 u6 6) u37 37) u119 119),Z2334,Z2334⟩,⟨Z3236,Z7625,Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4678,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1751,(R Z6332 u13 13),Z1751,Z1751⟩,⟨(R u112 Z2476 112),(R (R Z7145 u7 7) u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3528,(R Z7844 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u21 Z1102 21),Z5455,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1972,(R Z6624 u37 37),Z1972,Z1972⟩,⟨Z2780,(R Z7375 u37 37),Z2780,Z2780⟩,Z3831⟩⟩,⟨⟨⟨Z293,Z4186,Z293,Z293⟩,⟨Z1403,Z5728,Z1403,Z1403⟩,⟨Z2219,(R (R Z6894 u6 6) u7 7),Z2219,Z2219⟩,⟨(R u116 Z3092 116),Z7528,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u10 Z567 10),Z4450,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1572,(R (R Z6088 u6 6) u119 119),Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R Z7055 u7 7),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,(R (R Z7711 u37 37) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z920,Z4857,Z920,Z920⟩,⟨(R (R Z1842 u35 35) u52 52),Z6392,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u113 Z2519 113),(R Z7170 u7 7),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3616⟩,⟨⟨(R u21 Z1149 21),Z5510,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2035 48),(R Z6696 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2807,(R (R Z7407 u13 13) u119 119),Z2807,Z2807⟩,Z3869⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u7 7),Z4250,(R (R Z375 u6 6) u7 7),(R (R Z375 u6 6) u7 7)⟩,⟨(R u32 Z1431 32),Z5800,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),(R (R Z6941 u6 6) u13 13),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3141,(R Z7561 u119 119),Z3141,Z3141⟩⟩,⟨⟨Z663,Z4522,Z663,Z663⟩,⟨(R u96 Z1604 96),(R Z6152 u7 7),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R Z7082 u7 7),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,(R Z7746 u37 37),Z3412,Z3412⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5028,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 Z1864 116),(R Z6494 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2668 116),Z7310,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3677⟩,⟨⟨(R u32 Z1215 32),Z5558,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R (R Z6740 u7 7) u37 37),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R (R Z7439 u13 13) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4074,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1307,Z5597,Z1307,Z1307⟩,⟨(R Z2133 u97 97),Z6804,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2998,(R Z7471 u13 13),Z2998,Z2998⟩⟩,⟨⟨(R u10 Z472 10),Z4330,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5869,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2301,(R (R (R Z6984 u6 6) u37 37) u89 89),Z2301,Z2301⟩,⟨Z3201,(R Z7605 u37 37),Z3201,Z3201⟩⟩,⟨⟨Z761,Z4618,Z761,Z761⟩,⟨(R u96 Z1653 96),Z6284,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R (R Z7121 u7 7) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,(R Z7809 u37 37),Z3467,Z3467⟩⟩,⟨⟨(R u116 Z1031 116),Z5284,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1957,Z6552,Z1957,Z1957⟩,⟨Z2750,(R Z7348 u89 89),Z2750,Z2750⟩,Z3762⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4138,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5662,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2184 u74 74),(R Z6856 u37 37),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3047 u115 115),Z7499,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z545,Z4402,Z545,Z545⟩,⟨(R u32 Z1535 32),(R (R Z6030 u6 6) u7 7),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,(R Z7017 u6 6),Z2338,Z2338⟩,⟨(R Z3261 u119 119),Z7631,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4694,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1758,(R Z6342 u13 13),Z1758,Z1758⟩,⟨(R u112 Z2480 112),(R (R Z7151 u7 7) u37 37),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3555⟩,⟨⟨Z1137,Z5461,Z1137,Z1137⟩,⟨(R (R (R Z1999 u7 7) u35 35) u37 37),(R Z6638 u119 119),(R (R (R Z1999 u7 7) u35 35) u37 37),(R (R (R Z1999 u7 7) u35 35) u37 37)⟩,⟨Z2784,Z7381,Z2784,Z2784⟩,Z3848⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4202,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1408 u89 89),Z5737,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u99 Z2226 99),(R (R Z6899 u6 6) u7 7),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3101,(R Z7541 u37 37),Z3101,Z3101⟩⟩,⟨⟨(R Z614 u74 74),Z4466,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1576 32),(R (R Z6110 u7 7) u13 13),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R (R Z7064 u7 7) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,(R Z7716 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z926,Z4920,Z926,Z926⟩,⟨(R u99 Z1846 99),Z6400,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7294 u13 13),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3620⟩,⟨⟨Z1191,Z5524,Z1191,Z1191⟩,⟨(R u48 Z2044 48),Z6712,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2865 u52 52),(R (R Z7412 u13 13) u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3875⟩⟩,⟨⟨⟨Z380,Z4266,Z380,Z380⟩,⟨(R u96 Z1445 96),Z5816,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R (R Z6951 u6 6) u37 37),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3153,Z7566,Z3153,Z3153⟩⟩,⟨⟨(R Z669 u69 69),Z4538,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1608 96),(R Z6160 u7 7),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R Z7088 u7 7),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3424,Z7751,Z3424,Z3424⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5056,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1911,(R Z6506 u89 89),Z1911,Z1911⟩,⟨(R u116 Z2672 116),(R Z7316 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3699⟩,⟨⟨(R u32 Z1221 32),Z5565,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,(R Z6745 u7 7),Z2083,Z2083⟩,⟨Z2959,(R (R Z7443 u13 13) u89 89),Z2959,Z2959⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨Z160,Z4090,Z160,Z160⟩,⟨Z1314,Z5606,Z1314,Z1314⟩,⟨Z2144,Z6815,Z2144,Z2144⟩,⟨Z3006,(R Z7482 u13 13),Z3006,Z3006⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4350,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5934,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2326,(R (R Z6989 u6 6) u89 89),Z2326,Z2326⟩,⟨Z3205,(R Z7610 u37 37),Z3205,Z3205⟩⟩,⟨⟨Z765,Z4646,Z765,Z765⟩,⟨(R u96 Z1657 96),Z6292,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R (R Z7126 u7 7) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,(R Z7815 u37 37),Z3495,Z3495⟩⟩,⟨⟨(R u21 Z1044 21),Z5414,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1962,Z6564,Z1962,Z1962⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7354 u37 37),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3816⟩⟩,⟨⟨⟨Z285,Z4154,Z285,Z285⟩,⟨Z1371,Z5700,Z1371,Z1371⟩,⟨(R Z2188 u74 74),(R Z6878 u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3052,(R Z7515 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z554,Z4418,Z554,Z554⟩,⟨(R u96 Z1549 96),(R Z6048 u6 6),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,(R Z7028 u6 6),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7693 u89 89) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4714,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u97 97),(R Z6370 u37 37),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2484 112),(R Z7156 u7 7),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3561⟩,⟨⟨Z1141,Z5490,Z1141,Z1141⟩,⟨(R u99 Z2010 99),Z6644,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u51 Z2793 51),Z7395,(R u51 Z2793 51),(R u51 Z2793 51)⟩,Z3859⟩⟩,⟨⟨⟨Z335,Z4218,Z335,Z335⟩,⟨(R Z1412 u89 89),Z5748,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2231,(R (R Z6924 u6 6) u37 37),Z2231,Z2231⟩,⟨Z3115,(R Z7545 u37 37),Z3115,Z3115⟩⟩,⟨⟨Z647,Z4490,Z647,Z647⟩,⟨(R u32 Z1580 32),(R Z6118 u7 7),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R (R Z7069 u7 7) u13 13),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3352,(R (R Z7729 u89 89) u119 119),Z3352,Z3352⟩⟩,⟨⟨Z932,Z4965,Z932,Z932⟩,⟨(R u99 Z1851 99),(R Z6420 u37 37),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2555 113),(R Z7300 u13 13),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5530,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2050 48),(R Z6721 u6 6),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2882,(R Z7418 u13 13),Z2882,Z2882⟩,Z3880⟩⟩,⟨⟨⟨Z389,Z4282,Z389,Z389⟩,⟨(R u96 Z1452 96),Z5837,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),(R Z6956 u6 6),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3157,(R Z7583 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z705,Z4554,Z705,Z705⟩,⟨(R u32 Z1638 32),(R Z6234 u13 13),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),(R Z7093 u7 7),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3434,Z7761,Z3434,Z3434⟩⟩,⟨⟨Z992,Z5137,Z992,Z992⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6519 u89 89) u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7321 u89 89),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3706⟩,⟨⟨(R u96 Z1236 96),Z5574,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6775 u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7449 u13 13) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4046,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u96 Z1245 96),Z5581,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2116,Z6793,Z2116,Z2116⟩,⟨Z2989,(R (R Z7463 u13 13) u37 37),Z2989,Z2989⟩⟩,⟨⟨Z404,Z4302,Z404,Z404⟩,⟨(R u21 Z1477 21),Z5858,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2279 112),(R Z6964 u6 6),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3182,(R Z7589 u37 37),Z3182,Z3182⟩⟩,⟨⟨Z721,Z4582,Z721,Z721⟩,⟨(R u96 Z1646 96),Z6255,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R Z7102 u7 7),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,Z7768,Z3455,Z3455⟩⟩,⟨⟨Z1018,Z5182,Z1018,Z1018⟩,⟨(R (R Z1948 u6 6) u37 37),(R Z6528 u89 89),(R (R Z1948 u6 6) u37 37),(R (R Z1948 u6 6) u37 37)⟩,⟨(R u113 Z2712 113),(R Z7328 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3737⟩⟩,⟨⟨⟨Z181,Z4110,Z181,Z181⟩,⟨Z1329,Z5635,Z1329,Z1329⟩,⟨Z2165,(R (R Z6835 u89 89) u119 119),Z2165,Z2165⟩,⟨Z3018,(R Z7490 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z519,Z4374,Z519,Z519⟩,⟨(R u32 Z1522 32),Z5974,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2331,(R Z6998 u6 6),Z2331,Z2331⟩,⟨Z3222,Z7617,Z3222,Z3222⟩⟩,⟨⟨Z773,Z4666,Z773,Z773⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6320 u13 13) u37 37),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7134 u7 7),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3521,(R Z7828 u119 119),Z3521,Z3521⟩⟩,⟨⟨(R u21 Z1096 21),Z5440,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1969,(R (R Z6616 u37 37) u119 119),Z1969,Z1969⟩,⟨Z2775,(R Z7370 u37 37),Z2775,Z2775⟩,Z3828⟩⟩,⟨⟨⟨Z290,Z4174,Z290,Z290⟩,⟨Z1385,Z5723,Z1385,Z1385⟩,⟨(R Z2214 u35 35),(R (R (R Z6890 u6 6) u7 7) u89 89),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3081,(R Z7523 u37 37),Z3081,Z3081⟩⟩,⟨⟨(R Z563 u67 67),Z4438,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1560 96),(R Z6074 u6 6),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R Z7035 u6 6),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7708 u37 37) u89 89) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4819,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z6386 u119 119),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2510 113),(R Z7166 u7 7),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩,⟨⟨(R Z1146 u85 85),Z5505,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2027 u119 119),Z6684,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u51 Z2804 51),(R (R Z7403 u13 13) u37 37),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4238,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1420 32),Z5760,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,(R (R (R Z6935 u6 6) u13 13) u89 89),Z2238,Z2238⟩,⟨Z3134,Z7551,Z3134,Z3134⟩⟩,⟨⟨Z656,Z4510,Z656,Z656⟩,⟨(R u96 Z1601 96),(R (R Z6138 u7 7) u37 37),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R (R Z7079 u7 7) u13 13),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,(R Z7743 u37 37),Z3395,Z3395⟩⟩,⟨⟨(R u51 Z943 51),Z4988,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u116 Z1858 116),Z6440,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7306 u13 13),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3672⟩,⟨⟨(R u32 Z1209 32),Z5539,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z6734 u7 7),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2927 113),(R (R Z7434 u13 13) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5586,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2128,Z6801,Z2128,Z2128⟩,⟨Z2995,(R (R Z7467 u13 13) u37 37),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z450 65),Z4318,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1489 u13 13),Z5864,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2286 112),(R Z6969 u6 6),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3191,Z7594,Z3191,Z3191⟩⟩,⟨⟨(R Z747 u13 13),Z4606,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1650 96),Z6274,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R Z7106 u7 7),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3463,(R Z7801 u37 37),Z3463,Z3463⟩⟩,⟨⟨(R u116 Z1025 116),Z5235,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1954,(R Z6540 u37 37),Z1954,Z1954⟩,⟨Z2734,(R Z7343 u89 89),Z2734,Z2734⟩,Z3759⟩⟩,⟨⟨⟨Z187,Z4126,Z187,Z187⟩,⟨(R Z1355 u89 89),Z5652,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2176,Z6843,Z2176,Z2176⟩,⟨Z3041,Z7496,Z3041,Z3041⟩⟩,⟨⟨Z541,Z4390,Z541,Z541⟩,⟨(R u32 Z1532 32),Z6004,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R (R Z7013 u6 6) u37 37),Z2335,Z2335⟩,⟨Z3249,Z7626,Z3249,Z3249⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4682,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,(R (R Z6334 u13 13) u119 119),Z1753,Z1753⟩,⟨(R u112 Z2477 112),(R (R (R Z7148 u7 7) u37 37) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3531,Z7852,Z3531,Z3531⟩⟩,⟨⟨(R Z1121 u6 6),Z5456,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1974,(R Z6628 u37 37),Z1974,Z1974⟩,⟨Z2781,Z7378,Z2781,Z2781⟩,Z3832⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4190,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1404,Z5730,Z1404,Z1404⟩,⟨(R u99 Z2223 99),(R (R Z6896 u6 6) u7 7),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u116 Z3093 116),Z7529,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z590,Z4454,Z590,Z590⟩,⟨(R u32 Z1573 32),(R Z6090 u6 6),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R (R Z7057 u7 7) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3328,(R Z7713 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z921,Z4875,Z921,Z921⟩,⟨(R (R Z1843 u35 35) u52 52),Z6393,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),(R Z7171 u7 7),(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,Z3617⟩,⟨⟨(R u21 Z1159 21),Z5514,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2038 48),(R Z6700 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,(R Z7408 u13 13),Z2840,Z2840⟩,Z3872⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z4254,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨(R u32 Z1432 32),Z5810,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R (R Z6945 u6 6) u13 13),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3150,(R Z7562 u119 119),Z3150,Z3150⟩⟩,⟨⟨(R Z665 u69 69),Z4526,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1605 96),(R (R Z6154 u7 7) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2399,(R (R Z7084 u7 7) u89 89),Z2399,Z2399⟩,⟨Z3413,(R Z7747 u37 37),Z3413,Z3413⟩⟩,⟨⟨Z967,Z5046,Z967,Z967⟩,⟨Z1899,(R Z6496 u89 89),Z1899,Z1899⟩,⟨(R u116 Z2669 116),(R Z7312 u37 37),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3680⟩,⟨⟨(R u32 Z1216 32),Z5559,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2074 112),(R Z6741 u7 7),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2942 u89 89),(R (R (R Z7440 u13 13) u89 89) u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨Z141,Z4078,Z141,Z141⟩,⟨Z1311,Z5601,Z1311,Z1311⟩,⟨(R Z2134 u97 97),Z6805,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2999,(R Z7472 u13 13),Z2999,Z2999⟩⟩,⟨⟨(R u10 Z475 10),Z4334,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5870,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2307,(R (R Z6985 u6 6) u89 89),Z2307,Z2307⟩,⟨Z3202,(R Z7607 u37 37),Z3202,Z3202⟩⟩,⟨⟨Z762,Z4626,Z762,Z762⟩,⟨(R u96 Z1654 96),Z6285,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),(R (R Z7123 u7 7) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,(R Z7810 u37 37),Z3488,Z3488⟩⟩,⟨⟨(R u116 Z1034 116),Z5309,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1958,(R Z6556 u119 119),Z1958,Z1958⟩,⟨Z2754,(R (R Z7349 u89 89) u119 119),Z2754,Z2754⟩,Z3763⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4142,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1359 u74 74),Z5671,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2185 u74 74),(R (R Z6859 u37 37) u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3049 u115 115),Z7500,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z548,Z4406,Z548,Z548⟩,⟨(R u96 Z1546 96),(R Z6038 u6 6),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,(R (R Z7018 u6 6) u119 119),Z2339,Z2339⟩,⟨(R Z3262 u119 119),Z7632,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4698,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1759 u97 97),(R Z6344 u13 13),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2481 112),(R Z7153 u7 7),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3557⟩,⟨⟨Z1138,Z5462,Z1138,Z1138⟩,⟨(R (R Z2001 u7 7) u37 37),(R Z6640 u119 119),(R (R Z2001 u7 7) u37 37),(R (R Z2001 u7 7) u37 37)⟩,⟨Z2785,(R Z7388 u119 119),Z2785,Z2785⟩,Z3849⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4206,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1409 u89 89),Z5743,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2228,(R (R Z6900 u6 6) u7 7),Z2228,Z2228⟩,⟨Z3105,(R (R Z7542 u37 37) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z616,Z4470,Z616,Z616⟩,⟨(R u32 Z1577 32),(R (R Z6111 u7 7) u13 13),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z7065 u7 7),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3337,(R Z7724 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z927,Z4924,Z927,Z927⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6408 u89 89),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7296 u13 13) u89 89),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3632⟩,⟨⟨(R Z1195 u85 85),Z5526,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2045 48),(R Z6717 u6 6),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2866 u52 52),(R Z7413 u13 13),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3877⟩⟩,⟨⟨⟨Z382,Z4270,Z382,Z382⟩,⟨(R u96 Z1446 96),Z5830,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),(R Z6952 u6 6),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3154,(R Z7578 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R Z670 u69 69),Z4542,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1624,(R Z6162 u7 7),Z1624,Z1624⟩,⟨(R u48 Z2404 48),(R Z7090 u7 7),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3430,Z7753,Z3430,Z3430⟩⟩,⟨⟨Z989,Z5104,Z989,Z989⟩,⟨(R Z1918 u97 97),(R Z6508 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2673 116),Z7317,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3701⟩,⟨⟨(R u96 Z1229 96),Z5567,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,Z6765,Z2084,Z2084⟩,⟨Z2962,(R (R Z7445 u13 13) u37 37),Z2962,Z2962⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨Z161,Z4094,Z161,Z161⟩,⟨(R u10 Z1315 10),Z5607,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u10 Z2145 10),Z6816,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u51 Z3007 51),(R (R Z7484 u13 13) u119 119),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4354,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z5938 u119 119),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2327,(R (R Z6990 u6 6) u89 89),Z2327,Z2327⟩,⟨Z3207,Z7613,Z3207,Z3207⟩⟩,⟨⟨Z766,Z4650,Z766,Z766⟩,⟨(R u96 Z1658 96),(R (R Z6306 u13 13) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R (R Z7129 u7 7) u37 37),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3496,(R Z7817 u37 37),Z3496,Z3496⟩⟩,⟨⟨(R u21 (R u5 Z1050 5) 21),Z5416,(R u21 (R u5 Z1050 5) 21),(R u21 (R u5 Z1050 5) 21)⟩,⟨Z1963,Z6568,Z1963,Z1963⟩,⟨Z2763,Z7355,Z2763,Z2763⟩,Z3817⟩⟩,⟨⟨⟨Z286,Z4158,Z286,Z286⟩,⟨Z1374,Z5704,Z1374,Z1374⟩,⟨Z2189,(R (R Z6885 u6 6) u7 7),Z2189,Z2189⟩,⟨Z3075,(R Z7517 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z557,Z4422,Z557,Z557⟩,⟨(R u96 Z1556 96),(R Z6050 u6 6),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,(R Z7030 u6 6),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7694 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u97 97),(R Z6372 u37 37),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2485 112),(R Z7157 u7 7),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3564⟩,⟨⟨(R Z1142 u85 85),Z5491,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u99 Z2014 99),Z6648,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u51 Z2794 51),Z7396,(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3860⟩⟩,⟨⟨⟨Z336,Z4222,Z336,Z336⟩,⟨Z1413,Z5749,Z1413,Z1413⟩,⟨(R u99 Z2232 99),(R Z6925 u6 6),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3121,Z7547,Z3121,Z3121⟩⟩,⟨⟨Z648,Z4494,Z648,Z648⟩,⟨(R u32 Z1581 32),(R Z6120 u7 7),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7071 u7 7) u13 13) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,(R Z7730 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z933,Z4979,Z933,Z933⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6422,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u113 Z2556 113),(R Z7302 u13 13),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5534,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2058 112),(R Z6724 u6 6),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z2885 116),(R (R Z7419 u13 13) u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z3881⟩⟩,⟨⟨⟨Z391,Z4286,Z391,Z391⟩,⟨(R u96 Z1456 96),Z5848,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),(R Z6958 u6 6),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,(R (R Z7584 u89 89) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z706,Z4562,Z706,Z706⟩,⟨(R u32 Z1642 32),Z6244,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),(R (R Z7096 u7 7) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,(R Z7763 u119 119),Z3437,Z3437⟩⟩,⟨⟨(R Z1014 u52 52),Z5158,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6520 u89 89) u119 119),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7322,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3716⟩,⟨⟨(R u96 Z1238 96),Z5576,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6776,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2978,(R Z7450 u13 13),Z2978,Z2978⟩,Z4018⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34056 ok34056)
